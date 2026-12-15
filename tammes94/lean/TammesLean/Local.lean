import TammesLean.SearchSound
import TammesLean.LocalData

open Finset

namespace Tammes.Local

open Tammes.Search

/-- Interval Farkas lemma. `F` is within `w * dep` of `Fc`, and `F v` is `= 0` on equality rows and
`≤ 0` on inequality rows. A stress `β` (positive on inequality rows) and an approximate left inverse
`L` of `Fc` that pass the checks `hβ`, `hcheck` force `v = 0`. -/
theorem farkas_interval (M N : ℕ) (F Fc dep : ℕ → ℕ → ℝ) (w kap : ℝ) (β : ℕ → ℝ) (L : ℕ → ℕ → ℝ)
    (ineq : ℕ → Prop)
    (hF : ∀ l ∈ range M, ∀ j ∈ range N, |F l j - Fc l j| ≤ w * dep l j)
    (hkap : 0 ≤ kap)
    (hβ : ∀ l ∈ range M, ineq l → 0 < β l ∧ ∑ i ∈ range N, |L i l| ≤ kap * β l)
    (hcheck : ∀ j ∈ range N, kap * (|∑ l ∈ range M, β l * Fc l j| + w * ∑ l ∈ range M, |β l| * dep l j)
        + ∑ i ∈ range N, (|∑ l ∈ range M, L i l * Fc l j - (if i = j then 1 else 0)|
            + w * ∑ l ∈ range M, |L i l| * dep l j) < 1)
    (v : ℕ → ℝ)
    (hr_eq : ∀ l ∈ range M, ¬ ineq l → ∑ j ∈ range N, F l j * v j = 0)
    (hr_le : ∀ l ∈ range M, ineq l → ∑ j ∈ range N, F l j * v j ≤ 0) :
    ∀ j ∈ range N, v j = 0 := by
  set r : ℕ → ℝ := fun l => ∑ j ∈ range N, F l j * v j with hr
  have gen : ∀ (a : ℕ → ℝ) (j : ℕ), j ∈ range N → ∀ (c : ℝ), |∑ l ∈ range M, a l * F l j - c|
      ≤ |∑ l ∈ range M, a l * Fc l j - c| + w * ∑ l ∈ range M, |a l| * dep l j := by
    intro a j hj c
    have e : ∑ l ∈ range M, a l * F l j - c
        = (∑ l ∈ range M, a l * Fc l j - c) + ∑ l ∈ range M, a l * (F l j - Fc l j) := by
      have : ∑ l ∈ range M, a l * F l j
          = ∑ l ∈ range M, a l * Fc l j + ∑ l ∈ range M, a l * (F l j - Fc l j) := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun l _ => by ring
      rw [this]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun l hl => ?_
    rw [abs_mul]
    calc |a l| * |F l j - Fc l j| ≤ |a l| * (w * dep l j) :=
          mul_le_mul_of_nonneg_left (hF l hl j hj) (abs_nonneg _)
      _ = w * (|a l| * dep l j) := by ring
  have swap : ∀ a : ℕ → ℝ, ∑ l ∈ range M, a l * r l = ∑ j ∈ range N, (∑ l ∈ range M, a l * F l j) * v j := by
    intro a
    simp only [hr, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring
  have hsign : ∀ l ∈ range M, |β l * r l| = -(β l * r l) := by
    intro l hl
    by_cases h : ineq l
    · exact abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (hβ l hl h).1.le (hr_le l hl h))
    · have : r l = 0 := hr_eq l hl h
      simp [this]
  have star : ∑ l ∈ range M, |β l * r l|
      ≤ ∑ j ∈ range N, (|∑ l ∈ range M, β l * Fc l j| + w * ∑ l ∈ range M, |β l| * dep l j) * |v j| := by
    calc ∑ l ∈ range M, |β l * r l| = -∑ l ∈ range M, β l * r l := by
          rw [← sum_neg_distrib]; exact sum_congr rfl hsign
      _ ≤ |∑ l ∈ range M, β l * r l| := neg_le_abs _
      _ = |∑ j ∈ range N, (∑ l ∈ range M, β l * F l j) * v j| := by rw [swap]
      _ ≤ ∑ j ∈ range N, |(∑ l ∈ range M, β l * F l j) * v j| := abs_sum_le_sum_abs _ _
      _ ≤ _ := by
          refine sum_le_sum fun j hj => ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have := gen β j hj 0
          simpa using this
  have hvi : ∀ i ∈ range N, v i = ∑ l ∈ range M, L i l * r l
      - ∑ j ∈ range N, (∑ l ∈ range M, L i l * F l j - (if i = j then 1 else 0)) * v j := by
    intro i hi
    rw [swap (L i)]
    simp only [sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq, hi, ite_true]
    ring
  have habs : ∀ i ∈ range N, |v i| ≤ ∑ l ∈ range M, |L i l| * |r l|
      + ∑ j ∈ range N, (|∑ l ∈ range M, L i l * Fc l j - (if i = j then 1 else 0)|
          + w * ∑ l ∈ range M, |L i l| * dep l j) * |v j| := by
    intro i hi
    calc |v i| = |∑ l ∈ range M, L i l * r l
          - ∑ j ∈ range N, (∑ l ∈ range M, L i l * F l j - (if i = j then 1 else 0)) * v j| :=
          congrArg abs (hvi i hi)
      _ ≤ |∑ l ∈ range M, L i l * r l|
          + |∑ j ∈ range N, (∑ l ∈ range M, L i l * F l j - (if i = j then 1 else 0)) * v j| := abs_sub _ _
      _ ≤ _ := by
          refine add_le_add ?_ ?_
          · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
            rw [abs_mul]
          · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (gen (L i) j hj _) (abs_nonneg _)
  have hl : ∀ l ∈ range M, (∑ i ∈ range N, |L i l|) * |r l| ≤ kap * |β l * r l| := by
    intro l hl
    by_cases h : ineq l
    · obtain ⟨hpos, hle⟩ := hβ l hl h
      rw [abs_mul, abs_of_pos hpos]
      calc (∑ i ∈ range N, |L i l|) * |r l| ≤ (kap * β l) * |r l| :=
            mul_le_mul_of_nonneg_right hle (abs_nonneg _)
        _ = kap * (β l * |r l|) := by ring
    · have : r l = 0 := hr_eq l hl h
      simp [this]
  set cj : ℕ → ℝ := fun j => kap * (|∑ l ∈ range M, β l * Fc l j| + w * ∑ l ∈ range M, |β l| * dep l j)
        + ∑ i ∈ range N, (|∑ l ∈ range M, L i l * Fc l j - (if i = j then 1 else 0)|
            + w * ∑ l ∈ range M, |L i l| * dep l j) with hcj
  have total : ∑ i ∈ range N, |v i| ≤ ∑ j ∈ range N, cj j * |v j| := by
    calc ∑ i ∈ range N, |v i|
        ≤ ∑ i ∈ range N, (∑ l ∈ range M, |L i l| * |r l|
          + ∑ j ∈ range N, (|∑ l ∈ range M, L i l * Fc l j - (if i = j then 1 else 0)|
              + w * ∑ l ∈ range M, |L i l| * dep l j) * |v j|) := sum_le_sum habs
      _ = ∑ l ∈ range M, (∑ i ∈ range N, |L i l|) * |r l|
          + ∑ j ∈ range N, (∑ i ∈ range N, (|∑ l ∈ range M, L i l * Fc l j - (if i = j then 1 else 0)|
              + w * ∑ l ∈ range M, |L i l| * dep l j)) * |v j| := by
          rw [sum_add_distrib]
          congr 1
          · rw [sum_comm]; exact sum_congr rfl fun l _ => by rw [sum_mul]
          · rw [sum_comm]; exact sum_congr rfl fun j _ => by rw [sum_mul]
      _ ≤ kap * ∑ l ∈ range M, |β l * r l|
          + ∑ j ∈ range N, (∑ i ∈ range N, (|∑ l ∈ range M, L i l * Fc l j - (if i = j then 1 else 0)|
              + w * ∑ l ∈ range M, |L i l| * dep l j)) * |v j| := by
          refine add_le_add ?_ le_rfl
          rw [mul_sum]; exact sum_le_sum hl
      _ ≤ kap * ∑ j ∈ range N, (|∑ l ∈ range M, β l * Fc l j| + w * ∑ l ∈ range M, |β l| * dep l j) * |v j|
          + ∑ j ∈ range N, (∑ i ∈ range N, (|∑ l ∈ range M, L i l * Fc l j - (if i = j then 1 else 0)|
              + w * ∑ l ∈ range M, |L i l| * dep l j)) * |v j| :=
          add_le_add (mul_le_mul_of_nonneg_left star hkap) le_rfl
      _ = ∑ j ∈ range N, cj j * |v j| := by
          rw [mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun j _ => by simp only [hcj]; ring
  have hterm : ∀ j ∈ range N, 0 ≤ (1 - cj j) * |v j| := fun j hj =>
    mul_nonneg (by have := hcheck j hj; simp only [hcj]; linarith) (abs_nonneg _)
  have hsum : ∑ j ∈ range N, (1 - cj j) * |v j| ≤ 0 := by
    have : ∑ j ∈ range N, (1 - cj j) * |v j| = ∑ j ∈ range N, |v j| - ∑ j ∈ range N, cj j * |v j| := by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
    rw [this]; linarith
  intro j hj
  have h0 := (sum_eq_zero_iff_of_nonneg hterm).mp (le_antisymm hsum (sum_nonneg hterm)) j hj
  have hpos : 0 < 1 - cj j := by have := hcheck j hj; simp only [hcj]; linarith
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h hpos.ne'
  · exact abs_eq_zero.mp h

/-- The 18 contacts `(pairA t, pairB t)` among the 8 points other than the pole. -/
def pairA (t : ℕ) : ℕ := [0,0,0,1,1,1,2,2,2,3,3,3,4,4,4,5,5,6].getD t 0
def pairB (t : ℕ) : ℕ := [5,6,7,4,6,7,4,5,7,4,5,6,5,6,7,6,7,7].getD t 0

/-- Entry `(l, j)` of the linear system: `0` and `1` stand for themselves, `n + 2` for coordinate `n`
of the midpoint. Rows `0..7` sphere, `8..10` gauge, `11..14` pole contacts, `15..32` contact pairs. -/
def code (l j : ℕ) : ℕ :=
  if l < 8 then (if j / 4 = l then j + 2 else 0)
  else if l = 8 then (if j = 0 then 1 else 0)
  else if l = 9 then (if j = 1 then 1 else 0)
  else if l = 10 then (if j = 5 then 1 else 0)
  else if l < 15 then (if j = 4 * (l - 11) + 3 then 1 else 0)
  else (if j / 4 = pairA (l - 15) then 4 * pairB (l - 15) + j % 4 + 2
        else if j / 4 = pairB (l - 15) then 4 * pairA (l - 15) + j % 4 + 2 else 0)

def entry {K : Type} [Zero K] [One K] (mv : ℕ → K) (cd : ℕ) : K :=
  if cd = 0 then 0 else if cd = 1 then 1 else mv (cd - 2)

def βQ (l : ℕ) : ℚ := (betaArr.getD l 0 : ℚ) / 65536
def LQ (i l : ℕ) : ℚ := (LArr.getD (33 * i + l) 0 : ℚ) / 65536
def mcQ (n : ℕ) : ℚ := (center0.getD n 0 : ℚ) / 16384
def FcQ (l j : ℕ) : ℚ := entry mcQ (code l j)
def depQ (l j : ℕ) : ℚ := if 2 ≤ code l j then 1 else 0
def deltaQ (i j : ℕ) : ℚ := if i = j then 1 else 0

set_option maxRecDepth 100000 in
theorem code_bound : ∀ l ∈ range 33, ∀ j ∈ range 32, code l j < 34 := by decide +kernel

set_option maxRecDepth 100000 in
theorem cert_rows : ∀ l ∈ range 33, 11 ≤ l → 0 < βQ l ∧ ∑ i ∈ range 32, |LQ i l| ≤ 20 * βQ l := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem cert_cols : ∀ j ∈ range 32,
    20 * (|∑ l ∈ range 33, βQ l * FcQ l j| + (82 / 16384) * ∑ l ∈ range 33, |βQ l| * depQ l j)
      + ∑ i ∈ range 32, (|∑ l ∈ range 33, LQ i l * FcQ l j - deltaQ i j|
          + (82 / 16384) * ∑ l ∈ range 33, |LQ i l| * depQ l j) < 1 := by
  decide +kernel

theorem deltaQ_cast (i j : ℕ) : ((deltaQ i j : ℚ) : ℝ) = if i = j then 1 else 0 := by
  unfold deltaQ; split_ifs <;> simp

theorem cert_cols_real : ∀ j ∈ range 32,
    (20 : ℝ) * (|∑ l ∈ range 33, ((βQ l : ℚ) : ℝ) * ((FcQ l j : ℚ) : ℝ)|
        + (82 / 16384) * ∑ l ∈ range 33, |((βQ l : ℚ) : ℝ)| * ((depQ l j : ℚ) : ℝ))
      + ∑ i ∈ range 32, (|∑ l ∈ range 33, ((LQ i l : ℚ) : ℝ) * ((FcQ l j : ℚ) : ℝ) - (if i = j then 1 else 0)|
          + (82 / 16384) * ∑ l ∈ range 33, |((LQ i l : ℚ) : ℝ)| * ((depQ l j : ℚ) : ℝ)) < 1 := by
  intro j hj
  have h := cert_cols j hj
  have h2 := (Rat.cast_lt (K := ℝ)).mpr h
  push_cast at h2
  simp only [← deltaQ_cast]
  exact h2

theorem cert_rows_real : ∀ l ∈ range 33, 11 ≤ l →
    0 < ((βQ l : ℚ) : ℝ) ∧ ∑ i ∈ range 32, |((LQ i l : ℚ) : ℝ)| ≤ 20 * ((βQ l : ℚ) : ℝ) := by
  intro l hl h
  have := cert_rows l hl h
  exact_mod_cast this

def rowExpr (mm vv : ℕ → ℕ → ℝ) (l : ℕ) : ℝ :=
  if l < 8 then mm l 0 * vv l 0 + mm l 1 * vv l 1 + mm l 2 * vv l 2 + mm l 3 * vv l 3
  else if l = 8 then vv 0 0
  else if l = 9 then vv 0 1
  else if l = 10 then vv 1 1
  else if l < 15 then vv (l - 11) 3
  else mm (pairB (l - 15)) 0 * vv (pairA (l - 15)) 0 + mm (pairA (l - 15)) 0 * vv (pairB (l - 15)) 0
    + (mm (pairB (l - 15)) 1 * vv (pairA (l - 15)) 1 + mm (pairA (l - 15)) 1 * vv (pairB (l - 15)) 1)
    + (mm (pairB (l - 15)) 2 * vv (pairA (l - 15)) 2 + mm (pairA (l - 15)) 2 * vv (pairB (l - 15)) 2)
    + (mm (pairB (l - 15)) 3 * vv (pairA (l - 15)) 3 + mm (pairA (l - 15)) 3 * vv (pairB (l - 15)) 3)

theorem row_sum (mm vv : ℕ → ℕ → ℝ) (l : ℕ) (hl : l < 33) :
    ∑ j ∈ range 32, entry (fun n => mm (n / 4) (n % 4)) (code l j) * vv (j / 4) (j % 4) = rowExpr mm vv l := by
  interval_cases l <;> simp [sum_range_succ, entry, code, pairA, pairB, rowExpr] <;> ring

/-- Two gauged configurations in the ball around `center0` coincide if `P` has equality on the 22
contacts and `Y` has `≤` there. -/
theorem local_unique (P Y : ℕ → ℕ → ℝ) (γ Γ : ℝ)
    (hPb : InBall P center0) (hYb : InBall Y center0)
    (hPs : ∀ i < 8, dot P i i = 268435456) (hYs : ∀ i < 8, dot Y i i = 268435456)
    (hP00 : P 0 0 = 0) (hP01 : P 0 1 = 0) (hP11 : P 1 1 = 0)
    (hY00 : Y 0 0 = 0) (hY01 : Y 0 1 = 0) (hY11 : Y 1 1 = 0)
    (hPh : ∀ i < 4, P i 3 = γ) (hYh : ∀ i < 4, Y i 3 ≤ γ)
    (hPp : ∀ t < 18, dot P (pairA t) (pairB t) = Γ) (hYp : ∀ t < 18, dot Y (pairA t) (pairB t) ≤ Γ) :
    ∀ i < 8, ∀ k < 4, Y i k = P i k := by
  set mm : ℕ → ℕ → ℝ := fun i k => (P i k + Y i k) / 32768 with hmm
  set vv : ℕ → ℕ → ℝ := fun i k => Y i k - P i k with hvv
  have hm : ∀ n < 32, |mm (n / 4) (n % 4) - ((mcQ n : ℚ) : ℝ)| ≤ 82 / 16384 := by
    intro n hn
    have h1 := hPb n hn
    have h2 := hYb n hn
    simp only [hmm, mcQ]
    push_cast
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have key := farkas_interval 33 32 (fun l j => entry (fun n => mm (n / 4) (n % 4)) (code l j))
      (fun l j => ((FcQ l j : ℚ) : ℝ)) (fun l j => ((depQ l j : ℚ) : ℝ)) (82 / 16384) 20
      (fun l => ((βQ l : ℚ) : ℝ)) (fun i l => ((LQ i l : ℚ) : ℝ)) (fun l => 11 ≤ l)
      (by
        intro l hl j hj
        have hb := code_bound l hl j hj
        simp only [FcQ, depQ]
        generalize code l j = cd at hb ⊢
        unfold entry
        by_cases h0 : cd = 0
        · simp [h0]
        · by_cases h1 : cd = 1
          · simp [h1]
          · have h2 : 2 ≤ cd := by omega
            simp only [h0, h1, h2, ite_false, ite_true]
            have := hm (cd - 2) (by omega)
            push_cast
            linarith)
      (by norm_num)
      cert_rows_real
      cert_cols_real
      (fun j => vv (j / 4) (j % 4))
      (by
        intro l hl h
        rw [mem_range] at hl
        rw [row_sum mm vv l hl]
        unfold rowExpr
        split_ifs with c1 c2 c3 c4 c5
        · have a := hPs l c1
          have b := hYs l c1
          unfold dot at a b
          simp only [hmm, hvv]
          linear_combination (b - a) / 32768
        · simp only [hvv]; rw [hY00, hP00]; ring
        · simp only [hvv]; rw [hY01, hP01]; ring
        · simp only [hvv]; rw [hY11, hP11]; ring
        · exact absurd (show 11 ≤ l by omega) h
        · exact absurd (show 11 ≤ l by omega) h)
      (by
        intro l hl h
        rw [mem_range] at hl
        rw [row_sum mm vv l hl]
        unfold rowExpr
        have h' : 11 ≤ l := h
        split_ifs with c1 c2 c3 c4 c5
        · omega
        · omega
        · omega
        · omega
        · simp only [hvv]
          have a := hPh (l - 11) (by omega)
          have b := hYh (l - 11) (by omega)
          linarith
        · have a := hPp (l - 15) (by omega)
          have b := hYp (l - 15) (by omega)
          unfold dot at a b
          simp only [hmm, hvv]
          nlinarith)
  intro i hi k hk
  have h := key (4 * i + k) (mem_range.mpr (by omega))
  simp only [hvv] at h
  have e1 : (4 * i + k) / 4 = i := by omega
  have e2 : (4 * i + k) % 4 = k := by omega
  rw [e1, e2] at h
  linarith

end Tammes.Local
