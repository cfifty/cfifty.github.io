import Mathlib
import TammesSearch

/-! Soundness of the checker: `searchAll_sound`. -/

namespace Tammes.Search

/-- What the checker assumes about a configuration `z i k` (`i < 8`, `k < 4`, scaled by `2¹⁴`). -/
structure Adm (z : ℕ → ℕ → ℝ) : Prop where
  sphere : ∀ i < 8, z i 0 ^ 2 + z i 1 ^ 2 + z i 2 ^ 2 + z i 3 ^ 2 = 268435456
  pair : ∀ i < 8, ∀ j < 8, i ≠ j →
    z i 0 * z j 0 + z i 1 * z j 1 + z i 2 * z j 2 + z i 3 * z j 3 ≤ 43490624
  order : ∀ i < 7, z (i + 1) 3 ≤ z i 3

def Mem (z : ℕ → ℕ → ℝ) (b : Box) : Prop :=
  ∀ i < 8, ∀ k < 4, (lo b i k : ℝ) ≤ z i k ∧ z i k ≤ (hi b i k : ℝ)

/-- `z` is within `RHO` of the centre `x`. -/
def InBall (z : ℕ → ℕ → ℝ) (x : Array Int) : Prop :=
  ∀ n < 32, ((x.getD n 0 : ℤ) : ℝ) - 82 ≤ z (n / 4) (n % 4) ∧ z (n / 4) (n % 4) ≤ ((x.getD n 0 : ℤ) : ℝ) + 82

def dot (z : ℕ → ℕ → ℝ) (a b : ℕ) : ℝ := z a 0 * z b 0 + z a 1 * z b 1 + z a 2 * z b 2 + z a 3 * z b 3

theorem getD_set (b : Array Int) (n m : ℕ) (v d : Int) :
    (b.setIfInBounds n v).getD m d = if n = m ∧ n < b.size then v else b.getD m d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases h : n = m
  · subst h
    by_cases h2 : n < b.size
    · simp [h2]
    · simp [h2]
  · simp [h]

theorem mem_setHi {z : ℕ → ℕ → ℝ} {b : Box} (h : Mem z b) (i k : ℕ) (hk : k < 4) (v : Int)
    (hv : z i k ≤ (v : ℝ)) : Mem z (setHi b i k v) := by
  intro i' hi' k' hk'
  have := h i' hi' k' hk'
  simp only [lo, hi, setHi, getD_set] at this ⊢
  constructor
  · split_ifs with hc
    · omega
    · exact this.1
  · split_ifs with hc
    · have h1 : i = i' := by omega
      have h2 : k = k' := by omega
      subst h1; subst h2; exact hv
    · exact this.2

theorem mem_setLo {z : ℕ → ℕ → ℝ} {b : Box} (h : Mem z b) (i k : ℕ) (hk : k < 4) (v : Int)
    (hv : (v : ℝ) ≤ z i k) : Mem z (setLo b i k v) := by
  intro i' hi' k' hk'
  have := h i' hi' k' hk'
  simp only [lo, hi, setLo, getD_set] at this ⊢
  constructor
  · split_ifs with hc
    · have h1 : i = i' := by omega
      have h2 : k = k' := by omega
      subst h1; subst h2; exact hv
    · exact this.1
  · split_ifs with hc
    · omega
    · exact this.2

theorem mem_setBoth {z : ℕ → ℕ → ℝ} {b : Box} (h : Mem z b) (i k : ℕ) (hk : k < 4) (p q : Int)
    (hp : (p : ℝ) ≤ z i k) (hq : z i k ≤ (q : ℝ)) : Mem z (setHi (setLo b i k p) i k q) :=
  mem_setHi (mem_setLo h i k hk p hp) i k hk q hq

theorem lin_min (a b s t : ℝ) (h1 : a ≤ s) (h2 : s ≤ b) : min (a * t) (b * t) ≤ s * t := by
  rcases le_total 0 t with ht | ht
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right h1 ht)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right h2 ht)

theorem mulmin_le (a b c d : Int) (s t : ℝ) (h1 : (a : ℝ) ≤ s) (h2 : s ≤ b) (h3 : (c : ℝ) ≤ t) (h4 : t ≤ d) :
    ((mulmin a b c d : Int) : ℝ) ≤ s * t := by
  have e : ((mulmin a b c d : Int) : ℝ) = min (min ((a : ℝ) * c) (a * d)) (min ((b : ℝ) * c) (b * d)) := by
    unfold mulmin; push_cast; rfl
  rw [e]
  have k1 := lin_min a b s t h1 h2
  have k2 : min ((a : ℝ) * c) (a * d) ≤ a * t := by
    have := lin_min c d t a h3 h4; rwa [mul_comm (c : ℝ), mul_comm (d : ℝ), mul_comm t] at this
  have k3 : min ((b : ℝ) * c) (b * d) ≤ b * t := by
    have := lin_min c d t b h3 h4; rwa [mul_comm (c : ℝ), mul_comm (d : ℝ), mul_comm t] at this
  calc min (min ((a : ℝ) * c) (a * d)) (min ((b : ℝ) * c) (b * d)) ≤ min (a * t) (b * t) := min_le_min k2 k3
    _ ≤ s * t := k1

theorem minsq_le (a b : Int) (t : ℝ) (h1 : (a : ℝ) ≤ t) (h2 : t ≤ b) : ((minsq a b : Int) : ℝ) ≤ t ^ 2 := by
  unfold minsq
  split_ifs with h
  · simpa using sq_nonneg t
  · rw [Int.cast_min]; push_cast
    rw [not_and_or] at h
    rcases h with h | h
    · have ha : (0 : ℝ) < a := by exact_mod_cast (not_le.mp h)
      exact (min_le_left _ _).trans (by nlinarith)
    · have hb : (b : ℝ) < 0 := by exact_mod_cast (not_le.mp h)
      exact (min_le_right _ _).trans (by nlinarith)

theorem sq_le_maxsq (a b : Int) (t : ℝ) (h1 : (a : ℝ) ≤ t) (h2 : t ≤ b) : t ^ 2 ≤ ((maxsq a b : Int) : ℝ) := by
  unfold maxsq
  rw [Int.cast_max]; push_cast
  rcases le_total 0 t with ht | ht
  · exact le_max_of_le_right (by nlinarith)
  · exact le_max_of_le_left (by nlinarith)

theorem cutHi_sound (test : Int → Int → Bool) (Good : ℝ → Prop)
    (htest : ∀ a b, test a b = true → ∀ t : ℝ, (a : ℝ) ≤ t → t ≤ b → ¬ Good t)
    (t0 p q : Int) (t : ℝ) (hg : Good t) (hp : (p : ℝ) ≤ t) (hq : t ≤ q) :
    t ≤ ((cutHi test t0 p q : Int) : ℝ) := by
  unfold cutHi
  dsimp only
  split_ifs with h1 h2 h3
  · exfalso
    have hs : ((max t0 p : Int) : ℝ) ≤ t := le_trans (by exact_mod_cast h3) hp
    exact htest _ _ h2 t hs hq hg
  · by_contra hc
    exact htest _ _ h2 t (le_of_lt (not_le.mp hc)) hq hg
  · exact hq
  · exact hq

theorem cutLo_sound (test : Int → Int → Bool) (Good : ℝ → Prop)
    (htest : ∀ a b, test a b = true → ∀ t : ℝ, (a : ℝ) ≤ t → t ≤ b → ¬ Good t)
    (t1 p q : Int) (t : ℝ) (hg : Good t) (hp : (p : ℝ) ≤ t) (hq : t ≤ q) :
    ((cutLo test t1 p q : Int) : ℝ) ≤ t := by
  unfold cutLo
  dsimp only
  split_ifs with h1 h2 h3
  · exfalso
    have hs : t ≤ ((min t1 q : Int) : ℝ) := le_trans hq (by exact_mod_cast h3)
    exact htest _ _ h2 t hp hs hg
  · by_contra hc
    exact htest _ _ h2 t hp (le_of_lt (not_le.mp hc)) hg
  · exact hp
  · exact hp

theorem U2_cast : ((U2 : Int) : ℝ) = 268435456 := by norm_num [U2]
theorem CC_cast : ((CC : Int) : ℝ) = 43490624 := by norm_num [CC]

theorem sphereCoord_sound (rmn rmx p q : Int) (rest t : ℝ) (h1 : (rmn : ℝ) ≤ rest) (h2 : rest ≤ rmx)
    (h3 : rest + t ^ 2 = 268435456) (hp : (p : ℝ) ≤ t) (hq : t ≤ q) :
    ((sphereCoord rmn rmx p q).1 : ℝ) ≤ t ∧ t ≤ ((sphereCoord rmn rmx p q).2 : ℝ) := by
  have hB : ∀ a b, (decide (U2 < rmn + minsq a b)) = true → ∀ t' : ℝ, (a : ℝ) ≤ t' → t' ≤ b →
      ¬ (rest + t' ^ 2 = 268435456) := by
    intro a b hab t' ha hb hc
    have k1 := minsq_le a b t' ha hb
    have k3 := (Int.cast_lt (R := ℝ)).mpr (of_decide_eq_true hab)
    rw [U2_cast] at k3
    push_cast at k3
    linarith
  have hS : ∀ a b, (decide (rmx + maxsq a b < U2)) = true → ∀ t' : ℝ, (a : ℝ) ≤ t' → t' ≤ b →
      ¬ (rest + t' ^ 2 = 268435456) := by
    intro a b hab t' ha hb hc
    have k1 := sq_le_maxsq a b t' ha hb
    have k3 := (Int.cast_lt (R := ℝ)).mpr (of_decide_eq_true hab)
    rw [U2_cast] at k3
    push_cast at k3
    linarith
  have hq1 := cutHi_sound _ _ hB (isqrt (U2 - rmn) + 1) p q t h3 hp hq
  have hp1 := cutLo_sound _ _ hB (-(isqrt (U2 - rmn) + 1)) p _ t h3 hp hq1
  have hp2 := cutLo_sound _ _ hS (isqrt (U2 - rmx - 1)) _ _ t h3 hp1 hq1
  have hq2a := cutHi_sound _ _ hS (-(isqrt (U2 - rmx - 1))) _ _ t h3 hp2 hq1
  have hq2b := cutHi_sound _ _ hS (-(isqrt (U2 - rmx - 1))) _ _ t h3 hp1 hq1
  unfold sphereCoord
  dsimp only
  split_ifs <;> exact ⟨by assumption, by assumption⟩

section
attribute [local irreducible] sphereCoord

theorem sphereCoordStep_sound {z : ℕ → ℕ → ℝ} {b : Box} (hm : Mem z b) {i k : ℕ} (hi8 : i < 8) (hk : k < 4)
    (rmn rmx : Int) (rest : ℝ) (h1 : (rmn : ℝ) ≤ rest) (h2 : rest ≤ rmx)
    (h3 : rest + z i k ^ 2 = 268435456) : Mem z (sphereCoordStep b i k rmn rmx) := by
  have A := sphereCoord_sound rmn rmx _ _ rest _ h1 h2 h3 (hm i hi8 k hk).1 (hm i hi8 k hk).2
  unfold sphereCoordStep
  dsimp only
  split_ifs with h0 h
  · exact hm
  · have := (Int.cast_lt (R := ℝ)).mpr h
    linarith [A.1, A.2]
  · exact mem_setBoth hm i k hk _ _ A.1 A.2

end

section
attribute [local irreducible] sphereCoordStep minsq maxsq

theorem sphereStep_sound {z : ℕ → ℕ → ℝ} (hz : Adm z) {b : Box} (hm : Mem z b) (i : ℕ) (hi8 : i < 8) :
    Mem z (sphereStep b i) := by
  have hs := hz.sphere i hi8
  have n := fun k (hk : k < 4) => minsq_le _ _ _ (hm i hi8 k hk).1 (hm i hi8 k hk).2
  have x := fun k (hk : k < 4) => sq_le_maxsq _ _ _ (hm i hi8 k hk).1 (hm i hi8 k hk).2
  have n0 := n 0 (by norm_num)
  have n1 := n 1 (by norm_num)
  have n2 := n 2 (by norm_num)
  have n3 := n 3 (by norm_num)
  have x0 := x 0 (by norm_num)
  have x1 := x 1 (by norm_num)
  have x2 := x 2 (by norm_num)
  have x3 := x 3 (by norm_num)
  unfold sphereStep
  dsimp only
  split_ifs with h0 h1
  · exact hm
  · exfalso
    rcases h1 with h | h <;>
    · have k := (Int.cast_lt (R := ℝ)).mpr h
      rw [U2_cast] at k
      push_cast at k
      linarith
  · refine sphereCoordStep_sound (sphereCoordStep_sound (sphereCoordStep_sound (sphereCoordStep_sound hm
      hi8 (k := 0) (by norm_num) _ _ (z i 1 ^ 2 + z i 2 ^ 2 + z i 3 ^ 2) ?_ ?_ ?_)
      hi8 (k := 1) (by norm_num) _ _ (z i 0 ^ 2 + z i 2 ^ 2 + z i 3 ^ 2) ?_ ?_ ?_)
      hi8 (k := 2) (by norm_num) _ _ (z i 0 ^ 2 + z i 1 ^ 2 + z i 3 ^ 2) ?_ ?_ ?_)
      hi8 (k := 3) (by norm_num) _ _ (z i 0 ^ 2 + z i 1 ^ 2 + z i 2 ^ 2) ?_ ?_ ?_
    all_goals first
      | linarith
      | (push_cast; linarith)

end

section
attribute [local irreducible] cutHi cutLo mulmin

theorem shave_sound (a bb rest p q : Int) (s t : ℝ) (ha : (a : ℝ) ≤ s) (hb : s ≤ bb)
    (hst : (rest : ℝ) + s * t ≤ 43490624) (hp : (p : ℝ) ≤ t) (hq : t ≤ q) :
    ((shave a bb rest p q).1 : ℝ) ≤ t ∧ t ≤ ((shave a bb rest p q).2 : ℝ) := by
  have hT : ∀ x y, (decide (CC < rest + mulmin a bb x y)) = true → ∀ t' : ℝ, (x : ℝ) ≤ t' → t' ≤ y →
      ¬ ((rest : ℝ) + s * t' ≤ 43490624) := by
    intro x y hxy t' hx hy hc
    have k1 := mulmin_le a bb x y s t' ha hb hx hy
    have k3 := (Int.cast_lt (R := ℝ)).mpr (of_decide_eq_true hxy)
    rw [CC_cast] at k3
    push_cast at k3
    linarith
  have hH : ∀ t0 : Int, t ≤ ((cutHi (fun x y => decide (CC < rest + mulmin a bb x y)) t0 p q : Int) : ℝ) :=
    fun t0 => cutHi_sound _ _ hT t0 p q t hst hp hq
  have hL : ∀ t1 : Int, ((cutLo (fun x y => decide (CC < rest + mulmin a bb x y)) t1 p q : Int) : ℝ) ≤ t :=
    fun t1 => cutLo_sound _ _ hT t1 p q t hst hp hq
  have hL2 : ∀ t0 t1 : Int, ((cutLo (fun x y => decide (CC < rest + mulmin a bb x y)) t1 p
      (cutHi (fun x y => decide (CC < rest + mulmin a bb x y)) t0 p q) : Int) : ℝ) ≤ t :=
    fun t0 t1 => cutLo_sound _ _ hT t1 p _ t hst hp (hH t0)
  unfold shave
  dsimp only
  by_cases c1 : 0 ≤ CC - rest
  · simp only [c1, ↓reduceIte]
    by_cases c2 : 0 < a
    · simp only [c2, ↓reduceIte]; exact ⟨hp, hH _⟩
    · simp only [c2, ↓reduceIte]
      by_cases c3 : bb < 0
      · simp only [c3, ↓reduceIte]; exact ⟨hL _, hq⟩
      · simp only [c3, ↓reduceIte]; exact ⟨hp, hq⟩
  · simp only [c1, ↓reduceIte]
    split_ifs
    all_goals first
      | exact ⟨hp, hH _⟩
      | exact ⟨hL2 _ _, hH _⟩

end

section
attribute [local irreducible] shave

theorem pairCoord_sound {z : ℕ → ℕ → ℝ} {b : Box} (hm : Mem z b) {i j k : ℕ} (hi8 : i < 8) (hj8 : j < 8)
    (hk : k < 4) (rest : Int) (hst : (rest : ℝ) + z i k * z j k ≤ 43490624) :
    Mem z (pairCoord b i j k rest) := by
  obtain ⟨ha, hb⟩ := hm i hi8 k hk
  obtain ⟨hp, hq⟩ := hm j hj8 k hk
  have J := shave_sound _ _ rest _ _ (z i k) (z j k) ha hb hst hp hq
  have I := shave_sound _ _ rest _ _ (z j k) (z i k) J.1 J.2 (by rw [mul_comm]; exact hst) ha hb
  unfold pairCoord
  dsimp only
  split_ifs with h0 h1 h2
  · exact hm
  · have := (Int.cast_lt (R := ℝ)).mpr h1
    linarith [J.1, J.2]
  · have := (Int.cast_lt (R := ℝ)).mpr h2
    linarith [I.1, I.2]
  · exact mem_setBoth (mem_setBoth hm j k hk _ _ J.1 J.2) i k hk _ _ I.1 I.2

end

section
attribute [local irreducible] pairCoord mulmin

theorem pairStep_sound {z : ℕ → ℕ → ℝ} (hz : Adm z) {b : Box} (hm : Mem z b) (i j : ℕ) (hi8 : i < 8)
    (hj8 : j < 8) (hij : i ≠ j) : Mem z (pairStep b i j) := by
  have hp := hz.pair i hi8 j hj8 hij
  have M := fun k (hk : k < 4) =>
    mulmin_le _ _ _ _ _ _ (hm i hi8 k hk).1 (hm i hi8 k hk).2 (hm j hj8 k hk).1 (hm j hj8 k hk).2
  have M0 := M 0 (by norm_num)
  have M1 := M 1 (by norm_num)
  have M2 := M 2 (by norm_num)
  have M3 := M 3 (by norm_num)
  unfold pairStep
  dsimp only
  split_ifs with h0 h1
  · exact hm
  · have k := (Int.cast_lt (R := ℝ)).mpr h1
    rw [CC_cast] at k
    push_cast at k
    linarith
  · refine pairCoord_sound (pairCoord_sound (pairCoord_sound (pairCoord_sound hm
      hi8 hj8 (k := 0) (by norm_num) _ ?_) hi8 hj8 (k := 1) (by norm_num) _ ?_)
      hi8 hj8 (k := 2) (by norm_num) _ ?_) hi8 hj8 (k := 3) (by norm_num) _ ?_
    all_goals (push_cast; linarith)

end

theorem foldl_inv {α β : Type} (P : β → Prop) (f : β → α → β) (l : List α)
    (h : ∀ a ∈ l, ∀ b, P b → P (f b a)) (b : β) (hb : P b) : P (l.foldl f b) := by
  induction l generalizing b with
  | nil => simpa using hb
  | cons a l ih =>
    simp only [List.foldl_cons]
    exact ih (fun a' ha' => h a' (List.mem_cons_of_mem _ ha')) _ (h a List.mem_cons_self b hb)

theorem orderDown_sound {z : ℕ → ℕ → ℝ} (hz : Adm z) {b : Box} (hm : Mem z b) (i : ℕ) (hi7 : i < 7) :
    Mem z (orderDown b i) := by
  unfold orderDown
  split_ifs
  · exact mem_setHi hm (i + 1) 3 (by norm_num) _ ((hz.order i hi7).trans (hm i (by omega) 3 (by norm_num)).2)
  · exact hm

theorem orderUp_sound {z : ℕ → ℕ → ℝ} (hz : Adm z) {b : Box} (hm : Mem z b) (i : ℕ) (hi7 : i < 7) :
    Mem z (orderUp b i) := by
  unfold orderUp
  split_ifs
  · exact mem_setLo hm i 3 (by norm_num) _ ((hm (i + 1) (by omega) 3 (by norm_num)).1.trans (hz.order i hi7))
  · exact hm

theorem propagate_sound {z : ℕ → ℕ → ℝ} (hz : Adm z) {b : Box} (hm : Mem z b) : Mem z (propagate b) := by
  have round_sound : ∀ b, Mem z b → Mem z (round b) := by
    intro b hm
    unfold round orderStep
    refine foldl_inv (Mem z) _ _ (fun a ha b' hb' => ?_) _ (foldl_inv (Mem z) _ _ (fun a ha b' hb' => ?_) _
      (foldl_inv (Mem z) _ _ (fun a ha b' hb' => ?_) _ (foldl_inv (Mem z) _ _ (fun a ha b' hb' => ?_) _ hm)))
    · have h3 : a.1 < 8 ∧ a.2 < 8 ∧ a.1 ≠ a.2 := by
        revert a; unfold pairList; decide
      exact pairStep_sound hz hb' a.1 a.2 h3.1 h3.2.1 h3.2.2
    · exact sphereStep_sound hz hb' a (by simp at ha; omega)
    · exact orderUp_sound hz hb' a (by simp at ha; omega)
    · exact orderDown_sound hz hb' a (by simp at ha; omega)
  exact round_sound _ (round_sound _ hm)

theorem isEmpty_false {z : ℕ → ℕ → ℝ} {b : Box} (hm : Mem z b) : isEmpty b = false := by
  by_contra h
  rw [Bool.not_eq_false] at h
  unfold isEmpty at h
  rw [List.any_eq_true] at h
  obtain ⟨n, hn, hlt⟩ := h
  rw [List.mem_range] at hn
  have := hm (n / 4) (by omega) (n % 4) (by omega)
  have k := (Int.cast_lt (R := ℝ)).mpr (of_decide_eq_true hlt)
  linarith [this.1, this.2]

/-- `z` lies in one of the 24 final balls. -/
def Final (z : ℕ → ℕ → ℝ) : Prop := ∃ x ∈ centers, InBall z x

theorem isFinal_sound {z : ℕ → ℕ → ℝ} {b : Box} (hm : Mem z b) (h : isFinal b = true) : Final z := by
  unfold isFinal at h
  rw [List.any_eq_true] at h
  obtain ⟨x, hx, hb⟩ := h
  refine ⟨x, hx, ?_⟩
  unfold inBall at hb
  rw [List.all_eq_true] at hb
  intro n hn
  have h1 := of_decide_eq_true (hb n (List.mem_range.mpr hn))
  have := hm (n / 4) (by omega) (n % 4) (by omega)
  have k1 := (Int.cast_le (R := ℝ)).mpr h1.1
  have k2 := (Int.cast_le (R := ℝ)).mpr h1.2
  have hR : ((RHO : ℤ) : ℝ) = 82 := by norm_num [RHO]
  push_cast at k1 k2
  rw [hR] at k1 k2
  constructor <;> linarith [this.1, this.2]

/-- `z` is in a final ball or in one of the boxes `acc`. -/
def Covered (z : ℕ → ℕ → ℝ) (acc : Array Box) : Prop := Final z ∨ ∃ b ∈ acc, Mem z b

theorem covered_push {z : ℕ → ℕ → ℝ} {b : Box} {acc : Array Box} (h : Mem z b ∨ Covered z acc) :
    Covered z (acc.push b) := by
  rcases h with hm | hf | ⟨b', hb', hm'⟩
  · exact Or.inr ⟨b, Array.mem_push_self, hm⟩
  · exact Or.inl hf
  · exact Or.inr ⟨b', Array.mem_push_of_mem _ hb', hm'⟩

theorem leaves_sound {z : ℕ → ℕ → ℝ} (hz : Adm z) (fuel : ℕ) : ∀ (b : Box) (acc : Array Box),
    Mem z b ∨ Covered z acc → Covered z (leaves fuel b acc) := by
  have closed : ∀ b acc, Mem z b ∨ Covered z acc →
      (isEmpty (propagate b) || isFinal (propagate b)) = true → Covered z acc := by
    intro b acc h e
    rcases h with hm | hc
    · have hm' := propagate_sound hz hm
      rw [isEmpty_false hm', Bool.false_or] at e
      exact Or.inl (isFinal_sound hm' e)
    · exact hc
  have opened : ∀ b acc, Mem z b ∨ Covered z acc → Covered z (acc.push (propagate b)) :=
    fun b acc h => covered_push (h.imp_left (propagate_sound hz))
  induction fuel with
  | zero =>
    intro b acc h
    rw [leaves]
    dsimp only
    split_ifs with e
    · exact closed b acc h e
    · exact opened b acc h
  | succ fuel ih =>
    intro b acc h
    rw [leaves]
    dsimp only
    split_ifs with e e2
    · exact closed b acc h e
    · exact opened b acc h
    · rcases h with hm | hc
      · have hm' := propagate_sound hz hm
        rcases le_total (z (choose (propagate b) / 4) (choose (propagate b) % 4))
          (((lo (propagate b) (choose (propagate b) / 4) (choose (propagate b) % 4)
            + hi (propagate b) (choose (propagate b) / 4) (choose (propagate b) % 4)) / 2 : ℤ) : ℝ) with hle | hle
        · exact ih _ _ (Or.inr (ih _ _ (Or.inl (mem_setHi hm' _ _ (by omega) _ hle))))
        · exact ih _ _ (Or.inl (mem_setLo hm' _ _ (by omega) _ hle))
      · exact ih _ _ (Or.inr (ih _ _ (Or.inr hc)))

/-- If `searchAll` succeeds, every admissible configuration in the root box lies in a final ball. -/
theorem searchAll_sound {d fuel : ℕ} (h : searchAll d fuel = true) {z : ℕ → ℕ → ℝ} (hz : Adm z)
    (hm : Mem z root) : Final z := by
  rcases leaves_sound hz d root #[] (Or.inl hm) with hf | ⟨b, hb, hmb⟩
  · exact hf
  · have h1 : (leaves fuel b #[]).isEmpty = true := by
      unfold searchAll at h
      rw [Array.all_eq_true'] at h
      exact h _ (Array.mem_map.mpr ⟨b, hb, rfl⟩)
    rcases leaves_sound hz fuel b #[] (Or.inl hmb) with hf | ⟨b', hb', _⟩
    · exact hf
    · rw [Array.isEmpty_iff.mp h1] at hb'
      simp at hb'

end Tammes.Search
