import TammesLean.Reduction
import TammesLean.Local
import TammesLean.Config
import TammesLean.Run

/-! The Tammes problem for 9 points on `S³`: `tammes_bound`, `tammes_attained`, `tammes_unique`. -/

open scoped RealInnerProductSpace

namespace Tammes

open Tammes.Search Tammes.Local Finset

/-- Permute the lower four of the 8 points by `r`. -/
def relab (r : List ℕ) (i : ℕ) : ℕ := if i < 4 then i else 4 + r.getD (i - 4) 0

set_option maxRecDepth 100000 in
theorem relab_table : ∀ s ∈ perms4, ∃ r ∈ perms4, ∀ n ∈ range 32,
    (centerOf s).getD (4 * relab r (n / 4) + n % 4) 0 = center0.getD n 0 := by decide +kernel

theorem perms4_perm : ∀ r ∈ perms4, (∀ m ∈ range 4, r.getD m 0 < 4) ∧
    (∀ m ∈ range 4, ∀ n ∈ range 4, r.getD m 0 = r.getD n 0 → m = n) ∧
    (∀ t ∈ range 4, ∃ m ∈ range 4, r.getD m 0 = t) := by decide

theorem relab_lt8 {r : List ℕ} (hr : r ∈ perms4) {i : ℕ} (hi : i < 8) : relab r i < 8 := by
  unfold relab
  split_ifs with h
  · omega
  · have := (perms4_perm r hr).1 (i - 4) (mem_range.mpr (by omega))
    omega

theorem relab_inj {r : List ℕ} (hr : r ∈ perms4) {i j : ℕ} (hi : i < 8) (hj : j < 8)
    (h : relab r i = relab r j) : i = j := by
  have h1 := (perms4_perm r hr).1
  have h2 := (perms4_perm r hr).2.1
  unfold relab at h
  split_ifs at h with a b b
  · exact h
  · have := h1 (j - 4) (mem_range.mpr (by omega)); omega
  · have := h1 (i - 4) (mem_range.mpr (by omega)); omega
  · have := h2 (i - 4) (mem_range.mpr (by omega)) (j - 4) (mem_range.mpr (by omega)) (by omega)
    omega

theorem relab_surj {r : List ℕ} (hr : r ∈ perms4) {i' : ℕ} (hi' : i' < 8) : ∃ i < 8, relab r i = i' := by
  by_cases h : i' < 4
  · exact ⟨i', hi', by simp [relab, h]⟩
  · obtain ⟨m, hm, hmt⟩ := (perms4_perm r hr).2.2 (i' - 4) (mem_range.mpr (by omega))
    rw [mem_range] at hm
    refine ⟨4 + m, by omega, ?_⟩
    unfold relab
    split_ifs with h4
    · omega
    · have : 4 + m - 4 = m := by omega
      rw [this, hmt]; omega

theorem gauged_relabel {p : Fin 9 → E4} {i0 : Fin 9} {e : ℕ → Fin 9} {z : ℕ → ℕ → ℝ} (hG : Gauged p i0 e z)
    {r : List ℕ} (hr : r ∈ perms4) :
    Gauged p i0 (fun i => e (relab r i)) (fun i k => z (relab r i) k) where
  ne := fun i hi => hG.ne _ (relab_lt8 hr hi)
  inj := fun i hi j hj h => relab_inj hr hi hj (hG.inj _ (relab_lt8 hr hi) _ (relab_lt8 hr hj) h)
  surj := fun a ha => by
    obtain ⟨i', hi', hia⟩ := hG.surj a ha
    obtain ⟨i, hi, hii⟩ := relab_surj hr hi'
    exact ⟨i, hi, by simp only [hii, hia]⟩
  gram := fun i hi j hj => hG.gram _ (relab_lt8 hr hi) _ (relab_lt8 hr hj)
  height := fun i hi => hG.height _ (relab_lt8 hr hi)
  g00 := by simpa [relab] using hG.g00
  g01 := by simpa [relab] using hG.g01
  g11 := by simpa [relab] using hG.g11

/-- A configuration with a pole has gauged coordinates in the ball around `center0`. -/
theorem normal_form (p : Fin 9 → E4) (hp : ∀ i, ‖p i‖ = 1) (hpair : ∀ i j, i ≠ j → ⟪p i, p j⟫ ≤ cstar)
    (i0 : Fin 9) (hpole : ∀ j, j ≠ i0 → -(12489 / 16384 : ℝ) ≤ ⟪p i0, p j⟫) :
    ∃ (f : ℕ → Fin 9) (w : ℕ → ℕ → ℝ), Gauged p i0 f w ∧ InBall w center0 := by
  obtain ⟨e, z, hG, hAdm, hMem⟩ := reduction p hp hpair i0 hpole
  obtain ⟨x, hx, hball⟩ := searchAll_sound search_ok hAdm hMem
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  obtain ⟨r, hr, htab⟩ := relab_table s hs
  refine ⟨_, _, gauged_relabel hG hr, ?_⟩
  intro n hn
  have hlt : relab r (n / 4) < 8 := relab_lt8 hr (by omega)
  have h := hball (4 * relab r (n / 4) + n % 4) (by omega)
  have e1 : (4 * relab r (n / 4) + n % 4) / 4 = relab r (n / 4) := by omega
  have e2 : (4 * relab r (n / 4) + n % 4) % 4 = n % 4 := by omega
  rw [e1, e2, htab n (mem_range.mpr hn)] at h
  exact h

theorem ball_coord {P : ℕ → ℕ → ℝ} {x : Array Int} (h : InBall P x) (i k : ℕ) (hi : i < 8) (hk : k < 4) :
    ((x.getD (4 * i + k) 0 - 82 : ℤ) : ℝ) ≤ P i k ∧ P i k ≤ ((x.getD (4 * i + k) 0 + 82 : ℤ) : ℝ) := by
  have := h (4 * i + k) (by omega)
  rw [show (4 * i + k) / 4 = i by omega, show (4 * i + k) % 4 = k by omega] at this
  push_cast
  exact this

/-- Lower bound for coordinate `k` of the inner product of a contact pair, over the ball. -/
def lowProd (t k : ℕ) : Int :=
  mulmin (center0.getD (4 * pairA t + k) 0 - 82) (center0.getD (4 * pairA t + k) 0 + 82)
    (center0.getD (4 * pairB t + k) 0 - 82) (center0.getD (4 * pairB t + k) 0 + 82)

theorem lowProd_pos : ∀ t ∈ range 18, 0 < lowProd t 0 + lowProd t 1 + lowProd t 2 + lowProd t 3 := by decide

theorem pair_facts : ∀ t ∈ range 18, pairA t < 8 ∧ pairB t < 8 ∧ pairA t ≠ pairB t := by decide

theorem ball_dot_pos {P : ℕ → ℕ → ℝ} (h : InBall P center0) (t : ℕ) (ht : t < 18) :
    0 < dot P (pairA t) (pairB t) := by
  obtain ⟨ha, hb, _⟩ := pair_facts t (mem_range.mpr ht)
  have M := fun k (hk : k < 4) => mulmin_le _ _ _ _ _ _ (ball_coord h (pairA t) k ha hk).1
    (ball_coord h (pairA t) k ha hk).2 (ball_coord h (pairB t) k hb hk).1 (ball_coord h (pairB t) k hb hk).2
  have M0 := M 0 (by norm_num)
  have M1 := M 1 (by norm_num)
  have M2 := M 2 (by norm_num)
  have M3 := M 3 (by norm_num)
  have hpos := (Int.cast_lt (R := ℝ)).mpr (lowProd_pos t (mem_range.mpr ht))
  unfold lowProd at hpos
  unfold dot
  push_cast at hpos
  linarith

theorem center_height : ∀ i ∈ range 4, center0.getD (4 * i + 3) 0 = 2654 := by decide

/-- Uniqueness: nine unit vectors in `ℝ⁴` with pairwise inner products `≤ cstar` have, after
relabelling, the Gram matrix of `optConfig`. -/
theorem tammes_unique (p : Fin 9 → E4) (hp : ∀ i, ‖p i‖ = 1) (hpair : ∀ i j, i ≠ j → ⟪p i, p j⟫ ≤ cstar) :
    ∃ σ : Equiv.Perm (Fin 9), ∀ i j, ⟪p i, p j⟫ = ⟪optConfig (σ i), optConfig (σ j)⟫ := by
  obtain ⟨i0, hpole⟩ := exists_pole p hp (12489 / 16384) cstar (by norm_num) (by norm_num)
    cstar_lt_tau.le hpair
  obtain ⟨f, w, hG, hB⟩ := normal_form p hp hpair i0 (by intro j hj; have := hpole j hj; linarith)
  obtain ⟨f', w', hG', hB'⟩ := normal_form optConfig opt_norm opt_inner_le 0 opt_pole
  have hpp : ∀ a, ⟪p a, p a⟫ = 1 := fun a => by rw [real_inner_self_eq_norm_sq, hp]; norm_num
  have heq : ∀ i < 8, ∀ k < 4, w i k = w' i k := by
    refine local_unique w' w (16384 * cstar) (268435456 * cstar) hB' hB ?_ ?_ hG'.g00 hG'.g01 hG'.g11
      hG.g00 hG.g01 hG.g11 ?_ ?_ ?_ ?_
    · intro i hi; rw [hG'.gram i hi i hi, opt_inner_self]; ring
    · intro i hi; rw [hG.gram i hi i hi, hpp]; ring
    · intro i hi
      rw [hG'.height i (by omega)]
      rcases opt_inner 0 (f' i) (hG'.ne i (by omega)).symm with h | h
      · rw [h]
      · exfalso
        have h1 := (ball_coord hB' i 3 (by omega) (by norm_num)).1
        rw [center_height i (mem_range.mpr hi), hG'.height i (by omega)] at h1
        norm_num at h1
        linarith
    · intro i hi
      rw [hG.height i (by omega)]
      have := hpair i0 (f i) (hG.ne i (by omega)).symm
      linarith
    · intro t ht
      obtain ⟨ha, hb, hab⟩ := pair_facts t (mem_range.mpr ht)
      have hpos := ball_dot_pos hB' t ht
      rw [hG'.gram _ ha _ hb] at hpos ⊢
      rcases opt_inner (f' (pairA t)) (f' (pairB t)) (fun h => hab (hG'.inj _ ha _ hb h)) with h | h
      · rw [h]
      · exfalso; linarith
    · intro t ht
      obtain ⟨ha, hb, hab⟩ := pair_facts t (mem_range.mpr ht)
      rw [hG.gram _ ha _ hb]
      have := hpair (f (pairA t)) (f (pairB t)) (fun h => hab (hG.inj _ ha _ hb h))
      linarith
  have hgram : ∀ i < 8, ∀ j < 8, ⟪p (f i), p (f j)⟫ = ⟪optConfig (f' i), optConfig (f' j)⟫ := by
    intro i hi j hj
    have h1 := hG.gram i hi j hj
    have h2 := hG'.gram i hi j hj
    unfold dot at h1 h2
    rw [heq i hi 0 (by norm_num), heq i hi 1 (by norm_num), heq i hi 2 (by norm_num), heq i hi 3 (by norm_num),
      heq j hj 0 (by norm_num), heq j hj 1 (by norm_num), heq j hj 2 (by norm_num), heq j hj 3 (by norm_num)] at h1
    linarith
  have hheight : ∀ i < 8, ⟪p i0, p (f i)⟫ = ⟪optConfig 0, optConfig (f' i)⟫ := by
    intro i hi
    have h1 := hG.height i hi
    have h2 := hG'.height i hi
    rw [heq i hi 3 (by norm_num)] at h1
    linarith
  have hex : ∀ a : Fin 9, ∃ n : ℕ, a ≠ i0 → n < 8 ∧ f n = a := by
    intro a
    by_cases h : a = i0
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨n, hn, hf⟩ := hG.surj a h
      exact ⟨n, fun _ => ⟨hn, hf⟩⟩
  choose g hg using hex
  let σ : Fin 9 → Fin 9 := fun a => if a = i0 then 0 else f' (g a)
  have hσ : ∀ a b, ⟪p a, p b⟫ = ⟪optConfig (σ a), optConfig (σ b)⟫ := by
    intro a b
    by_cases ha : a = i0 <;> by_cases hb : b = i0
    · simp only [σ, ha, hb, ite_true]; rw [hpp, opt_inner_self]
    · simp only [σ, ha, hb, ite_true, ite_false]
      obtain ⟨hn, hf⟩ := hg b hb
      rw [← hheight (g b) hn, hf]
    · simp only [σ, ha, hb, ite_true, ite_false]
      obtain ⟨hn, hf⟩ := hg a ha
      rw [real_inner_comm, real_inner_comm (optConfig 0), ← hheight (g a) hn, hf]
    · simp only [σ, ha, hb, ite_false]
      obtain ⟨hn, hf⟩ := hg a ha
      obtain ⟨hn', hf'⟩ := hg b hb
      rw [← hgram (g a) hn (g b) hn', hf, hf']
  have hinj : Function.Injective σ := by
    intro a b hab
    by_contra hne
    have h1 := hσ a b
    rw [hab, opt_inner_self] at h1
    have h2 := hpair a b hne
    linarith [cstar_lt]
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj), hσ⟩

/-- `optConfig` attains the bound. -/
theorem tammes_attained :
    (∀ i, ‖optConfig i‖ = 1) ∧ ∀ i j, i ≠ j → ⟪optConfig i, optConfig j⟫ ≤ cstar :=
  ⟨opt_norm, opt_inner_le⟩

/-- The Tammes bound for 9 points on `S³`: two of them have inner product `≥ cstar`. -/
theorem tammes_bound (p : Fin 9 → E4) (hp : ∀ i, ‖p i‖ = 1) : ∃ i j, i ≠ j ∧ cstar ≤ ⟪p i, p j⟫ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨σ, hσ⟩ := tammes_unique p hp (fun i j hij => (hcon i j hij).le)
  have h := hσ (σ.symm 0) (σ.symm 1)
  simp only [Equiv.apply_symm_apply] at h
  rw [opt_contact] at h
  have := hcon (σ.symm 0) (σ.symm 1) (fun e => by
    have := σ.symm.injective e
    exact absurd this (by decide))
  linarith

/-- The bound as an angle: two of the points are within `arccos cstar ≈ 80.676°`. -/
theorem tammes_angle (p : Fin 9 → E4) (hp : ∀ i, ‖p i‖ = 1) :
    ∃ i j, i ≠ j ∧ InnerProductGeometry.angle (p i) (p j) ≤ Real.arccos cstar := by
  obtain ⟨i, j, hij, h⟩ := tammes_bound p hp
  refine ⟨i, j, hij, ?_⟩
  unfold InnerProductGeometry.angle
  rw [hp i, hp j, mul_one, div_one]
  exact Real.arccos_le_arccos h

end Tammes
