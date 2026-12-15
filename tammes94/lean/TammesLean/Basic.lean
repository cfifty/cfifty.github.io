import Mathlib

open scoped RealInnerProductSpace

namespace Tammes

def poly (t : ℝ) : ℝ := 16 * t ^ 3 - 16 * t ^ 2 - 4 * t + 1

theorem poly_strictAnti {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1 / 4) : poly b < poly a := by
  have h1 : a * a ≤ a / 4 := by nlinarith
  have h2 : b * b ≤ b / 4 := by nlinarith
  have h3 : a * b ≤ b / 4 := by nlinarith
  have key : poly b - poly a = (b - a) * (16 * (a * a + a * b + b * b) - 16 * (a + b) - 4) := by
    unfold poly; ring
  have hneg : 16 * (a * a + a * b + b * b) - 16 * (a + b) - 4 < 0 := by nlinarith
  nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr hab) hneg]

theorem exists_root : ∃ c : ℝ, 0 < c ∧ c < 1 / 4 ∧ poly c = 0 := by
  have hcont : ContinuousOn poly (Set.Icc 0 (1 / 4)) := by
    unfold poly; fun_prop
  have h0 : (0 : ℝ) ∈ Set.Icc (poly (1 / 4)) (poly 0) := by
    constructor <;> norm_num [poly]
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 4) hcont h0
  refine ⟨c, ?_, ?_, hc0⟩
  · rcases eq_or_lt_of_le hc.1 with h | h
    · rw [← h] at hc0; norm_num [poly] at hc0
    · exact h
  · rcases eq_or_lt_of_le hc.2 with h | h
    · rw [h] at hc0; norm_num [poly] at hc0
    · exact h

/-- The optimal cosine `c ≈ 0.16201519961`: the root of `16c³ - 16c² - 4c + 1` in `(0, 1/4)`. -/
noncomputable def cstar : ℝ := Classical.choose exists_root

theorem cstar_pos : 0 < cstar := (Classical.choose_spec exists_root).1
theorem cstar_lt : cstar < 1 / 4 := (Classical.choose_spec exists_root).2.1
theorem cstar_root : poly cstar = 0 := (Classical.choose_spec exists_root).2.2

theorem cstar_lt_of_neg {t : ℝ} (h0 : 0 ≤ t) (ht : poly t < 0) : cstar < t := by
  by_contra h
  rcases eq_or_lt_of_le (not_lt.mp h) with e | l
  · rw [e, cstar_root] at ht; exact lt_irrefl _ ht
  · have := poly_strictAnti h0 l cstar_lt.le
    rw [cstar_root] at this; linarith

theorem cstar_lt_CC : cstar < 43490624 / 268435456 := cstar_lt_of_neg (by norm_num) (by norm_num [poly])
theorem cstar_lt_htop : cstar < 2655 / 16384 := cstar_lt_of_neg (by norm_num) (by norm_num [poly])
theorem cstar_lt_tau : cstar < 2 * (12489 / 16384) ^ 2 - 1 :=
  cstar_lt_of_neg (by norm_num) (by norm_num [poly])
theorem cstar_lt_sigma : cstar < (6595 / 16384) ^ 2 := cstar_lt_of_neg (by norm_num) (by norm_num [poly])
theorem cstar_lt' : cstar < 0.163 := cstar_lt_of_neg (by norm_num) (by norm_num [poly])

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem inner_gt_of_two_partners (x y z : E) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (τ : ℝ)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) (h1 : ⟪x, y⟫ < -τ) (h2 : ⟪x, z⟫ < -τ) : 2 * τ ^ 2 - 1 < ⟪y, z⟫ := by
  set a := ⟪x, y⟫ with ha
  set b := ⟪x, z⟫ with hb
  set g := ⟪y, z⟫ with hg
  have hxx : ⟪x, x⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have hyy : ⟪y, y⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hy]; norm_num
  have hzz : ⟪z, z⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hz]; norm_num
  have hyx : ⟪y, x⟫ = a := real_inner_comm _ _
  have hzx : ⟪z, x⟫ = b := real_inner_comm _ _
  have ha1 : -1 ≤ a := by
    have := abs_real_inner_le_norm x y; rw [hx, hy] at this; exact (abs_le.mp (by simpa using this)).1
  have hb1 : -1 ≤ b := by
    have := abs_real_inner_le_norm x z; rw [hx, hz] at this; exact (abs_le.mp (by simpa using this)).1
  have cs := real_inner_mul_inner_self_le (y - a • x) (z - b • x)
  have e1 : ⟪y - a • x, z - b • x⟫ = g - a * b := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hxx, hyx, ← hb, ← hg]
    simp
  have e2 : ⟪y - a • x, y - a • x⟫ = 1 - a * a := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hxx, hyx, hyy, ← ha]
    simp
  have e3 : ⟪z - b • x, z - b • x⟫ = 1 - b * b := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hxx, hzx, hzz, ← hb]
    simp
  rw [e1, e2, e3] at cs
  have A0 : 0 ≤ 1 - a * a := by nlinarith
  have B0 : 0 ≤ 1 - b * b := by nlinarith
  have A1 : 1 - a * a < 1 - τ ^ 2 := by nlinarith
  have B1 : 1 - b * b < 1 - τ ^ 2 := by nlinarith
  have hpos : 0 < 1 - τ ^ 2 := by nlinarith
  have hprod : (1 - a * a) * (1 - b * b) < (1 - τ ^ 2) * (1 - τ ^ 2) := by
    calc (1 - a * a) * (1 - b * b) ≤ (1 - a * a) * (1 - τ ^ 2) := by
          exact mul_le_mul_of_nonneg_left B1.le A0
      _ < (1 - τ ^ 2) * (1 - τ ^ 2) := by
          exact mul_lt_mul_of_pos_right A1 hpos
  have hab : τ ^ 2 < a * b := by nlinarith
  have hsq : (g - a * b) * (g - a * b) < (1 - τ ^ 2) * (1 - τ ^ 2) := lt_of_le_of_lt cs hprod
  have : -(1 - τ ^ 2) < g - a * b := by
    by_contra hc
    have hc' : g - a * b ≤ -(1 - τ ^ 2) := not_lt.mp hc
    nlinarith
  linarith

/-- Among 9 unit vectors with pairwise inner products `≤ c ≤ 2τ² - 1`, one has no partner:
no other vector with inner product `< -τ`. -/
theorem exists_pole (p : Fin 9 → E) (hp : ∀ i, ‖p i‖ = 1) (τ c : ℝ) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hcτ : c ≤ 2 * τ ^ 2 - 1) (hpair : ∀ i j, i ≠ j → ⟪p i, p j⟫ ≤ c) :
    ∃ i0, ∀ j, j ≠ i0 → -τ ≤ ⟪p i0, p j⟫ := by
  by_contra hcon
  push Not at hcon
  choose f hf using hcon
  have huniq : ∀ i j k, j ≠ i → k ≠ i → ⟪p i, p j⟫ < -τ → ⟪p i, p k⟫ < -τ → j = k := by
    intro i j k _ _ h1 h2
    by_contra hjk
    have := inner_gt_of_two_partners (p i) (p j) (p k) (hp i) (hp j) (hp k) τ hτ0 hτ1 h1 h2
    have := hpair j k hjk
    linarith
  have hinv : ∀ i, f (f i) = i := by
    intro i
    have h1 := hf (f i)
    have h2 : ⟪p (f i), p i⟫ < -τ := by rw [real_inner_comm]; exact (hf i).2
    exact huniq (f i) (f (f i)) i h1.1 (hf i).1.symm h1.2 h2
  have hiter : f^[2 ^ 1] = id := by
    funext i; simp [hinv]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmod := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := 1) hiter
  have hempty : IsEmpty (Function.fixedPoints f) := ⟨fun ⟨i, hi⟩ => (hf i).1 hi⟩
  have h0 : Fintype.card (Function.fixedPoints f) = 0 := Fintype.card_eq_zero
  rw [h0, Fintype.card_fin] at hmod
  exact absurd hmod (by decide)

end Geometry

/-- `ℝ³` has no five pairwise obtuse vectors. -/
theorem no_five_obtuse (w : Fin 5 → Fin 3 → ℝ) (h : ∀ i j, i ≠ j → w i ⬝ᵥ w j < 0) : False := by
  let v : Fin 4 → Fin 3 → ℝ := fun i => w i.castSucc
  have hdep : ¬ LinearIndependent ℝ v := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp at this
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨g, hg, i1, hi1⟩ := hdep
  have hv : ∀ i j : Fin 4, i ≠ j → v i ⬝ᵥ v j < 0 := fun i j hij =>
    h _ _ (fun e => hij (Fin.castSucc_injective _ e))
  have hv4 : ∀ i : Fin 4, v i ⬝ᵥ w (Fin.last 4) < 0 := fun i =>
    h _ _ (Fin.castSucc_lt_last i).ne
  let gp : Fin 4 → ℝ := fun i => max (g i) 0
  let gn : Fin 4 → ℝ := fun i => max (-g i) 0
  have hgp : ∀ i, 0 ≤ gp i := fun i => le_max_right _ _
  have hgn : ∀ i, 0 ≤ gn i := fun i => le_max_right _ _
  have hsplit : ∀ i, g i = gp i - gn i := by
    intro i; simp only [gp, gn]
    rcases le_total 0 (g i) with h0 | h0
    · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
  have hprod : ∀ i, gp i * gn i = 0 := by
    intro i; simp only [gp, gn]
    rcases le_total 0 (g i) with h0 | h0
    · rw [max_eq_right (by linarith : -g i ≤ 0)]; ring
    · rw [max_eq_right h0]; ring
  have hu : ∑ i, gp i • v i = ∑ i, gn i • v i := by
    have : ∑ i, (gp i • v i - gn i • v i) = 0 := by
      rw [← hg]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [hsplit i, sub_smul]
    rw [Finset.sum_sub_distrib] at this
    exact sub_eq_zero.mp this
  have huu : (∑ i, gp i • v i) ⬝ᵥ (∑ j, gn j • v j) ≤ 0 := by
    rw [sum_dotProduct]
    refine Finset.sum_nonpos fun i _ => ?_
    rw [dotProduct_sum]
    refine Finset.sum_nonpos fun j _ => ?_
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      have e : gp i * (gn i * (v i ⬝ᵥ v i)) = (gp i * gn i) * (v i ⬝ᵥ v i) := by ring
      rw [e, hprod i]; simp
    · exact mul_nonpos_of_nonneg_of_nonpos (hgp i) (mul_nonpos_of_nonneg_of_nonpos (hgn j) (hv i j hij).le)
  have hu0 : ∑ i, gp i • v i = 0 := by
    have h1 : (∑ i, gp i • v i) ⬝ᵥ (∑ i, gp i • v i) ≤ 0 := by
      have h2 := huu
      rw [← hu] at h2
      exact h2
    have h3 : 0 ≤ (∑ i, gp i • v i) ⬝ᵥ (∑ i, gp i • v i) := by
      unfold dotProduct; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact dotProduct_self_eq_zero.mp (le_antisymm h1 h3)
  have hun0 : ∑ i, gn i • v i = 0 := hu ▸ hu0
  have zero : ∀ c : Fin 4 → ℝ, (∀ i, 0 ≤ c i) → ∑ i, c i • v i = 0 → ∀ i, c i = 0 := by
    intro c hc h0 i
    have hs : ∑ i, c i * (v i ⬝ᵥ w (Fin.last 4)) = 0 := by
      have := congrArg (fun u => u ⬝ᵥ w (Fin.last 4)) h0
      simpa [sum_dotProduct, smul_dotProduct] using this
    have hterm : ∀ i ∈ Finset.univ, c i * (v i ⬝ᵥ w (Fin.last 4)) ≤ 0 := fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (hc i) (hv4 i).le
    have := (Finset.sum_eq_zero_iff_of_nonpos hterm).mp hs i (Finset.mem_univ i)
    exact (mul_eq_zero.mp this).resolve_right (hv4 i).ne
  exact hi1 (by rw [hsplit i1, zero gp hgp hu0 i1, zero gn hgn hun0 i1]; ring)

end Tammes
