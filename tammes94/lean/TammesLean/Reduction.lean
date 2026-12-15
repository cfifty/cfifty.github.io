import TammesLean.Basic
import TammesLean.SearchSound

open scoped RealInnerProductSpace

namespace Tammes

open Tammes.Search InnerProductSpace

abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- Orthonormal coordinates with the pole `u0` as fourth axis and
`a = (0, 0, +, *)`, `b = (+, 0, *, *)`, `d = (*, +, *, *)`. -/
theorem exists_coords (u0 a b d : E4) (hu0 : ‖u0‖ = 1) :
    ∃ C : Fin 4 → E4 → ℝ,
      (∀ u w, C 0 u * C 0 w + C 1 u * C 1 w + C 2 u * C 2 w + C 3 u * C 3 w = ⟪u, w⟫) ∧
      (∀ w, C 3 w = ⟪u0, w⟫) ∧ C 0 a = 0 ∧ C 1 a = 0 ∧ 0 ≤ C 2 a ∧ 0 ≤ C 0 b ∧ C 1 b = 0 ∧ 0 ≤ C 1 d := by
  let f : Fin 4 → E4 := ![u0, a, b, d]
  let B := gramSchmidtOrthonormalBasis (𝕜 := ℝ) (by simp : Module.finrank ℝ E4 = Fintype.card (Fin 4)) f
  have tri : ∀ i j : Fin 4, i < j → ⟪B j, f i⟫ = 0 := fun i j hij =>
    gramSchmidtOrthonormalBasis_inv_triangular _ f hij
  have par : ∀ u w : E4, ⟪u, B 0⟫ * ⟪B 0, w⟫ + ⟪u, B 1⟫ * ⟪B 1, w⟫ + ⟪u, B 2⟫ * ⟪B 2, w⟫
      + ⟪u, B 3⟫ * ⟪B 3, w⟫ = ⟪u, w⟫ := by
    intro u w
    have := B.sum_inner_mul_inner u w
    rw [Fin.sum_univ_four] at this
    exact this
  have t10 : ⟪B 1, u0⟫ = 0 := tri 0 1 (by decide)
  have t20 : ⟪B 2, u0⟫ = 0 := tri 0 2 (by decide)
  have t30 : ⟪B 3, u0⟫ = 0 := tri 0 3 (by decide)
  have t21 : ⟪B 2, a⟫ = 0 := tri 1 2 (by decide)
  have t31 : ⟪B 3, a⟫ = 0 := tri 1 3 (by decide)
  have t32 : ⟪B 3, b⟫ = 0 := tri 2 3 (by decide)
  have hpole : ∀ w, ⟪u0, w⟫ = ⟪B 0, u0⟫ * ⟪B 0, w⟫ := by
    intro w
    have := par u0 w
    rw [real_inner_comm (B 1) u0, real_inner_comm (B 2) u0, real_inner_comm (B 3) u0,
      real_inner_comm (B 0) u0, t10, t20, t30] at this
    linarith
  have ha0 : ⟪B 0, u0⟫ * ⟪B 0, u0⟫ = 1 := by
    have := hpole u0
    rw [real_inner_self_eq_norm_sq, hu0] at this
    linarith
  let sg : ℝ → ℝ := fun t => if 0 ≤ t then 1 else -1
  have sg2 : ∀ t, sg t * sg t = 1 := by
    intro t; simp only [sg]; split_ifs <;> norm_num
  have sgpos : ∀ t, 0 ≤ sg t * t := by
    intro t; simp only [sg]; split_ifs with h
    · linarith
    · linarith [not_le.mp h]
  refine ⟨![fun w => sg ⟪B 2, b⟫ * ⟪B 2, w⟫, fun w => sg ⟪B 3, d⟫ * ⟪B 3, w⟫,
    fun w => sg ⟪B 1, a⟫ * ⟪B 1, w⟫, fun w => ⟪B 0, u0⟫ * ⟪B 0, w⟫], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u w
    have := par u w
    rw [real_inner_comm (B 0) u, real_inner_comm (B 1) u, real_inner_comm (B 2) u, real_inner_comm (B 3) u] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    have e1 := sg2 ⟪B 2, b⟫
    have e2 := sg2 ⟪B 3, d⟫
    have e3 := sg2 ⟪B 1, a⟫
    linear_combination this + ⟪B 2, u⟫ * ⟪B 2, w⟫ * e1 + ⟪B 3, u⟫ * ⟪B 3, w⟫ * e2
      + ⟪B 1, u⟫ * ⟪B 1, w⟫ * e3 + ⟪B 0, u⟫ * ⟪B 0, w⟫ * ha0
  · intro w
    simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    exact (hpole w).symm
  · simp [t21]
  · simp [t31]
  · simpa using sgpos ⟪B 1, a⟫
  · simpa using sgpos ⟪B 2, b⟫
  · simp [t32]
  · simpa using sgpos ⟪B 3, d⟫

/-- `z i k` are the coordinates, scaled by `2¹⁴`, of the points `p (e i)` (`i < 8`) other than the
pole `p i0`, in a frame as in `exists_coords`. -/
structure Gauged (p : Fin 9 → E4) (i0 : Fin 9) (e : ℕ → Fin 9) (z : ℕ → ℕ → ℝ) : Prop where
  ne : ∀ i < 8, e i ≠ i0
  inj : ∀ i < 8, ∀ j < 8, e i = e j → i = j
  surj : ∀ a, a ≠ i0 → ∃ i < 8, e i = a
  gram : ∀ i < 8, ∀ j < 8, dot z i j = 268435456 * ⟪p (e i), p (e j)⟫
  height : ∀ i < 8, z i 3 = 16384 * ⟪p i0, p (e i)⟫
  g00 : z 0 0 = 0
  g01 : z 0 1 = 0
  g11 : z 1 1 = 0

theorem mem_root (z : ℕ → ℕ → ℝ) (hc : ∀ i < 8, ∀ k < 3, -16384 ≤ z i k ∧ z i k ≤ 16384)
    (hh : ∀ i < 8, -12489 ≤ z i 3 ∧ z i 3 ≤ 2655)
    (g00 : z 0 0 = 0) (g01 : z 0 1 = 0) (g02 : 0 ≤ z 0 2) (g10 : 0 ≤ z 1 0) (g11 : z 1 1 = 0)
    (g21 : 0 ≤ z 2 1) (hlow : -6595 ≤ z 3 3) : Mem z root := by
  intro i hi8 k hk
  have hcc := hc i hi8
  have hhh := hh i hi8
  rcases Nat.lt_or_ge k 3 with hk3 | hk3
  · have b := hcc k hk3
    interval_cases i <;> interval_cases k <;> norm_num [lo, hi, root] <;> constructor <;> linarith [b.1, b.2]
  · have hk3' : k = 3 := by omega
    subst hk3'
    interval_cases i <;> norm_num [lo, hi, root] <;> constructor <;> linarith [hhh.1, hhh.2]

/-- A configuration with a pole has coordinates in the root box of the checker. -/
theorem reduction (p : Fin 9 → E4) (hp : ∀ i, ‖p i‖ = 1) (hpair : ∀ i j, i ≠ j → ⟪p i, p j⟫ ≤ cstar)
    (i0 : Fin 9) (hpole : ∀ j, j ≠ i0 → -(12489 / 16384 : ℝ) ≤ ⟪p i0, p j⟫) :
    ∃ (e : ℕ → Fin 9) (z : ℕ → ℕ → ℝ), Gauged p i0 e z ∧ Adm z ∧ Mem z root := by
  let hgt : Fin 8 → ℝ := fun k => ⟪p i0, p (i0.succAbove k)⟫
  let σ := Tuple.sortDesc hgt
  let e : Fin 8 → Fin 9 := fun i => i0.succAbove (σ i)
  have hanti : ∀ i j : Fin 8, i ≤ j → ⟪p i0, p (e j)⟫ ≤ ⟪p i0, p (e i)⟫ :=
    fun i j hij => Tuple.antitone_sortDesc hgt hij
  have hne : ∀ i, e i ≠ i0 := fun i => Fin.succAbove_ne i0 _
  have hinj : Function.Injective e := Fin.succAbove_right_injective.comp σ.injective
  have hsurj : ∀ a, a ≠ i0 → ∃ i, e i = a := by
    intro a ha
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq ha
    exact ⟨σ.symm k, by simp [e, hk]⟩
  let q : ℕ → E4 := fun i => if h : i < 8 then p (e ⟨i, h⟩) else 0
  have hqn : ∀ i (h : i < 8), q i = p (e ⟨i, h⟩) := by intro i h; simp [q, h]
  have hq : ∀ i : Fin 8, q i = p (e i) := fun i => hqn i i.isLt
  have qnorm : ∀ i < 8, ⟪q i, q i⟫ = 1 := by
    intro i h; rw [hqn i h, real_inner_self_eq_norm_sq, hp]; norm_num
  have qpair : ∀ i < 8, ∀ j < 8, i ≠ j → ⟪q i, q j⟫ ≤ cstar := by
    intro i hi j hj hij
    rw [hqn i hi, hqn j hj]
    exact hpair _ _ (fun h => hij (by have := hinj h; simpa using this))
  have qanti : ∀ i j, i ≤ j → j < 8 → ⟪p i0, q j⟫ ≤ ⟪p i0, q i⟫ := by
    intro i j hij hj
    rw [hqn i (by omega), hqn j hj]
    exact hanti _ _ hij
  have qlow : ∀ i < 8, -(12489 / 16384 : ℝ) ≤ ⟪p i0, q i⟫ := by
    intro i h; rw [hqn i h]; exact hpole _ (hne _)
  have qhigh : ∀ i < 8, ⟪p i0, q i⟫ ≤ cstar := by
    intro i h; rw [hqn i h]; exact hpair _ _ (hne _).symm
  obtain ⟨C, hC, hC3, c0a, c1a, c2a, c0b, c1b, c1d⟩ := exists_coords (p i0) (q 0) (q 1) (q 2) (hp i0)
  let z : ℕ → ℕ → ℝ := fun i k => 16384 * C (Fin.ofNat 4 k) (q i)
  have z0 : ∀ i, z i 0 = 16384 * C 0 (q i) := fun _ => rfl
  have z1 : ∀ i, z i 1 = 16384 * C 1 (q i) := fun _ => rfl
  have z2 : ∀ i, z i 2 = 16384 * C 2 (q i) := fun _ => rfl
  have z3 : ∀ i, z i 3 = 16384 * ⟪p i0, q i⟫ := fun i => by rw [← hC3]; rfl
  have S : ∀ i < 8, C 0 (q i) * C 0 (q i) + C 1 (q i) * C 1 (q i) + C 2 (q i) * C 2 (q i)
      + C 3 (q i) * C 3 (q i) = 1 := fun i h => (hC (q i) (q i)).trans (qnorm i h)
  have hlt_CC := cstar_lt_CC
  have hlt_ht := cstar_lt_htop
  have hlt_sg := cstar_lt_sigma
  let eN : ℕ → Fin 9 := fun i => if h : i < 8 then e ⟨i, h⟩ else i0
  have hqe : ∀ i < 8, q i = p (eN i) := by intro i h; simp [q, eN, h]
  refine ⟨eN, z, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i h; simp only [eN, h, ↓reduceDIte]; exact hne _
  · intro i hi j hj h
    simp only [eN, hi, hj, ↓reduceDIte] at h
    have := hinj h
    simpa using this
  · intro a ha
    obtain ⟨i, hi⟩ := hsurj a ha
    exact ⟨i.val, i.isLt, by simp [eN, hi]⟩
  · intro i hi j hj
    unfold dot
    rw [z0, z1, z2, z0, z1, z2, z3, z3, ← hqe i hi, ← hqe j hj, ← hC (q i) (q j), hC3, hC3]
    ring
  · intro i hi; rw [z3, hqe i hi]
  · rw [z0, c0a]; ring
  · rw [z1, c1a]; ring
  · rw [z1, c1b]; ring
  · intro i h
    rw [z0, z1, z2, z3, ← hC3]
    linear_combination 268435456 * S i h
  · intro i hi j hj hij
    rw [z0, z1, z2, z0, z1, z2, z3, z3, ← hC3, ← hC3]
    have h1 := hC (q i) (q j)
    have h2 := qpair i hi j hj hij
    nlinarith
  · intro i h
    rw [z3, z3]
    have := qanti i (i + 1) (by omega) (by omega)
    linarith
  · apply mem_root
    · intro i hi k hk
      have s := S i hi
      interval_cases k
      · rw [z0]; constructor <;>
          nlinarith [sq_nonneg (C 0 (q i) - 1), sq_nonneg (C 0 (q i) + 1), mul_self_nonneg (C 1 (q i)),
            mul_self_nonneg (C 2 (q i)), mul_self_nonneg (C 3 (q i))]
      · rw [z1]; constructor <;>
          nlinarith [sq_nonneg (C 1 (q i) - 1), sq_nonneg (C 1 (q i) + 1), mul_self_nonneg (C 0 (q i)),
            mul_self_nonneg (C 2 (q i)), mul_self_nonneg (C 3 (q i))]
      · rw [z2]; constructor <;>
          nlinarith [sq_nonneg (C 2 (q i) - 1), sq_nonneg (C 2 (q i) + 1), mul_self_nonneg (C 0 (q i)),
            mul_self_nonneg (C 1 (q i)), mul_self_nonneg (C 3 (q i))]
    · intro i hi
      rw [z3]
      have := qlow i hi
      have := qhigh i hi
      constructor <;> linarith
    · rw [z0, c0a]; ring
    · rw [z1, c1a]; ring
    · rw [z2]; linarith
    · rw [z0]; linarith
    · rw [z1, c1b]; ring
    · rw [z1]; linarith
    · rw [z3]
      by_contra hcon
      have h3 : ⟪p i0, q 3⟫ < -(6595 / 16384 : ℝ) := by
        have := not_le.mp hcon; linarith
      have hH : ∀ m : Fin 5, ⟪p i0, q (m + 3)⟫ < -(6595 / 16384 : ℝ) := fun m =>
        lt_of_le_of_lt (qanti 3 (m + 3) (by omega) (by omega)) h3
      let w : Fin 5 → Fin 3 → ℝ := fun m => ![C 0 (q (m + 3)), C 1 (q (m + 3)), C 2 (q (m + 3))]
      apply no_five_obtuse w
      intro m n hmn
      have hd : w m ⬝ᵥ w n = C 0 (q (m + 3)) * C 0 (q (n + 3)) + C 1 (q (m + 3)) * C 1 (q (n + 3))
          + C 2 (q (m + 3)) * C 2 (q (n + 3)) := by
        simp [w, dotProduct, Fin.sum_univ_three]
      rw [hd]
      have h1 := hC (q (m + 3)) (q (n + 3))
      have h2 := qpair (m + 3) (by omega) (n + 3) (by omega) (by
        intro h; exact hmn (Fin.ext (by omega)))
      have ha := hH m
      have hb := hH n
      rw [hC3, hC3] at h1
      nlinarith [mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)]

end Tammes
