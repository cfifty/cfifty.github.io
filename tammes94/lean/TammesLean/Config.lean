import TammesLean.Reduction

open scoped RealInnerProductSpace

namespace Tammes

/-- `√(3c+1)` as a rational function of `c = cstar`. -/
noncomputable def optB : ℝ := (1 - cstar - 16 * cstar ^ 2 - 8 * cstar ^ 3) / (12 * cstar ^ 2)
noncomputable def optS : ℝ := Real.sqrt (1 - cstar)
/-- `√((1-c²)/3)` -/
noncomputable def optA : ℝ := cstar * (2 + optB) / optS
noncomputable def optD : ℝ := optS / 2
noncomputable def optH : ℝ := -optB / 2

noncomputable def vec (x y z h : ℝ) : E4 := !₂[x, y, z, h]

theorem inner_vec (x y z h x' y' z' h' : ℝ) :
    ⟪vec x y z h, vec x' y' z' h'⟫ = x * x' + y * y' + z * z' + h * h' := by
  simp [vec, PiLp.inner_apply, Fin.sum_univ_four]
  ring

noncomputable def cx : Fin 9 → ℝ := ![0, optA, optA, -optA, -optA, -optD, -optD, optD, optD]
noncomputable def cy : Fin 9 → ℝ := ![0, optA, -optA, optA, -optA, -optD, optD, -optD, optD]
noncomputable def cz : Fin 9 → ℝ := ![0, optA, -optA, -optA, optA, -optD, optD, optD, -optD]
noncomputable def ch : Fin 9 → ℝ := ![1, cstar, cstar, cstar, cstar, optH, optH, optH, optH]

/-- The optimum: point `0` is the pole, `1..4` the upper tetrahedron, `5..8` the lower one. -/
noncomputable def optConfig (i : Fin 9) : E4 := vec (cx i) (cy i) (cz i) (ch i)

theorem opt_inner_eq (i j : Fin 9) :
    ⟪optConfig i, optConfig j⟫ = cx i * cx j + cy i * cy j + cz i * cz j + ch i * ch j := inner_vec ..

theorem optB_def : 12 * cstar ^ 2 * optB = 1 - cstar - 16 * cstar ^ 2 - 8 * cstar ^ 3 := by
  have h := cstar_pos
  unfold optB
  field_simp

theorem optB_sq : optB * optB = 3 * cstar + 1 := by
  have h := cstar_pos
  have hd := optB_def
  have hp : 16 * cstar ^ 3 - 16 * cstar ^ 2 - 4 * cstar + 1 = 0 := cstar_root
  have hc2 : (12 * cstar ^ 2) ^ 2 ≠ 0 := by positivity
  have : (12 * cstar ^ 2) ^ 2 * (optB * optB - (3 * cstar + 1)) = 0 := by
    linear_combination (12 * cstar ^ 2 * optB + (1 - cstar - 16 * cstar ^ 2 - 8 * cstar ^ 3)) * hd
      + (cstar - 1) ^ 2 * (4 * cstar + 1) * hp
  have := (mul_eq_zero.mp this).resolve_left hc2
  linarith

theorem optB_pos : 0 < optB := by
  have h := cstar_pos
  have h1 := cstar_lt'
  have hd := optB_def
  have : 0 < 12 * cstar ^ 2 * optB := by
    rw [hd]; nlinarith [mul_pos h h, mul_pos (mul_pos h h) h]
  by_contra hneg
  have hle : optB ≤ 0 := not_lt.mp hneg
  nlinarith [mul_pos h h]

theorem optS_pos : 0 < optS := Real.sqrt_pos.mpr (by linarith [cstar_lt])
theorem optS_sq : optS * optS = 1 - cstar := Real.mul_self_sqrt (by linarith [cstar_lt])

theorem optD_sq : optD * optD = (1 - cstar) / 4 := by
  unfold optD; have := optS_sq; linear_combination this / 4

theorem optAD : optA * optD = cstar + cstar * optB / 2 := by
  have := optS_pos
  unfold optA optD
  field_simp

theorem optA_sq : optA * optA = (1 - cstar ^ 2) / 3 := by
  have hs := optS_pos
  have hs2 := optS_sq
  have hB := optB_sq
  have hd := optB_def
  have e : optA * optA * (optS * optS) = cstar ^ 2 * (2 + optB) ^ 2 := by
    unfold optA; field_simp
  rw [hs2] at e
  have hne : (1 - cstar) ≠ 0 := by linarith [cstar_lt]
  have : (1 - cstar) * (optA * optA - (1 - cstar ^ 2) / 3) = 0 := by
    linear_combination e + cstar ^ 2 * hB + (1 / 3) * hd
  have := (mul_eq_zero.mp this).resolve_left hne
  linarith

theorem opt_inner_self (i : Fin 9) : ⟪optConfig i, optConfig i⟫ = 1 := by
  have haa := optA_sq
  have hdd := optD_sq
  have hB := optB_sq
  rw [opt_inner_eq]
  fin_cases i <;> simp [cx, cy, cz, ch, optH] <;> nlinarith

theorem opt_norm (i : Fin 9) : ‖optConfig i‖ = 1 := by
  have h := opt_inner_self i
  rw [real_inner_self_eq_norm_sq] at h
  have h0 := norm_nonneg (optConfig i)
  nlinarith

set_option maxHeartbeats 4000000 in
theorem opt_inner (i j : Fin 9) (hij : i ≠ j) :
    ⟪optConfig i, optConfig j⟫ = cstar ∨ ⟪optConfig i, optConfig j⟫ < 0 := by
  have haa := optA_sq
  have hdd := optD_sq
  have had := optAD
  have hB := optB_sq
  have hBp := optB_pos
  have hc := cstar_pos
  have hc1 := cstar_lt
  have hcc : cstar * cstar < 1 / 16 := by nlinarith
  have hcB : 0 < cstar * optB := mul_pos hc hBp
  rw [opt_inner_eq]
  fin_cases i <;> fin_cases j <;> simp [cx, cy, cz, ch, optH] at hij ⊢ <;>
    first
    | (left; linarith)
    | (right; linarith)

theorem opt_inner_le (i j : Fin 9) (hij : i ≠ j) : ⟪optConfig i, optConfig j⟫ ≤ cstar := by
  rcases opt_inner i j hij with h | h
  · exact h.le
  · exact h.le.trans cstar_pos.le

theorem opt_contact : ⟪optConfig 0, optConfig 1⟫ = cstar := by
  rw [opt_inner_eq]; simp [cx, cy, cz, ch]

theorem opt_pole (j : Fin 9) (hj : j ≠ 0) : -(12489 / 16384 : ℝ) ≤ ⟪optConfig 0, optConfig j⟫ := by
  have hB := optB_sq
  have hBp := optB_pos
  have hc := cstar_pos
  have hc1 := cstar_lt
  have hB2 : optB ≤ 3 / 2 := by nlinarith
  rw [opt_inner_eq]
  fin_cases j <;> simp [cx, cy, cz, ch, optH] at hj ⊢ <;> linarith

end Tammes
