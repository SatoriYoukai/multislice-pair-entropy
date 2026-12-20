import Multislice.Basic

/-!
The sharp comparison between the symmetrized biased two-point entropy
and the fair one. The only calculus input beyond derivatives of binary
entropy and log is the mean value theorem.
-/

noncomputable section

open Real Set

namespace Multislice

namespace TwoPoint

/-- A function vanishing at both endpoints with horizontal tangent at
the left cannot dip below zero if its curvature never changes from
strictly negative to strictly positive in that order. -/
private theorem curvature_test (f g h : ℝ → ℝ)
    (f0 : f 0 = 0) (f1 : f 1 = 0) (g0 : g 0 = 0)
    (cf : Continuous f)
    (df : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (g x) x)
    (dg : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivAt g (h x) x)
    (sign : ∀ r t, 0 < r → r < t → t < 1 → h r < 0 → 0 < h t → False)
    {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) : 0 ≤ f z := by
  rcases hz₀.eq_or_lt with e | hz
  · rw [← e, f0]
  rcases hz₁.eq_or_lt with e | hz'
  · rw [e, f1]
  by_contra! hn
  obtain ⟨x, hx, ex⟩ := exists_hasDerivAt_eq_slope f g hz cf.continuousOn
    (fun u hu ↦ df u ⟨hu.1, hu.2.trans hz'⟩)
  obtain ⟨y, hy, ey⟩ := exists_hasDerivAt_eq_slope f g hz' cf.continuousOn
    (fun u hu ↦ df u ⟨hz.trans hu.1, hu.2⟩)
  have gx : g x < 0 := by
    rw [ex, f0, sub_zero, sub_zero]
    exact div_neg_of_neg_of_pos hn hz
  have gy : 0 < g y := by
    rw [ey, f1]
    exact div_pos (sub_pos.mpr hn) (sub_pos.mpr hz')
  have hxy := hx.2.trans hy.1
  have cg : ∀ a b : ℝ, 0 ≤ a → b < 1 → ContinuousOn g (Icc a b) := by
    intro a b ha hb u hu
    exact (dg u ⟨ha.trans hu.1, hu.2.trans_lt hb⟩).continuousAt.continuousWithinAt
  obtain ⟨r, hr, er⟩ := exists_hasDerivAt_eq_slope g h hx.1
    (cg 0 x le_rfl (hx.2.trans hz'))
    (fun u hu ↦ dg u ⟨hu.1.le, hu.2.trans (hx.2.trans hz')⟩)
  obtain ⟨t, ht, et⟩ := exists_hasDerivAt_eq_slope g h hxy
    (cg x y hx.1.le hy.2)
    (fun u hu ↦ dg u ⟨(hx.1.trans hu.1).le, hu.2.trans hy.2⟩)
  apply sign r t hr.1 (hr.2.trans ht.1) (ht.2.trans hy.2)
  · rw [er, g0, sub_zero, sub_zero]
    exact div_neg_of_neg_of_pos gx hx.1
  · rw [et]
    exact div_pos (sub_pos.mpr (gx.trans gy)) (sub_pos.mpr hxy)

private def A (u : ℝ) : ℝ := log 2 - binEntropy ((1 + u) / 2)

private def B (u : ℝ) : ℝ := (log ((1 + u) / 2) - log (1 - (1 + u) / 2)) / 2

private theorem A_zero : A 0 = 0 := by
  simp [A, one_div]

private theorem A_one : A 1 = log 2 := by
  rw [A, show (1 + (1 : ℝ)) / 2 = 1 by norm_num, binEntropy_one, sub_zero]

private theorem B_zero : B 0 = 0 := by
  rw [B, show 1 - (1 + (0 : ℝ)) / 2 = (1 + (0 : ℝ)) / 2 by norm_num]
  simp

private theorem A_abs (u : ℝ) : A |u| = A u := by
  rcases le_or_gt 0 u with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, A, A, show (1 + -u) / 2 = 1 - (1 + u) / 2 by ring,
        binEntropy_one_sub]

private theorem A_deriv {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    HasDerivAt A (B u) u := by
  have h₀ : (1 + u) / 2 ≠ 0 := by linarith [hu.1]
  have h₁ : (1 + u) / 2 ≠ 1 := by linarith [hu.2]
  have d := ((hasDerivAt_id' u).const_add 1).div_const 2
  have hd := ((hasDerivAt_binEntropy h₀ h₁).comp u d).const_sub (log 2)
  convert! hd using 1
  unfold B
  ring

private theorem B_deriv {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    HasDerivAt B (1 / (1 - u ^ 2)) u := by
  have h₀ : (1 + u) / 2 ≠ 0 := by linarith [hu.1]
  have h₁ : 1 - (1 + u) / 2 ≠ 0 := by linarith [hu.2]
  have hp : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
  have d := ((hasDerivAt_id' u).const_add 1).div_const 2
  have hd := ((d.log h₀).sub ((d.const_sub 1).log h₁)).div_const 2
  convert! hd using 1
  change 1 / (1 - u ^ 2) = ((1 / 2) / ((1 + u) / 2) - (-(1 / 2)) / (1 - (1 + u) / 2)) / 2
  have hpAdd : 1 + u ≠ 0 := by linarith [hu.1]
  have hpSub : 1 - u ≠ 0 := by linarith [hu.2]
  rw [show 1 - (1 + u) / 2 = (1 - u) / 2 by ring]
  field_simp [hpAdd, hpSub, hp]
  ring

private theorem mul_mem {u v : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    u * v ∈ Ico (0 : ℝ) 1 := by
  refine ⟨mul_nonneg hu.1 hv.1, ?_⟩
  exact (mul_le_of_le_one_right hu.1 hv.2).trans_lt hu.2

private theorem denom_pos {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]

private def curvature (v u : ℝ) : ℝ :=
  (log 2 * v ^ 2) / (1 - (u * v) ^ 2) - A v / (1 - u ^ 2)

private theorem curvature_sign {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1)
    (r t : ℝ) (hr : 0 < r) (hrt : r < t) (ht : t < 1)
    (hr' : curvature v r < 0) (ht' : 0 < curvature v t) : False := by
  have hr₀ : r ∈ Ico (0 : ℝ) 1 := ⟨hr.le, hrt.trans ht⟩
  have ht₀ : t ∈ Ico (0 : ℝ) 1 := ⟨(hr.trans hrt).le, ht⟩
  have er := (div_lt_div_iff₀ (denom_pos (mul_mem hr₀ hv)) (denom_pos hr₀)).mp
    (sub_neg.mp hr')
  have et := (div_lt_div_iff₀ (denom_pos ht₀) (denom_pos (mul_mem ht₀ hv))).mp
    (sub_pos.mp ht')
  have bound : 0 ≤ log 2 - A v := by
    rw [A, sub_sub_cancel]
    exact binEntropy_nonneg (by linarith [hv.1]) (by linarith [hv.2])
  have inc : 0 ≤ t ^ 2 - r ^ 2 := by nlinarith [sq_nonneg (t - r)]
  have step := mul_nonneg (mul_nonneg (sq_nonneg v) bound) inc
  linarith only [er, et, step]

private theorem product_bound {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) : A v * A u ≤ log 2 * A (u * v) := by
  let f := fun x : ℝ ↦ log 2 * A (x * v) - A v * A x
  let g := fun x : ℝ ↦ log 2 * (B (x * v) * v) - A v * B x
  apply sub_nonneg.mp
  refine curvature_test f g (curvature v) ?_ ?_ ?_ ?_ ?_ ?_ (curvature_sign hv) hu.1 hu.2
  · simp [f, A_zero]
  · simp [f, A_one, mul_comm]
  · simp [g, B_zero]
  · unfold f A
    fun_prop
  · intro x hx
    have h : x ∈ Ico (0 : ℝ) 1 := ⟨hx.1.le, hx.2⟩
    have d := (A_deriv (mul_mem h hv)).comp x (hasDerivAt_mul_const v)
    exact (d.const_mul (log 2)).sub ((A_deriv h).const_mul (A v))
  · intro x hx
    have d := (B_deriv (mul_mem hx hv)).comp x (hasDerivAt_mul_const v)
    have hd := ((d.mul_const v).const_mul (log 2)).sub ((B_deriv hx).const_mul (A v))
    convert! hd using 1
    unfold curvature
    ring

private theorem signed_bound {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    A v * A u ≤ log 2 * A (u * v) := by
  have e := product_bound (u := |u|) (v := |v|) ⟨abs_nonneg _, hu⟩ ⟨abs_nonneg _, hv⟩
  rwa [← abs_mul, A_abs, A_abs, A_abs] at e

private theorem phi_product (m t : ℝ) : phi (m * t) = t * phi m + m * phi t := by
  have e := negMulLog_mul m t
  unfold negMulLog at e
  unfold phi
  linarith only [e]

/-- Express a fair two-point gap in terms of the sum and signed bias. -/
private theorem fair_formula (x y m u : ℝ) (hm : x + y = m) (hd : x - y = m * u) :
    2 * psi x y = m * A u := by
  have ex : x = m * ((1 + u) / 2) := by linarith
  have ey : y = m * (1 - (1 + u) / 2) := by linarith
  rw [psi, hm, ex, ey, show m / 2 = m * 2⁻¹ by ring, phi_product, phi_product, phi_product]
  rw [A, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold phi negMulLog
  rw [log_inv]
  ring

private theorem sym_gap (p x y : ℝ) :
    psiP p x y + psiP p y x =
      2 * psi x y - 2 * psi (p * x + (1 - p) * y) (p * y + (1 - p) * x) := by
  unfold psiP psi
  rw [show p * x + (1 - p) * y + (p * y + (1 - p) * x) = x + y by ring]
  ring

private theorem sym_pos {p x y : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : 0 < x + y) :
    log 2 * ((psiP p x y + psiP p y x) / 2) ≤ binH p * psi x y := by
  let u := (x - y) / (x + y)
  let v := 2 * p - 1
  have hu : |u| ≤ 1 := by
    rw [abs_le]
    exact ⟨(le_div_iff₀ hm).mpr (by linarith), (div_le_iff₀ hm).mpr (by linarith)⟩
  have hv : |v| ≤ 1 := by
    unfold v
    rw [abs_le]
    constructor <;> linarith
  have hd : x - y = (x + y) * u := (mul_div_cancel₀ _ hm.ne').symm
  have e := fair_formula x y (x + y) u rfl hd
  have es := fair_formula (p * x + (1 - p) * y) (p * y + (1 - p) * x) (x + y)
    (u * v) (by ring) (by rw [← mul_assoc, ← hd]; unfold v; ring)
  have ev : A v = log 2 - binH p := by
    rw [A, show (1 + v) / 2 = p by unfold v; ring,
      binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    unfold binH phi negMulLog
    ring
  have bound := signed_bound hu hv
  rw [ev] at bound
  rw [sym_gap, es]
  linarith only [mul_le_mul_of_nonneg_left bound hm.le, congrArg (fun w ↦ log 2 * w) e,
    congrArg (fun w ↦ binH p * w) e]

end TwoPoint

/-- Sharp symmetrized comparison, including zero values of the two inputs. -/
theorem psiP_sym_le {p x y : ℝ} (hp : 0 < p) (hp1 : p < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.log 2 * ((psiP p x y + psiP p y x) / 2) ≤ binH p * psi x y := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · have ex : x = 0 := by linarith
    have ey : y = 0 := by linarith
    simp [ex, ey, psiP, psi, phi]
  · exact TwoPoint.sym_pos hp.le hp1.le hx hy h

end Multislice

end
