import Multislice.Basic

/-! Joint Jensen for the two-point entropy kernel, including zero values. -/

open Finset
namespace Multislice
noncomputable section

/-- Jensen for the perspective of x log x. The support condition ensures
that we lose no mass at zero denominators. -/
private theorem perspective_sum {ι : Type*} (s : Finset ι) (w a m : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 ≤ a i) (hm : ∀ i ∈ s, 0 ≤ m i)
    (hs : ∀ i ∈ s, m i = 0 → a i = 0) :
    (∑ i ∈ s, w i * m i) * phi ((∑ i ∈ s, w i * a i) / (∑ i ∈ s, w i * m i))
      ≤ ∑ i ∈ s, w i * (m i * phi (a i / m i)) := by
  have hwn : ∀ i ∈ s, 0 ≤ w i * m i :=
    fun i hi => mul_nonneg (hw i hi) (hm i hi)
  rcases (Finset.sum_nonneg hwn).eq_or_lt with hz | hp
  · have h0 := (Finset.sum_eq_zero_iff_of_nonneg hwn).mp hz.symm
    rw [← hz, zero_mul]
    apply Finset.sum_nonneg
    intro i hi
    simp [← mul_assoc, h0 i hi]
  have hnum : (∑ i ∈ s, w i * m i * (a i / m i)) = ∑ i ∈ s, w i * a i := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    by_cases h : m i = 0
    · simp [h, hs i hi h]
    rw [mul_assoc, mul_div_cancel₀ _ h]
  have hconv : ConvexOn ℝ (Set.Ici 0) phi := Real.convexOn_mul_log
  have hj := hconv.map_centerMass_le (p := fun i => a i / m i) hwn hp
    (fun i hi => div_nonneg (ha i hi) (hm i hi))
  simp only [Finset.centerMass, smul_eq_mul, Function.comp_apply, hnum, inv_mul_eq_div] at hj
  rw [le_div_iff₀ hp] at hj
  rw [mul_comm]
  simpa only [mul_assoc] using hj

private theorem persp_phi (a m : ℝ) (h : m ≠ 0) :
    m * phi (a / m) = phi a - a * Real.log m := by
  by_cases hz : a = 0
  · simp [hz, phi]
  unfold phi
  rw [← mul_assoc, mul_div_cancel₀ _ h, Real.log_div hz h, mul_sub]

private theorem mix_zero {p a b : ℝ} (hp : 0 < p) (hq : p < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : p * a + (1-p) * b = 0) : a = 0 ∧ b = 0 := by
  have hq' := sub_pos.mpr hq
  have hpa := mul_nonneg hp.le ha
  have hqb := mul_nonneg hq'.le hb
  exact ⟨(mul_eq_zero.mp (show p * a = 0 by linarith)).resolve_left hp.ne',
    (mul_eq_zero.mp (show (1-p) * b = 0 by linarith)).resolve_left hq'.ne'⟩

private theorem psiP_persp {p a b m : ℝ} (hp : 0 < p) (hq : p < 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : m = p * a + (1-p) * b) :
    psiP p a b = p * (m * phi (a/m)) + (1-p) * (m * phi (b/m)) := by
  by_cases h : m = 0
  · obtain ⟨h₁, h₂⟩ := mix_zero hp hq ha hb (hm.symm.trans h)
    simp [h₁, h₂, h, psiP, phi]
  rw [persp_phi a m h, persp_phi b m h, hm]
  unfold psiP phi
  ring

/-- Joint Jensen for the weighted two-point kernel. No normalization of
the nonnegative weights is needed, by homogeneity. -/
theorem psiP_sum_le {ι : Type*} {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1)
    (s : Finset ι) (w a b : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    psiP p (∑ i ∈ s, w i * a i) (∑ i ∈ s, w i * b i)
      ≤ ∑ i ∈ s, w i * psiP p (a i) (b i) := by
  rcases hp.eq_or_lt with h | hp
  · simp [← h, psiP]
  rcases hq.eq_or_lt with h | hq
  · simp [h, psiP]
  let m (i : ι) := p * a i + (1-p) * b i
  have hm : ∀ i ∈ s, 0 ≤ m i := fun i hi =>
    add_nonneg (mul_nonneg hp.le (ha i hi)) (mul_nonneg (sub_pos.mpr hq).le (hb i hi))
  have hs : ∀ i ∈ s, m i = 0 → a i = 0 ∧ b i = 0 :=
    fun i hi => mix_zero hp hq (ha i hi) (hb i hi)
  have ha' := perspective_sum s w a m hw ha hm (fun i hi h => (hs i hi h).1)
  have hb' := perspective_sum s w b m hw hb hm (fun i hi h => (hs i hi h).2)
  have hm' : ∑ i ∈ s, w i * m i =
      p * (∑ i ∈ s, w i * a i) + (1-p) * (∑ i ∈ s, w i * b i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro i _
    dsimp [m]
    ring
  rw [psiP_persp hp hq (Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (ha i hi)))
    (Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (hb i hi))) hm']
  refine (add_le_add (mul_le_mul_of_nonneg_left ha' hp.le)
    (mul_le_mul_of_nonneg_left hb' (sub_pos.mpr hq).le)).trans ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply le_of_eq
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [psiP_persp hp hq (ha i hi) (hb i hi) (show m i = _ from rfl)]
  ring

theorem psiP_avg_le_avg {α : Type} (s : Finset α) (f g : α → ℝ) {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hf : ∀ x ∈ s, 0 ≤ f x) (hg : ∀ x ∈ s, 0 ≤ g x) :
    psiP p (avg s f) (avg s g) ≤ avg s (fun x => psiP p (f x) (g x)) := by
  have h := psiP_sum_le hp hp1 s (fun _ => (s.card : ℝ)⁻¹) f g
    (fun _ _ => by positivity) hf hg
  simpa only [avg, div_eq_inv_mul, Finset.mul_sum] using h

private theorem psi_as_half (x y : ℝ) : psi x y = psiP (1/2) x y := by
  unfold psi psiP
  rw [show (x + y) / 2 = (1/2) * x + (1 - 1/2) * y by ring]
  ring

theorem psi_avg_le_avg {α : Type} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hg : ∀ x ∈ s, 0 ≤ g x) :
    psi (avg s f) (avg s g) ≤ avg s (fun x => psi (f x) (g x)) := by
  simp only [psi_as_half]
  exact psiP_avg_le_avg s f g (by norm_num) (by norm_num) hf hg

theorem psiP_nonneg {p x y : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ psiP p x y := by
  have hconv : ConvexOn ℝ (Set.Ici 0) phi := Real.convexOn_mul_log
  unfold psiP
  apply sub_nonneg.mpr
  simpa only [smul_eq_mul] using
    hconv.2 (show x ∈ Set.Ici (0 : ℝ) from hx) (show y ∈ Set.Ici (0 : ℝ) from hy)
      hp (sub_nonneg.mpr hp1) (by ring)

theorem psi_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ psi x y := by
  rw [psi_as_half]
  exact psiP_nonneg (by norm_num) (by norm_num) hx hy

theorem psi_self (x : ℝ) : psi x x = 0 := by
  unfold psi
  rw [show (x + x) / 2 = x by ring]
  ring

theorem psi_comm (x y : ℝ) : psi x y = psi y x := by
  unfold psi
  rw [add_comm (phi x) (phi y), add_comm x y]

end
end Multislice
