import Multislice.Average

/-! Sharp upper bounds from point masses on all quotients of the colours. -/

open Finset
namespace Multislice
noncomputable section

variable {C : Type} [DecidableEq C] {n : ℕ}

private def pointMass (a w : Fin n → C) : ℝ := if w = a then 1 else 0

private lemma pointMass_sum {s : Finset (Fin n → C)} {a : Fin n → C} (ha : a ∈ s) :
    ∑ w ∈ s, pointMass a w = 1 :=
  Finset.sum_ite_eq_of_mem' s a (fun _ => (1 : ℝ)) ha

private lemma pointMass_entropy {s : Finset (Fin n → C)} {a : Fin n → C} (ha : a ∈ s) :
    entropy s (pointMass a) = Real.log (s.card : ℝ) / s.card := by
  have z : ∀ w, phi (pointMass a w) = 0 := by
    intro w
    by_cases h : w = a <;> simp [pointMass, h, phi]
  unfold entropy avg
  simp only [z, Finset.sum_const_zero, zero_div, pointMass_sum ha]
  rw [phi, one_div, Real.log_inv]
  ring

private lemma pointMass_swap (a w : Fin n → C) (i j : Fin n) :
    pointMass a (swapW w i j) = pointMass (swapW a i j) w := by
  have e : swapW w i j = a ↔ w = swapW a i j := by
    constructor
    · intro h
      rw [← h, swapW_swapW]
    · intro h
      rw [h, swapW_swapW]
  simp only [pointMass, e]

private lemma pointMass_psi (a w : Fin n → C) (i j : Fin n) :
    psi (pointMass a w) (pointMass a (swapW w i j)) =
      (pointMass a w + pointMass (swapW a i j) w) *
        (if a i = a j then 0 else Real.log 2 / 2) := by
  rw [pointMass_swap]
  by_cases h : a i = a j
  · have e : swapW a i j = a := swapW_eq_self_iff.mpr h
    rw [if_pos h, e, mul_zero]
    unfold psi
    rw [add_self_div_two, add_self_div_two, sub_self]
  · have ne : a ≠ swapW a i j := by
      intro he
      exact h (swapW_eq_self_iff.mp he.symm)
    rw [if_neg h]
    by_cases hw : w = a
    · rw [hw]
      simp only [pointMass, if_neg ne]
      simp [psi, phi, one_div, Real.log_inv]
      ring
    · by_cases hw' : w = swapW a i j
      · simp only [pointMass, if_neg hw, if_pos hw']
        simp [psi, phi, one_div, Real.log_inv]
        ring
      · simp [pointMass, hw, hw', psi, phi]

variable [Fintype C] {r : C → ℕ}

private lemma pointMass_count {a : Fin n → C} (ha : a ∈ words n r) :
    (∑ i : Fin n, ∑ j : Fin n, (1 - (if a j = a i then (1 : ℝ) else 0))) =
      ∑ b, (r b : ℝ) * ((n : ℝ) - r b) := by
  have hc : ∀ b, (sites a b).card = r b :=
    mem_words.mp ha
  have hm (b : C) : (∑ j : Fin n, if a j = b then (1 : ℝ) else 0) = r b := by
    rw [Finset.sum_boole]
    exact congrArg (fun t : ℕ => (t : ℝ)) (hc b)
  have row (i : Fin n) :
      (∑ j : Fin n, (1 - (if a j = a i then (1 : ℝ) else 0))) = (n : ℝ) - r (a i) := by
    rw [Finset.sum_sub_distrib, hm, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_univ, Fintype.card_fin]
  simp_rw [row]
  rw [← Finset.sum_fiberwise' Finset.univ a (fun b => (n : ℝ) - r b)]
  apply Finset.sum_congr rfl
  intro b _
  change (∑ _i ∈ sites a b, ((n : ℝ) - r b)) = _
  rw [Finset.sum_const, hc, nsmul_eq_mul]

private lemma pointMass_energy {a : Fin n → C} (ha : a ∈ words n r) :
    energy n r (pointMass a) = Real.log 2 * degree n r / (words n r).card := by
  have pair (i j : Fin n) :
      (∑ w ∈ words n r, psi (pointMass a w) (pointMass a (swapW w i j))) =
        (1 - (if a j = a i then (1 : ℝ) else 0)) * Real.log 2 := by
    have hb : swapW a i j ∈ words n r := swapW_mem ha i j
    simp only [pointMass_psi]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, pointMass_sum ha, pointMass_sum hb]
    by_cases h : a i = a j
    · rw [if_pos h, if_pos h.symm]
      ring
    · rw [if_neg h, if_neg (Ne.symm h)]
      ring
  unfold energy avg
  rw [← Finset.sum_div, Finset.sum_comm]
  have row (i : Fin n) :
      (∑ w ∈ words n r, ∑ j : Fin n, psi (pointMass a w) (pointMass a (swapW w i j))) =
        (∑ j : Fin n, (1 - (if a j = a i then (1 : ℝ) else 0))) * Real.log 2 := by
    rw [Finset.sum_comm]
    simp_rw [pair]
    rw [← Finset.sum_mul]
  simp_rw [row]
  rw [← Finset.sum_mul, pointMass_count ha, degree]
  ring

/-- Every colour map yields a candidate upper bound. For a quotient
supported on a single word the resulting inequality reads zero ≤ zero. -/
theorem upper_bound {K : ℝ} (hr : ∑ c, r c = n) (hK : feasible n r K) (p : C → C) :
    K * logCount n (push r p) ≤ Real.log 2 * degree n (push r p) := by
  have hp : ∑ c, push r p c = n := (sum_push r p).trans hr
  obtain ⟨a, ha⟩ := words_nonempty hp
  have ent : entropy (words n r) (fun w => pointMass a (p ∘ w)) =
      entropy (words n (push r p)) (pointMass a) := by
    unfold entropy
    rw [avg_lift hr p (fun w => phi (pointMass a w)), avg_lift hr p (pointMass a)]
  have en : energy n r (fun w => pointMass a (p ∘ w)) =
      energy n (push r p) (pointMass a) := by
    exact avg_lift hr p (fun w =>
      (∑ i : Fin n, ∑ j : Fin n, psi (pointMass a w) (pointMass a (swapW w i j))) / 2)
  have nn : ∀ w ∈ words n r, 0 ≤ pointMass a (p ∘ w) := by
    intro w _
    unfold pointMass
    split <;> norm_num
  have h := hK (fun w => pointMass a (p ∘ w)) nn
  have hc : (0 : ℝ) < (words n (push r p)).card := by
    exact_mod_cast Finset.card_pos.mpr (words_nonempty hp)
  rw [ent, en, pointMass_entropy ha, pointMass_energy ha, ← mul_div_assoc,
    div_le_div_iff_of_pos_right hc] at h
  rw [logCount_eq hp]
  exact h

end
end Multislice
