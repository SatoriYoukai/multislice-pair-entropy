import Multislice.Profile
import Multislice.Words

/-! An attained, strictly positive minimum over the nonterminal colourings. -/

open Finset
namespace Multislice
noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ} {r : C → ℕ}

/-- The unordered number of pairs of unlike colours times log two,
divided by the logarithm of the multinomial coefficient. -/
def ratio (n : ℕ) (r : C → ℕ) : ℝ :=
  Real.log 2 * degree n r / logCount n r

/-- Nonempty fibres of the map p are the parts. Labels outside its
image contribute 0! = 1 and degree zero. -/
def candidates (n : ℕ) (r : C → ℕ) : Set ℝ :=
  {D | ∃ p : C → C, 2 ≤ (active (push r p)).card ∧ D = ratio n (push r p)}

omit [DecidableEq C] in
theorem degree_nonneg (hr : ∑ a, r a = n) : 0 ≤ degree n r := by
  unfold degree
  refine div_nonneg (sum_nonneg fun i _ => ?_) (by norm_num)
  have hi : r i ≤ n := by
    rw [← hr]
    exact single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (by exact_mod_cast hi))

theorem degree_pos (hr : ∑ a, r a = n) (h : 2 ≤ (active r).card) :
    0 < degree n r := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h
  have ha' : (0 : ℝ) < r a := by exact_mod_cast (show 0 < r a from (mem_filter.mp ha).2)
  have hb' : (0 : ℝ) < r b := by exact_mod_cast (show 0 < r b from (mem_filter.mp hb).2)
  rw [degree_merge n r hab]
  exact add_pos_of_nonneg_of_pos (degree_nonneg ((sum_push _ _).trans hr)) (mul_pos ha' hb')

theorem logCount_pos (hr : ∑ a, r a = n) (h : 2 ≤ (active r).card) :
    0 < logCount n r := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h
  obtain ⟨w, hw⟩ := words_nonempty hr
  have hsites (c : C) (hc : c ∈ active r) : (sites w c).Nonempty :=
    card_pos.mp ((mem_words.mp hw c).symm ▸ (show 0 < r c from (mem_filter.mp hc).2))
  obtain ⟨i, hi⟩ := hsites a ha
  obtain ⟨j, hj⟩ := hsites b hb
  have hne : swapW w i j ≠ w := fun he =>
    hab ((mem_sites.mp hi).symm.trans ((swapW_eq_self_iff.mp he).trans (mem_sites.mp hj)))
  rw [logCount_eq hr]
  apply Real.log_pos
  exact_mod_cast (show 1 < (words n r).card from
    one_lt_card.mpr ⟨_, swapW_mem hw i j, w, hw, hne⟩)

theorem ratio_pos (hr : ∑ a, r a = n) (h : 2 ≤ (active r).card) :
    0 < ratio n r :=
  div_pos (mul_pos (Real.log_pos (by norm_num)) (degree_pos hr h)) (logCount_pos hr h)

theorem exists_min_ratio (n : ℕ) (r : C → ℕ) (h : 2 ≤ (active r).card) :
    ∃ k, IsLeast (candidates n r) k := by
  let choices := univ.filter fun p : C → C => 2 ≤ (active (push r p)).card
  have hId : id ∈ choices := mem_filter.mpr ⟨mem_univ _, by rw [push_id]; exact h⟩
  obtain ⟨p, hp, hmin⟩ := exists_min_image choices (fun p => ratio n (push r p)) ⟨_, hId⟩
  refine ⟨_, ⟨p, (mem_filter.mp hp).2, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact hmin q (mem_filter.mpr ⟨mem_univ _, hq⟩)

theorem min_ratio_pos (hr : ∑ a, r a = n) {k : ℝ} (hk : IsLeast (candidates n r) k) :
    0 < k := by
  obtain ⟨p, hp, rfl⟩ := hk.1
  exact ratio_pos ((sum_push _ _).trans hr) hp

theorem min_ratio_spec (hr : ∑ a, r a = n) {k : ℝ}
    (hk : IsLeast (candidates n r) k) (p : C → C) :
    logCount n (push r p) ≤ Real.log 2 / k * degree n (push r p) := by
  have hr' := (sum_push r p).trans hr
  by_cases h : 2 ≤ (active (push r p)).card
  · have hmin : k ≤ ratio n (push r p) := hk.2 ⟨p, h, rfl⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ (min_ratio_pos hr hk), mul_comm _ k]
    exact (le_div_iff₀ (logCount_pos hr' h)).mp hmin
  · have ht : (active (push r p)).card ≤ 1 := by omega
    rw [logCount_terminal hr' ht, degree_terminal hr' ht, mul_zero]

end
end Multislice
