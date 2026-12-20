import Multislice.Average

/-!
A coarse word is refined by choosing the sites of its first colour in
the merged block. This parametrization intertwines a Johnson-graph move
with the original transposition and preserves the uniform means.
-/
open Finset
namespace Multislice
noncomputable section

variable {C : Type} [DecidableEq C] {n : ℕ}

namespace Split

private def paint (v : Fin n → C) (a b : C) (t : Finset (Fin n)) : Fin n → C :=
  fun i => if v i = a then if i ∈ t then a else b else v i

variable {a b : C} {v : Fin n → C} {t : Finset (Fin n)}

private lemma sites_left (hab : a ≠ b) (ht : t ⊆ sites v a) :
    sites (paint v a b t) a = t := by
  ext i
  rw [mem_sites]
  by_cases hi : i ∈ t
  · simp [paint, hi, mem_sites.mp (ht hi)]
  · by_cases hv : v i = a <;> simp [paint, hi, hv, hab.symm]

private lemma sites_right (hab : a ≠ b) (hv : ∀ i, v i ≠ b) :
    sites (paint v a b t) b = sites v a \ t := by
  ext i
  rw [mem_sites, mem_sdiff, mem_sites]
  by_cases hi : i ∈ t <;> by_cases ha : v i = a <;>
    simp [paint, hi, ha, hab, hv i]

private lemma sites_other {c : C} (hca : c ≠ a) (hcb : c ≠ b) :
    sites (paint v a b t) c = sites v c := by
  ext i
  rw [mem_sites, mem_sites]
  by_cases hi : i ∈ t <;> by_cases ha : v i = a <;>
    simp [paint, hi, ha, hca.symm, hcb.symm]

private lemma paint_swap {i j : Fin n} (ht : t ⊆ sites v a)
    (hi : i ∈ t) (hj : j ∈ sites v a \ t) :
    paint v a b (insert j (t.erase i)) = swapW (paint v a b t) i j := by
  obtain ⟨hjv, hjt⟩ := mem_sdiff.mp hj
  have hi' := mem_sites.mp (ht hi)
  have hj' := mem_sites.mp hjv
  have hij : i ≠ j := ne_of_mem_of_not_mem hi hjt
  funext k
  by_cases hki : k = i
  · subst k
    simp [swapW, paint, hi', hj', hij, hjt]
  by_cases hkj : k = j
  · subst k
    simp [swapW, paint, hi', hj', hi]
  simp [swapW, paint, Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]

variable [Fintype C] {r : C → ℕ}

private lemma block_size (hab : a ≠ b) (hv : v ∈ words n (push r (merge a b))) :
    (sites v a).card = r a + r b :=
  (mem_words.mp hv a).trans (push_merge_left r hab)

private lemma omit_b (hab : a ≠ b) (hv : v ∈ words n (push r (merge a b))) :
    ∀ i, v i ≠ b := by
  have hzero := (mem_words.mp hv b).trans (push_merge_right r hab)
  intro i hi
  have hm : i ∈ sites v b := mem_sites.mpr hi
  rw [card_eq_zero.mp hzero] at hm
  exact notMem_empty _ hm

private lemma paint_mem (hab : a ≠ b) (hv : v ∈ words n (push r (merge a b)))
    (ht : t ∈ (sites v a).powersetCard (r a)) :
    paint v a b t ∈ fiber n r (merge a b) v := by
  obtain ⟨hts, htc⟩ := mem_powersetCard.mp ht
  refine mem_fiber.mpr ⟨mem_words.mpr ?_, ?_⟩
  · intro c
    by_cases hca : c = a
    · subst c
      rw [sites_left hab hts, htc]
    by_cases hcb : c = b
    · subst c
      rw [sites_right hab (omit_b hab hv), card_sdiff_of_subset hts,
        block_size hab hv, htc, Nat.add_sub_cancel_left]
    rw [sites_other hca hcb, mem_words.mp hv c, push_merge_other r hca hcb]
  · funext i
    by_cases ha : v i = a
    · by_cases hi : i ∈ t <;> simp [merge, paint, ha, hi, hab]
    · simp [paint, merge, ha, omit_b hab hv i]

private lemma index_mem {w : Fin n → C} (hw : w ∈ fiber n r (merge a b) v) :
    sites w a ∈ (sites v a).powersetCard (r a) := by
  obtain ⟨hw', he⟩ := mem_fiber.mp hw
  refine mem_powersetCard.mpr ⟨?_, mem_words.mp hw' a⟩
  intro i hi
  rw [mem_sites, ← he, Function.comp_apply, mem_sites.mp hi]
  simp [merge]

private lemma paint_index (hab : a ≠ b) {w : Fin n → C} (hw : w ∈ fiber n r (merge a b) v) :
    paint v a b (sites w a) = w := by
  rw [← (mem_fiber.mp hw).2]
  funext i
  by_cases hi : w i = a
  · simp [paint, mem_sites, hi, merge, hab]
  · by_cases hj : w i = b <;> simp [paint, mem_sites, hi, merge, hj, hab.symm]

private lemma paint_avg (hab : a ≠ b) (hv : v ∈ words n (push r (merge a b)))
    (g : (Fin n → C) → ℝ) :
    avg ((sites v a).powersetCard (r a)) (fun t => g (paint v a b t)) =
      avg (fiber n r (merge a b) v) g := by
  unfold avg
  congr 1
  · exact sum_bij' (fun t _ => paint v a b t) (fun w _ => sites w a)
      (fun _ ht => paint_mem hab hv ht) (fun _ hw => index_mem hw)
      (fun _ ht => sites_left hab (mem_powersetCard.mp ht).1)
      (fun _ hw => paint_index hab hw) (fun _ _ => rfl)
  · exact congrArg (Nat.cast : ℕ → ℝ) (card_bij'
      (fun t _ => paint v a b t) (fun w _ => sites w a)
      (fun _ ht => paint_mem hab hv ht) (fun _ hw => index_mem hw)
      (fun _ ht => sites_left hab (mem_powersetCard.mp ht).1)
      (fun _ hw => paint_index hab hw))

private def weight (f : (Fin n → C) → ℝ) (a b : C) (w : Fin n → C) : ℝ :=
  ∑ i ∈ sites w a, ∑ j ∈ sites w b, psi (f w) (f (swapW w i j))

private lemma paint_energy (hab : a ≠ b) (hv : v ∈ words n (push r (merge a b)))
    (f : (Fin n → C) → ℝ) :
    binQ (sites v a) (r a) (fun t => f (paint v a b t)) =
      avg (fiber n r (merge a b) v) (weight f a b) := by
  rw [← paint_avg hab hv]
  unfold binQ avg
  congr 1
  refine sum_congr rfl ?_
  intro t ht
  have ht' := (mem_powersetCard.mp ht).1
  simp only [weight, sites_left hab ht', sites_right hab (omit_b hab hv)]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  simp only [paint_swap (b := b) ht' hi hj]

private lemma fiber_split (hbin : BinaryBound) {f : (Fin n → C) → ℝ}
    (hf : ∀ w ∈ words n r, 0 ≤ f w) (hab : a ≠ b) (ha : 0 < r a) (hb : 0 < r b)
    (hv : v ∈ words n (push r (merge a b))) :
    (r a : ℝ) * r b * Real.log 2 * entropy (fiber n r (merge a b) v) f ≤
      Real.log ((r a + r b).choose (r a)) * avg (fiber n r (merge a b) v) (weight f a b) := by
  have hlt : r a < (sites v a).card := by
    rw [block_size hab hv]
    exact Nat.lt_add_of_pos_right hb
  have h := hbin (sites v a) (r a) ha hlt (fun t => f (paint v a b t))
    (fun _ ht => hf _ (mem_fiber.mp (paint_mem hab hv ht)).1)
  have hent : entropy ((sites v a).powersetCard (r a)) (fun t => f (paint v a b t)) =
      entropy (fiber n r (merge a b) v) f := by
    unfold entropy
    rw [paint_avg hab hv (fun w => phi (f w)), paint_avg hab hv f]
  rw [hent, paint_energy hab hv, block_size hab hv, Nat.add_sub_cancel_left] at h
  exact h

private lemma avg_bound {α : Type} (s : Finset α) (x y : ℝ) (u v : α → ℝ)
    (h : ∀ i ∈ s, x * u i ≤ y * v i) : x * avg s u ≤ y * avg s v := by
  unfold avg
  rw [← mul_div_assoc, ← mul_div_assoc, mul_sum, mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

end Split

variable [Fintype C]

open Split in
/-- The entropy lost in one merger is controlled by the edge of the two merged labels. -/
theorem split_bound (hbin : BinaryBound) {n : ℕ} {r : C → ℕ} {f : (Fin n → C) → ℝ}
    (hr : ∑ c, r c = n) (hf : ∀ w ∈ words n r, 0 ≤ f w)
    {a b : C} (hab : a ≠ b) (ha : 0 < r a) (hb : 0 < r b) :
    (r a : ℝ) * r b * Real.log 2 *
      (entropy (words n r) f -
        entropy (words n (push r (merge a b))) (project n r (merge a b) f)) ≤
      Real.log ((r a + r b).choose (r a)) * edge n r f a b := by
  rw [entropy_sub_project hr]
  change _ ≤ _ * avg (words n r) (weight f a b)
  rw [← avg_project hr (merge a b) (weight f a b)]
  exact avg_bound _ _ _ _ _ fun _ hv => fiber_split hbin hf hab ha hb hv

end
end Multislice
