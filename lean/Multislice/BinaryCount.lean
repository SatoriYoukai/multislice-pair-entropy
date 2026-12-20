import Multislice.BinaryBase

/-! Conditioning on a fixed bit, then summing over all choices of that bit. -/

open Finset
noncomputable section
namespace Multislice.Binary

variable {n : ℕ} {s : Finset (Fin n)} {k : ℕ}

theorem sum_one_filter (hk : 0 < k) (f : Finset (Fin n) → ℝ) {x : Fin n} (hx : x ∈ s) :
    (∑ t ∈ (s.erase x).powersetCard (k - 1), f (insert x t)) =
      ∑ w ∈ s.powersetCard k with x ∈ w, f w := by
  refine Finset.sum_bij' (fun t _ => insert x t) (fun w _ => w.erase x) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp ht
    obtain ⟨hts, hxt⟩ := subset_erase.mp hsub
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hx hts, ?_⟩, mem_insert_self _ _⟩
    rw [card_insert_of_notMem hxt, hcard, Nat.sub_add_cancel hk]
  · intro w hw
    obtain ⟨hwk, hxw⟩ := mem_filter.mp hw
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hwk
    refine mem_powersetCard.mpr ⟨erase_subset_erase x hsub, ?_⟩
    rw [card_erase_of_mem hxw, hcard]
  · intro t ht
    exact erase_insert (subset_erase.mp (mem_powersetCard.mp ht).1).2
  · intro w hw
    exact insert_erase (mem_filter.mp hw).2
  · intro t _
    rfl

theorem sum_zero_filter (f : Finset (Fin n) → ℝ) (x : Fin n) :
    (∑ t ∈ (s.erase x).powersetCard k, f t) =
      ∑ w ∈ s.powersetCard k with x ∉ w, f w := by
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext w
  simp only [mem_filter, mem_powersetCard, subset_erase, and_assoc, and_comm]

theorem sum_split (hk : 0 < k) (_hlt : k < s.card) (f : Finset (Fin n) → ℝ)
    {x : Fin n} (hx : x ∈ s) :
    (∑ w ∈ s.powersetCard k, f w) =
      (∑ t ∈ (s.erase x).powersetCard (k - 1), f (insert x t)) +
        ∑ t ∈ (s.erase x).powersetCard k, f t := by
  rw [sum_one_filter hk f hx, sum_zero_filter f x]
  exact (Finset.sum_filter_add_sum_filter_not (s.powersetCard k) (fun w => x ∈ w) f).symm

theorem sum_one_reindex (hk : 0 < k) (G : Fin n → Finset (Fin n) → ℝ) :
    (∑ x ∈ s, ∑ t ∈ (s.erase x).powersetCard (k - 1), G x (insert x t)) =
      ∑ w ∈ s.powersetCard k, ∑ x ∈ w, G x w := by
  calc
    _ = ∑ x ∈ s, ∑ w ∈ s.powersetCard k with x ∈ w, G x w :=
      Finset.sum_congr rfl (fun x hx => sum_one_filter hk (G x) hx)
    _ = _ := by
      apply Finset.sum_comm'
      intro x w
      simp only [mem_filter, mem_powersetCard]
      exact ⟨fun ⟨_, hw, hx⟩ => ⟨hx, hw⟩, fun ⟨hx, hw⟩ => ⟨hw.1 hx, hw, hx⟩⟩

theorem sum_zero_reindex (G : Fin n → Finset (Fin n) → ℝ) :
    (∑ x ∈ s, ∑ w ∈ (s.erase x).powersetCard k, G x w) =
      ∑ w ∈ s.powersetCard k, ∑ x ∈ s \ w, G x w := by
  apply Finset.sum_comm'
  intro x w
  simp only [mem_powersetCard, subset_erase, mem_sdiff, and_assoc, and_left_comm, and_comm]

/-- Each endpoint is retained in exactly all but one of the deletions. -/
private theorem sum_over_deletions (u : Finset (Fin n)) (F : Fin n → ℝ) :
    (∑ x ∈ u, ∑ i ∈ u.erase x, F i) = ↑(u.card - 1) * ∑ i ∈ u, F i := by
  calc
    _ = ∑ i ∈ u, ∑ _x ∈ u.erase i, F i := by
      apply Finset.sum_comm'
      intro x i
      simp only [mem_erase, ne_comm, and_assoc, and_left_comm]
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [sum_const, nsmul_eq_mul, card_erase_of_mem hi]

theorem sum_E_one (hk : 0 < k) (_hlt : k < s.card) (f : Finset (Fin n) → ℝ)
    (K : ℝ → ℝ → ℝ) :
    (∑ x ∈ s, E (s.erase x) (k - 1) (fun t => f (insert x t)) K) =
      ↑(k - 1) * E s k f K := by
  let G (x : Fin n) (w : Finset (Fin n)) :=
    ∑ i ∈ w.erase x, ∑ j ∈ s \ w, K (f w) (f (insert j (w.erase i)))
  calc
    _ = ∑ x ∈ s, ∑ t ∈ (s.erase x).powersetCard (k - 1), G x (insert x t) := by
      unfold E G
      refine Finset.sum_congr rfl ?_
      intro x _
      refine Finset.sum_congr rfl ?_
      intro t ht
      have hxt := (subset_erase.mp (mem_powersetCard.mp ht).1).2
      rw [erase_insert hxt, sdiff_insert, erase_sdiff_comm]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hxi : x ≠ i := fun he => hxt (he.symm ▸ hi)
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [erase_insert_of_ne hxi, Finset.insert_comm j x]
    _ = ∑ w ∈ s.powersetCard k, ∑ x ∈ w, G x w := sum_one_reindex hk G
    _ = _ := by
      unfold E G
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro w hw
      rw [sum_over_deletions, (mem_powersetCard.mp hw).2]

theorem sum_E_zero (_hk : 0 < k) (_hlt : k < s.card) (f : Finset (Fin n) → ℝ)
    (K : ℝ → ℝ → ℝ) :
    (∑ x ∈ s, E (s.erase x) k f K) = ↑(s.card - k - 1) * E s k f K := by
  let G (x : Fin n) (w : Finset (Fin n)) :=
    ∑ i ∈ w, ∑ j ∈ (s.erase x) \ w, K (f w) (f (insert j (w.erase i)))
  calc
    _ = ∑ w ∈ s.powersetCard k, ∑ x ∈ s \ w, G x w :=
      sum_zero_reindex (s := s) (k := k) G
    _ = _ := by
      unfold E G
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro w hw
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hw
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      simp_rw [erase_sdiff_comm]
      rw [sum_over_deletions, card_sdiff_of_subset hsub, hcard]

end Multislice.Binary
