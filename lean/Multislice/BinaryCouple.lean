import Multislice.BinaryBase

/-! Coupling the two conditional slices by a uniformly chosen exchange. -/

open Finset
noncomputable section

namespace Multislice.Binary

variable {n : ℕ} {s : Finset (Fin n)} {k : ℕ}

private lemma add_site (hk : 0 < k) {t : Finset (Fin n)}
    (ht : t ∈ s.powersetCard (k - 1)) {i : Fin n} (hi : i ∈ s \ t) :
    insert i t ∈ s.powersetCard k := by
  obtain ⟨hts, htk⟩ := mem_powersetCard.mp ht
  obtain ⟨his, hit⟩ := mem_sdiff.mp hi
  exact mem_powersetCard.mpr ⟨insert_subset his hts, by
    rw [card_insert_of_notMem hit, htk, Nat.sub_add_cancel hk]⟩

/-- A marked member of a k-set is equivalently a new site for a (k−1)-set. -/
private lemma sum_marked (hk : 0 < k) (F : Finset (Fin n) → Fin n → ℝ) :
    (∑ w ∈ s.powersetCard k, ∑ i ∈ w, F w i) =
      ∑ t ∈ s.powersetCard (k - 1), ∑ i ∈ s \ t, F (insert i t) i := by
  rw [sum_sigma' (σ := fun _ : Finset (Fin n) => Fin n) (s.powersetCard k) (fun w => w) F,
      sum_sigma' (σ := fun _ : Finset (Fin n) => Fin n)
        (s.powersetCard (k - 1)) (fun t => s \ t) (fun t i => F (insert i t) i)]
  refine sum_nbij' (fun a => ⟨a.1.erase a.2, a.2⟩) (fun b => ⟨insert b.2 b.1, b.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨w, i⟩ ha
    simp only [mem_sigma, mem_powersetCard] at ha
    simp only [mem_sigma, mem_powersetCard, mem_sdiff]
    exact ⟨⟨(erase_subset _ _).trans ha.1.1, by rw [card_erase_of_mem ha.2, ha.1.2]⟩,
      ha.1.1 ha.2, notMem_erase _ _⟩
  · rintro ⟨t, i⟩ hb
    simp only [mem_sigma] at hb ⊢
    exact ⟨add_site hk hb.1 hb.2, mem_insert_self _ _⟩
  · rintro ⟨w, i⟩ ha
    simp only [mem_sigma] at ha
    simp only [insert_erase ha.2]
  · rintro ⟨t, i⟩ hb
    simp only [mem_sigma, mem_sdiff] at hb
    simp only [erase_insert hb.2.2]
  · rintro ⟨w, i⟩ ha
    simp only [mem_sigma] at ha
    simp only [insert_erase ha.2]

/-- The two words on an exchange edge share the set t of their other occupied sites. -/
private lemma E_common (hk : 0 < k) (f : Finset (Fin n) → ℝ) (K : ℝ → ℝ → ℝ) :
    E s k f K =
      ∑ t ∈ s.powersetCard (k - 1), ∑ i ∈ s \ t, ∑ j ∈ (s \ t).erase i,
        K (f (insert i t)) (f (insert j t)) := by
  unfold E
  rw [sum_marked (s := s) hk (fun w i => ∑ j ∈ s \ w, K (f w) (f (insert j (w.erase i))))]
  refine sum_congr rfl fun t _ => sum_congr rfl fun i hi => ?_
  rw [sdiff_insert, erase_insert (mem_sdiff.mp hi).2]

private lemma E_reverse (hk : 0 < k) (f : Finset (Fin n) → ℝ) (K : ℝ → ℝ → ℝ) :
    E s k f K = E s k f (fun a b => K b a) := by
  rw [E_common hk, E_common hk]
  refine sum_congr rfl fun t _ => ?_
  refine sum_comm' (s := s \ t) (t := fun i => (s \ t).erase i)
    (t' := s \ t) (s' := fun j => (s \ t).erase j)
    (f := fun i j => K (f (insert i t)) (f (insert j t))) ?_
  intro i j
  simp only [mem_erase]
  exact ⟨fun h => ⟨⟨Ne.symm h.2.1, h.1⟩, h.2.2⟩, fun h => ⟨h.1.2, Ne.symm h.1.1, h.2⟩⟩

/-- In the complement of a fixed site x, choose a (k−1)-set and an unused site. -/
private def extensions (u : Finset (Fin n)) (k : ℕ) : Finset (Σ _ : Finset (Fin n), Fin n) :=
  (u.powersetCard (k - 1)).sigma (fun t => u \ t)

private lemma E_extensions (hk : 0 < k) (f : Finset (Fin n) → ℝ) (K : ℝ → ℝ → ℝ) :
    E s k f K =
      ∑ x ∈ s, ∑ z ∈ extensions (s.erase x) k,
        K (f (insert x z.1)) (f (insert z.2 z.1)) := by
  rw [E_common hk]
  simp only [extensions, sum_sigma, erase_sdiff_comm]
  refine sum_comm' (s := s.powersetCard (k - 1)) (t := fun t => s \ t)
    (t' := s) (s' := fun i => (s.erase i).powersetCard (k - 1))
    (f := fun t i => ∑ j ∈ (s \ t).erase i, K (f (insert i t)) (f (insert j t))) ?_
  intro t i
  simp only [mem_powersetCard, mem_sdiff, subset_erase]
  tauto

private lemma left_sum (hk : 0 < k) {x : Fin n} (hx : x ∈ s) (g : Finset (Fin n) → ℝ) :
    (∑ z ∈ extensions (s.erase x) k, g z.1) =
      ↑(s.card - k) * ∑ t ∈ (s.erase x).powersetCard (k - 1), g t := by
  rw [extensions, sum_sigma, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨hts, htk⟩ := mem_powersetCard.mp ht
  have h : (s.erase x \ t).card = s.card - k := by
    rw [card_sdiff_of_subset hts, card_erase_of_mem hx, htk]
    omega
  change (∑ _i ∈ s.erase x \ t, g t) = ↑(s.card - k) * g t
  rw [sum_const, nsmul_eq_mul, h]

private lemma right_sum (hk : 0 < k) (u : Finset (Fin n)) (g : Finset (Fin n) → ℝ) :
    (∑ z ∈ extensions u k, g (insert z.2 z.1)) = (k : ℝ) * ∑ w ∈ u.powersetCard k, g w := by
  rw [extensions, sum_sigma, ← sum_marked (s := u) hk (fun w _ => g w), mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp hw).2]

private lemma left_card (hk : 0 < k) {x : Fin n} (hx : x ∈ s) :
    ((extensions (s.erase x) k).card : ℝ) =
      ↑(s.card - k) * ((s.erase x).powersetCard (k - 1)).card := by
  simpa only [sum_const, nsmul_eq_mul, mul_one] using left_sum hk hx (fun _ => 1)

private lemma right_card (hk : 0 < k) (u : Finset (Fin n)) :
    ((extensions u k).card : ℝ) = (k : ℝ) * (u.powersetCard k).card := by
  simpa only [sum_const, nsmul_eq_mul, mul_one] using right_sum hk u (fun _ => 1)

private lemma local_bound (hk : 0 < k) (hlt : k < s.card) (f : Finset (Fin n) → ℝ)
    (hf : ∀ w ∈ s.powersetCard k, 0 ≤ f w) {p : ℝ}
    (hJ : ∀ {α : Type} (t : Finset α) (a b : α → ℝ),
      (∀ z ∈ t, 0 ≤ a z) → (∀ z ∈ t, 0 ≤ b z) →
      psiP p (avg t a) (avg t b) ≤ avg t (fun z => psiP p (a z) (b z)))
    {x : Fin n} (hx : x ∈ s) :
    (s.card.choose k : ℝ) * k * ↑(s.card - k) * psiP p (M1 s k f x) (M0 s k f x) ≤
      (s.card : ℝ) * ∑ z ∈ extensions (s.erase x) k,
        psiP p (f (insert x z.1)) (f (insert z.2 z.1)) := by
  have hd : 0 < (↑(s.card - k) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hpos : 0 < ((extensions (s.erase x) k).card : ℝ) := by
    rw [right_card hk]
    apply mul_pos hk'
    have hpw : ((s.erase x).powersetCard k).Nonempty :=
      powersetCard_nonempty.mpr (by rw [card_erase_of_mem hx]; omega)
    exact_mod_cast card_pos.mpr hpw
  have hcnt : (s.card : ℝ) * (extensions (s.erase x) k).card =
      (s.card.choose k : ℝ) * k * ↑(s.card - k) := by
    rw [left_card hk hx, card_powersetCard, card_erase_of_mem hx, ← choose_one hk hlt]
    ring
  have h₁ : avg (extensions (s.erase x) k) (fun z => f (insert x z.1)) = M1 s k f x := by
    unfold M1 avg
    rw [left_sum hk hx (fun t => f (insert x t)), left_card hk hx, mul_div_mul_left _ _ hd.ne']
  have h₀ : avg (extensions (s.erase x) k) (fun z => f (insert z.2 z.1)) = M0 s k f x := by
    unfold M0 avg
    rw [right_sum hk (s.erase x) f, right_card hk, mul_div_mul_left _ _ hk'.ne']
  have hL : ∀ z ∈ extensions (s.erase x) k, 0 ≤ f (insert x z.1) := by
    intro z hz
    have ht := (mem_sigma.mp hz).1
    have hxt := (subset_erase.mp (mem_powersetCard.mp ht).1).2
    exact hf _ (add_site hk (powersetCard_mono (erase_subset x s) ht) (mem_sdiff.mpr ⟨hx, hxt⟩))
  have hR : ∀ z ∈ extensions (s.erase x) k, 0 ≤ f (insert z.2 z.1) := by
    intro z hz
    obtain ⟨ht, hj⟩ := mem_sigma.mp hz
    exact hf _ (powersetCard_mono (erase_subset x s) (add_site hk ht hj))
  have h := hJ (extensions (s.erase x) k) (fun z => f (insert x z.1))
    (fun z => f (insert z.2 z.1)) hL hR
  rw [h₁, h₀, avg, le_div_iff₀ hpos, mul_comm] at h
  rw [← hcnt, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

private lemma symmetric_bound (hk : 0 < k) (f : Finset (Fin n) → ℝ)
    (hf : ∀ w ∈ s.powersetCard k, 0 ≤ f w) {p : ℝ}
    (hS : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      Real.log 2 * ((psiP p a b + psiP p b a) / 2) ≤ binH p * psi a b) :
    Real.log 2 * E s k f (psiP p) ≤ binH p * E s k f psi := by
  calc
    _ = Real.log 2 * ((E s k f (psiP p) + E s k f (fun a b => psiP p b a)) / 2) := by
      rw [← E_reverse hk f (psiP p), add_self_div_two]
    _ ≤ _ := by
      simp only [E_common hk, ← sum_add_distrib, Finset.sum_div, mul_sum]
      refine sum_le_sum fun t ht => sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
      exact hS (hf _ (add_site hk ht hi)) (hf _ (add_site hk ht (mem_erase.mp hj).2))

/-- Coupling estimate for the entropy of conditional means. The analytic inputs
are joint Jensen and the symmetrized two-point inequality at the given p. -/
theorem couple (hk : 0 < k) (hlt : k < s.card) (f : Finset (Fin n) → ℝ)
    (hf : ∀ w ∈ s.powersetCard k, 0 ≤ f w) {p : ℝ}
    (hJ : ∀ {α : Type} (t : Finset α) (a b : α → ℝ),
      (∀ z ∈ t, 0 ≤ a z) → (∀ z ∈ t, 0 ≤ b z) →
      psiP p (avg t a) (avg t b) ≤ avg t (fun z => psiP p (a z) (b z)))
    (hS : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      Real.log 2 * ((psiP p a b + psiP p b a) / 2) ≤ binH p * psi a b) :
    (s.card.choose k : ℝ) * k * ↑(s.card - k) * Real.log 2 *
      (∑ x ∈ s, psiP p (M1 s k f x) (M0 s k f x)) ≤
      (s.card : ℝ) * binH p * E s k f psi := by
  have h : (s.card.choose k : ℝ) * k * ↑(s.card - k) *
      (∑ x ∈ s, psiP p (M1 s k f x) (M0 s k f x)) ≤ (s.card : ℝ) * E s k f (psiP p) := by
    rw [E_extensions hk, mul_sum, mul_sum]
    exact sum_le_sum fun _ hx => local_bound hk hlt f hf hJ hx
  calc
    _ = Real.log 2 * ((s.card.choose k : ℝ) * k * ↑(s.card - k) *
          (∑ x ∈ s, psiP p (M1 s k f x) (M0 s k f x))) := by ring
    _ ≤ Real.log 2 * ((s.card : ℝ) * E s k f (psiP p)) :=
      mul_le_mul_of_nonneg_left h (Real.log_nonneg (by norm_num))
    _ = (s.card : ℝ) * (Real.log 2 * E s k f (psiP p)) := by ring
    _ ≤ (s.card : ℝ) * (binH p * E s k f psi) :=
      mul_le_mul_of_nonneg_left (symmetric_bound hk f hf hS) (Nat.cast_nonneg _)
    _ = _ := by ring

end Multislice.Binary
