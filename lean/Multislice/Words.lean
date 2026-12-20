import Multislice.WordOps

/-! Multinomial counting and uniform refinements by permutations of positions. -/

open Finset
namespace Multislice
noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ}
variable {r : C → ℕ} {p : C → C} {u v w : Fin n → C} {a b c : C} {i j : Fin n}

/- A permutation between two words is uniquely specified by the
bijections of their sets of positions, one for each letter. -/
private def transportEquiv (u v : Fin n → C) :
    {σ : Equiv.Perm (Fin n) // v ∘ σ = u} ≃
        (∀ c : C, {i // u i = c} ≃ {i // v i = c}) where
  toFun σ c := σ.val.subtypeEquiv (fun i => by
    change u i = c ↔ v (σ.val i) = c
    exact iff_of_eq (congrArg (fun x => x = c) (congrFun σ.property i).symm))
  invFun e := ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩
  left_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    rfl
  right_inv e := by
    funext c
    apply Equiv.ext
    rintro ⟨i, hi⟩
    subst c
    rfl

private def indexFiber (r : C → ℕ) (c : C) :
    {z : (Σ a, Fin (r a)) // z.1 = c} ≃ Fin (r c) where
  toFun z := Fin.cast (congrArg r z.property) z.val.2
  invFun i := ⟨⟨c, i⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨a, i⟩, h⟩
    change a = c at h
    subst a
    rfl
  right_inv _ := rfl

theorem words_nonempty (hr : ∑ a, r a = n) : (words n r).Nonempty := by
  let σ : Fin n ≃ (Σ a, Fin (r a)) := Fintype.equivOfCardEq (by simp [hr])
  refine ⟨fun i => (σ i).1, mem_words.mpr fun a => ?_⟩
  let e : {i // (σ i).1 = a} ≃ Fin (r a) :=
    (σ.subtypeEquiv (p := fun i => (σ i).1 = a) (q := fun z => z.1 = a)
      (fun _ => Iff.rfl)).trans (indexFiber r a)
  simpa only [Fintype.card_subtype, Fintype.card_fin, sites] using Fintype.card_congr e

private theorem sites_card_subtype (hw : w ∈ words n r) (a : C) :
    Fintype.card {i // w i = a} = r a :=
  (Fintype.card_subtype _).trans (mem_words.mp hw a)

private def siteEquiv (hu : u ∈ words n r) (hv : v ∈ words n r) (a : C) :
    {i // u i = a} ≃ {i // v i = a} :=
  Fintype.equivOfCardEq ((sites_card_subtype hu a).trans (sites_card_subtype hv a).symm)

private theorem transport_card (hu : u ∈ words n r) (hv : v ∈ words n r) :
    (univ.filter (fun σ : Equiv.Perm (Fin n) => v ∘ σ = u)).card =
      ∏ a, (r a).factorial := by
  calc
    _ = Fintype.card {σ : Equiv.Perm (Fin n) // v ∘ σ = u} :=
      (Fintype.card_subtype _).symm
    _ = Fintype.card (∀ c : C, {i // u i = c} ≃ {i // v i = c}) :=
      Fintype.card_congr (transportEquiv u v)
    _ = _ := by
      rw [Fintype.card_pi]
      refine prod_congr rfl fun a _ => ?_
      rw [Fintype.card_equiv (siteEquiv hu hv a), sites_card_subtype hu a]

/-- Count permutations of a fixed word by grouping them according to the
resulting word. Empty letter classes contribute the factor 0! = 1. -/
theorem words_card_mul (hr : ∑ a, r a = n) :
    (words n r).card * (∏ a, (r a).factorial) = n.factorial := by
  obtain ⟨v, hv⟩ := words_nonempty hr
  have ht : Set.MapsTo (fun σ : Equiv.Perm (Fin n) => v ∘ σ)
      (↑(univ : Finset (Equiv.Perm (Fin n)))) (↑(words n r)) :=
    fun ⦃σ⦄ _ => perm_mem hv σ
  calc
    _ = ∑ u ∈ words n r, (univ.filter (fun σ : Equiv.Perm (Fin n) => v ∘ σ = u)).card :=
      (sum_const_nat fun _ hu => transport_card hu hv).symm
    _ = (univ : Finset (Equiv.Perm (Fin n))).card :=
      (card_eq_sum_card_fiberwise ht).symm
    _ = _ := by rw [card_univ, Fintype.card_perm, Fintype.card_fin]

theorem words_card (hr : ∑ a, r a = n) :
    (words n r).card = Nat.multinomial univ r := by
  rw [← Nat.mul_right_inj (Nat.prod_factorial_pos univ r).ne',
    Nat.multinomial_spec, hr, mul_comm, words_card_mul hr]

theorem logCount_eq (hr : ∑ a, r a = n) :
    logCount n r = Real.log (words n r).card := by
  unfold logCount
  apply congrArg Real.log
  have hp : 0 < ∏ a, ((r a).factorial : ℝ) := by
    exact_mod_cast Nat.prod_factorial_pos univ r
  apply (div_eq_iff hp.ne').mpr
  exact_mod_cast (words_card_mul hr).symm

theorem exists_perm (hu : u ∈ words n r) (hv : v ∈ words n r) :
    ∃ σ : Equiv.Perm (Fin n), v ∘ σ = u :=
  ⟨Equiv.ofFiberEquiv (siteEquiv hu hv), funext (Equiv.ofFiberEquiv_map (siteEquiv hu hv))⟩

private theorem fiber_perm (hw : w ∈ fiber n r p u) (σ : Equiv.Perm (Fin n))
    (h : u ∘ σ = v) : w ∘ σ ∈ fiber n r p v := by
  obtain ⟨hw', rfl⟩ := mem_fiber.mp hw
  exact mem_fiber.mpr ⟨perm_mem hw' σ, h⟩

/-- Transport refinements by the same permutation of sites as the coarse words. -/
theorem fiber_card_eq (p : C → C) (hu : u ∈ words n (push r p))
    (hv : v ∈ words n (push r p)) : (fiber n r p u).card = (fiber n r p v).card := by
  obtain ⟨σ, hσ⟩ := exists_perm hv hu
  have hσ' : v ∘ σ.symm = u := by
    rw [← hσ]
    funext i
    simp
  refine card_nbij' (fun w => w ∘ σ) (fun w => w ∘ σ.symm)
    (fun ⦃_⦄ hw => fiber_perm hw σ hσ) (fun ⦃_⦄ hw => fiber_perm hw σ.symm hσ') ?_ ?_
  · intro w _
    funext i
    simp
  · intro w _
    funext i
    simp

theorem fiber_card_mul (p : C → C) (hu : u ∈ words n (push r p)) :
    (words n (push r p)).card * (fiber n r p u).card = (words n r).card := by
  have ht : Set.MapsTo (fun w : Fin n → C => p ∘ w)
      (↑(words n r)) (↑(words n (push r p))) := fun ⦃_⦄ hw => comp_mem p hw
  calc
    _ = ∑ v ∈ words n (push r p), (fiber n r p v).card :=
      (sum_const_nat fun _ hv => fiber_card_eq p hv hu).symm
    _ = _ := (card_eq_sum_card_fiberwise ht).symm

theorem fiber_nonempty (hr : ∑ a, r a = n) (p : C → C) (hu : u ∈ words n (push r p)) :
    (fiber n r p u).Nonempty := by
  obtain ⟨w, hw⟩ := words_nonempty hr
  obtain ⟨σ, hσ⟩ := exists_perm hu (comp_mem p hw)
  exact ⟨w ∘ σ, mem_fiber.mpr ⟨perm_mem hw σ, hσ⟩⟩

end
end Multislice
