import Multislice.Basic

/-! Letter multiplicities under colour maps and permutations of positions. -/

open Finset
namespace Multislice
noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ}
variable {r : C → ℕ} {p : C → C} {u v w : Fin n → C} {a b c : C} {i j : Fin n}

omit [Fintype C] in
@[simp] theorem mem_sites : i ∈ sites w a ↔ w i = a := by
  simp [sites]

theorem mem_words : w ∈ words n r ↔ ∀ x, (sites w x).card = r x := by
  simp only [words, mem_filter, mem_univ, true_and]

theorem mem_fiber : w ∈ fiber n r p v ↔ w ∈ words n r ∧ p ∘ w = v :=
  mem_filter

theorem sum_push (r : C → ℕ) (p : C → C) : ∑ a, push r p a = ∑ a, r a :=
  Finset.sum_fiberwise univ p r

@[simp] theorem push_id (r : C → ℕ) : push r id = r := by
  funext a
  have h : univ.filter (fun x => id x = a) = {a} := by
    ext x
    rw [mem_filter]
    simp
  rw [push, h, sum_singleton]

theorem push_comp (r : C → ℕ) (p q : C → C) :
    push (push r p) q = push r (q ∘ p) := by
  funext a
  unfold push
  rw [Finset.sum_fiberwise_eq_sum_filter]
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply]

theorem push_merge_left (r : C → ℕ) (hab : a ≠ b) :
    push r (merge a b) a = r a + r b := by
  have h : univ.filter (fun x => merge a b x = a) = {a, b} := by
    ext x
    rw [mem_filter]
    by_cases hx : x = b <;> simp [merge, hx]
  rw [push, h, Finset.sum_pair hab]

theorem push_merge_right (r : C → ℕ) (hab : a ≠ b) :
    push r (merge a b) b = 0 := by
  have h : univ.filter (fun x => merge a b x = b) = ∅ := by
    ext x
    rw [mem_filter]
    by_cases hx : x = b <;> simp [merge, hx, hab]
  rw [push, h, sum_empty]

theorem push_merge_other (r : C → ℕ) (hca : c ≠ a) (hcb : c ≠ b) :
    push r (merge a b) c = r c := by
  have h : univ.filter (fun x => merge a b x = c) = {c} := by
    ext x
    rw [mem_filter]
    by_cases hx : x = b <;> simp [merge, hx, hca.symm, hcb.symm]
  rw [push, h, sum_singleton]

theorem comp_mem (p : C → C) (hw : w ∈ words n r) :
    p ∘ w ∈ words n (push r p) := by
  apply mem_words.mpr
  intro a
  unfold push
  simp_rw [← mem_words.mp hw]
  unfold sites
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp only [mem_filter, mem_univ, true_and, Function.comp_apply]

theorem perm_mem (hw : w ∈ words n r) (σ : Equiv.Perm (Fin n)) :
    w ∘ σ ∈ words n r := by
  apply mem_words.mpr
  intro a
  rw [← mem_words.mp hw a]
  exact Finset.card_equiv σ fun i => by simp

theorem swapW_mem (hw : w ∈ words n r) (i j : Fin n) :
    swapW w i j ∈ words n r :=
  perm_mem hw (Equiv.swap i j)

theorem swapW_mem_fiber (hw : w ∈ fiber n r p v) (i j : Fin n) :
    swapW w i j ∈ fiber n r p (swapW v i j) := by
  obtain ⟨hw', rfl⟩ := mem_fiber.mp hw
  exact mem_fiber.mpr ⟨swapW_mem hw' i j, rfl⟩

omit [Fintype C] [DecidableEq C] in
@[simp] theorem swapW_swapW (w : Fin n → C) (i j : Fin n) :
    swapW (swapW w i j) i j = w := by
  funext k
  simp [swapW, Equiv.swap_apply_self]

omit [Fintype C] [DecidableEq C] in
theorem swapW_eq_self_iff : swapW w i j = w ↔ w i = w j := by
  constructor
  · intro h
    simpa [swapW] using congrFun h j
  · intro h
    funext k
    by_cases hi : k = i
    · simp [hi, swapW, h]
    by_cases hj : k = j
    · simp [hj, swapW, h]
    simp [swapW, Equiv.swap_apply_of_ne_of_ne hi hj]

end
end Multislice
