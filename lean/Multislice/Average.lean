import Multislice.Words

/-! Conditioning on any deterministic grouping of the colours. -/

open Finset
namespace Multislice
noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ} {r : C → ℕ}

/-- Each coarse word has an equally large fibre of original words. -/
theorem avg_project (hr : ∑ c, r c = n) (p : C → C) (f : (Fin n → C) → ℝ) :
    avg (words n (push r p)) (project n r p f) = avg (words n r) f := by
  have hm : Set.MapsTo (fun w : Fin n → C => p ∘ w)
      (↑(words n r)) (↑(words n (push r p))) := fun _ hw => comp_mem p hw
  have hsum : (∑ v ∈ words n (push r p), ∑ w ∈ fiber n r p v, f w) =
      ∑ w ∈ words n r, f w := Finset.sum_fiberwise_of_maps_to hm f
  obtain ⟨v, hv⟩ := words_nonempty ((sum_push r p).trans hr)
  have hcard : ((words n (push r p)).card : ℝ) * (fiber n r p v).card =
      (words n r).card := by exact_mod_cast fiber_card_mul p hv
  unfold project avg
  rw [← hsum, ← hcard, mul_comm, ← div_div]
  congr 1
  rw [Finset.sum_div]
  exact sum_congr rfl (fun u hu => by dsimp only; rw [fiber_card_eq p hu hv])

theorem project_nonneg (p : C → C) {f : (Fin n → C) → ℝ}
    (hf : ∀ w ∈ words n r, 0 ≤ f w) (v : Fin n → C) :
    0 ≤ project n r p f v :=
  div_nonneg (sum_nonneg fun w hw => hf w (mem_fiber.mp hw).1) (Nat.cast_nonneg _)

theorem avg_lift (hr : ∑ c, r c = n) (p : C → C) (g : (Fin n → C) → ℝ) :
    avg (words n r) (fun w => g (p ∘ w)) = avg (words n (push r p)) g := by
  rw [← avg_project hr p]
  unfold avg
  congr 1
  refine sum_congr rfl fun v hv => ?_
  have hpos : (0 : ℝ) < (fiber n r p v).card := by
    exact_mod_cast (fiber_nonempty hr p hv).card_pos
  unfold project avg
  have heq : (∑ w ∈ fiber n r p v, g (p ∘ w)) = ∑ _w ∈ fiber n r p v, g v :=
    sum_congr rfl (fun w hw => congrArg g (mem_fiber.mp hw).2)
  rw [heq, sum_const, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hpos.ne'

theorem entropy_sub_project (hr : ∑ c, r c = n) (p : C → C) (f : (Fin n → C) → ℝ) :
    entropy (words n r) f - entropy (words n (push r p)) (project n r p f) =
      avg (words n (push r p)) (fun v => entropy (fiber n r p v) f) := by
  unfold entropy
  rw [avg_project hr p f, ← avg_project hr p (fun w => phi (f w))]
  unfold project avg
  rw [sum_sub_distrib, sub_div]
  ring

end
end Multislice
