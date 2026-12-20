import Multislice.Average
import Multislice.Jensen

/-! Directed colour energies and their contraction under a colour map. -/

open Finset
namespace Multislice
noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ}
variable {r : C → ℕ} {f : (Fin n → C) → ℝ}

theorem edge_nonneg (hf : ∀ w ∈ words n r, 0 ≤ f w) (a b : C) :
    0 ≤ edge n r f a b := by
  unfold edge avg
  refine div_nonneg (sum_nonneg fun w hw => ?_) (Nat.cast_nonneg _)
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  exact psi_nonneg (hf w hw) (hf _ (swapW_mem hw i j))

theorem edge_comm (n : ℕ) (r : C → ℕ) (f : (Fin n → C) → ℝ) (a b : C) :
    edge n r f a b = edge n r f b a := by
  unfold edge
  apply congrArg (avg (words n r))
  funext w
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  simp only [swapW, Equiv.swap_comm i j]

theorem edge_self (n : ℕ) (r : C → ℕ) (f : (Fin n → C) → ℝ) (a : C) :
    edge n r f a a = 0 := by
  unfold edge avg
  apply div_eq_zero_iff.mpr
  left
  refine sum_eq_zero fun w _ => sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
  have h : w i = w j := (mem_sites.mp hi).trans (mem_sites.mp hj).symm
  rw [swapW_eq_self_iff.mpr h, psi_self]

theorem edge_zero_left (n : ℕ) (r : C → ℕ) (f : (Fin n → C) → ℝ) (a b : C)
    (ha : r a = 0) : edge n r f a b = 0 := by
  unfold edge avg
  apply div_eq_zero_iff.mpr
  left
  refine sum_eq_zero fun w hw => ?_
  have he : sites w a = ∅ := card_eq_zero.mp ((mem_words.mp hw a).trans ha)
  rw [he, sum_empty]

omit [Fintype C] in
/-- Group a pair of site sums according to the labels at its two positions. -/
private theorem group_sites (w : Fin n → C) (s t : Finset C) (K : Fin n → Fin n → ℝ) :
    (∑ a ∈ s, ∑ b ∈ t, ∑ i ∈ sites w a, ∑ j ∈ sites w b, K i j) =
      ∑ i ∈ univ.filter (fun i => w i ∈ s), ∑ j ∈ univ.filter (fun j => w j ∈ t), K i j := by
  calc
    _ = ∑ a ∈ s, ∑ i ∈ sites w a, ∑ j ∈ univ.filter (fun j => w j ∈ t), K i j := by
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_fiberwise_eq_sum_filter univ t w (K i)
    _ = _ := sum_fiberwise_eq_sum_filter univ s w
      (fun i => ∑ j ∈ univ.filter (fun j => w j ∈ t), K i j)

theorem sum_edges (n : ℕ) (r : C → ℕ) (f : (Fin n → C) → ℝ) (s t : Finset C) :
    (∑ a ∈ s, ∑ b ∈ t, edge n r f a b) = avg (words n r) (fun w =>
      ∑ i ∈ univ.filter (fun i => w i ∈ s), ∑ j ∈ univ.filter (fun j => w j ∈ t),
        psi (f w) (f (swapW w i j))) := by
  unfold edge avg
  simp only [← Finset.sum_div]
  rw [sum_comm_cycle]
  exact congrArg (fun z : ℝ => z / (words n r).card)
    (sum_congr rfl fun w _ => group_sites w s t (fun i j => psi (f w) (f (swapW w i j))))

theorem total_edge (n : ℕ) (r : C → ℕ) (f : (Fin n → C) → ℝ) :
    total (edge n r f) = energy n r f := by
  unfold total
  rw [sum_edges]
  simp only [mem_univ, filter_true, energy, avg, ← Finset.sum_div]
  rw [div_right_comm]

/-- Swapping the same sites in every refinement transports the uniform average. -/
theorem project_swap (p : C → C) (f : (Fin n → C) → ℝ) {v : Fin n → C}
    (hv : v ∈ words n (push r p)) (i j : Fin n) :
    project n r p f (swapW v i j) = avg (fiber n r p v) (fun w => f (swapW w i j)) := by
  unfold project avg
  rw [fiber_card_eq p (swapW_mem hv i j) hv]
  apply congrArg (fun z : ℝ => z / (fiber n r p v).card)
  refine sum_bij' (fun w _ => swapW w i j) (fun w _ => swapW w i j) ?_
    (fun w hw => swapW_mem_fiber hw i j) (fun w _ => swapW_swapW w i j)
    (fun w _ => swapW_swapW w i j) (fun w _ => ?_)
  · intro w hw
    simpa only [swapW_swapW] using swapW_mem_fiber hw i j
  · rw [swapW_swapW]

private theorem projected_pair (p : C → C) (hf : ∀ w ∈ words n r, 0 ≤ f w)
    {v : Fin n → C} (hv : v ∈ words n (push r p)) (i j : Fin n) :
    psi (project n r p f v) (project n r p f (swapW v i j)) ≤
      avg (fiber n r p v) (fun w => psi (f w) (f (swapW w i j))) := by
  rw [project_swap p f hv i j]
  exact psi_avg_le_avg (fiber n r p v) f (fun w => f (swapW w i j))
    (fun w hw => hf w (mem_fiber.mp hw).1)
    (fun w hw => hf _ (swapW_mem (mem_fiber.mp hw).1 i j))

/-- A pair of coarse labels selects precisely the corresponding rectangle of
fine labels. The estimate remains valid for empty or coincident coarse labels. -/
theorem edge_project_le (hr : ∑ a, r a = n) (p : C → C)
    (hf : ∀ w ∈ words n r, 0 ≤ f w) (a b : C) :
    edge n (push r p) (project n r p f) a b ≤
      ∑ i ∈ univ.filter (fun i => p i = a), ∑ j ∈ univ.filter (fun j => p j = b),
        edge n r f i j := by
  let F := fun w : Fin n → C =>
    ∑ i ∈ sites (p ∘ w) a, ∑ j ∈ sites (p ∘ w) b, psi (f w) (f (swapW w i j))
  have hsum : (∑ i ∈ univ.filter (fun i => p i = a),
      ∑ j ∈ univ.filter (fun j => p j = b), edge n r f i j) = avg (words n r) F := by
    rw [sum_edges]
    simp only [F, sites, mem_filter, mem_univ, true_and, Function.comp_apply]
  rw [hsum, ← avg_project hr p F]
  unfold edge avg
  refine div_le_div_of_nonneg_right (sum_le_sum fun v hv => ?_) (Nat.cast_nonneg _)
  have hF : project n r p F v = ∑ i ∈ sites v a, ∑ j ∈ sites v b,
      avg (fiber n r p v) (fun w => psi (f w) (f (swapW w i j))) := by
    unfold project avg
    simp only [← Finset.sum_div]
    rw [sum_comm_cycle (s := sites v a) (t := sites v b) (u := fiber n r p v)]
    apply congrArg (fun z : ℝ => z / (fiber n r p v).card)
    refine sum_congr rfl fun w hw => ?_
    unfold F
    rw [(mem_fiber.mp hw).2]
  rw [hF]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => projected_pair p hf hv i j

end
end Multislice
