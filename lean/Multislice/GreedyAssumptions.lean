import Multislice.Basic

/-! Inputs of the greedy induction, instantiated by the analytic and counting modules. -/

open Finset
namespace Multislice

structure GreedyAssumptions (C : Type) [Fintype C] [DecidableEq C] (n : ℕ) : Prop where
  degree_merge : ∀ (r : C → ℕ) {a b : C}, a ≠ b →
    degree n r = degree n (push r (merge a b)) + (r a : ℝ) * r b
  logCount_merge : ∀ (r : C → ℕ) {a b : C}, a ≠ b →
    logCount n r = logCount n (push r (merge a b)) + Real.log ((r a + r b).choose (r a))
  degree_terminal : ∀ {r : C → ℕ}, (∑ c, r c) = n → (active r).card ≤ 1 →
    degree n r = 0
  logCount_terminal : ∀ {r : C → ℕ}, (∑ c, r c) = n → (active r).card ≤ 1 →
    logCount n r = 0
  project_nonneg : ∀ {r : C → ℕ} (p : C → C) {f : (Fin n → C) → ℝ},
    (∀ w ∈ words n r, 0 ≤ f w) → ∀ v ∈ words n (push r p), 0 ≤ project n r p f v
  edge_comm : ∀ (r : C → ℕ) (f : (Fin n → C) → ℝ) (a b : C), edge n r f a b = edge n r f b a
  edge_self : ∀ (r : C → ℕ) (f : (Fin n → C) → ℝ) (a : C), edge n r f a a = 0
  edge_nonneg : ∀ {r : C → ℕ} {f : (Fin n → C) → ℝ},
    (∀ w ∈ words n r, 0 ≤ f w) → ∀ a b, 0 ≤ edge n r f a b
  total_edge : ∀ (r : C → ℕ) (f : (Fin n → C) → ℝ), total (edge n r f) = energy n r f
  edge_project_le : ∀ {r : C → ℕ} {f : (Fin n → C) → ℝ}, (∑ c, r c) = n →
    ∀ p : C → C, (∀ w ∈ words n r, 0 ≤ f w) → ∀ a b,
      edge n (push r p) (project n r p f) a b ≤
        ∑ i ∈ univ.filter (fun i => p i = a), ∑ j ∈ univ.filter (fun j => p j = b),
          edge n r f i j
  step : ∀ {r : C → ℕ} {f : (Fin n → C) → ℝ}, (∑ c, r c) = n →
    (∀ w ∈ words n r, 0 ≤ f w) → ∀ {a b : C}, a ≠ b → 0 < r a → 0 < r b →
    (r a : ℝ) * r b * Real.log 2 * (entropy (words n r) f -
      entropy (words n (push r (merge a b))) (project n r (merge a b) f)) ≤
    Real.log ((r a + r b).choose (r a)) * edge n r f a b

end Multislice
