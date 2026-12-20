import Multislice.WordOps
import Multislice.Jensen

/-! Functions defined only on the word space, with a sum over i < j. -/

open Finset
namespace Multislice
noncomputable section

variable {C : Type} [Fintype C] [DecidableEq C] {n : ℕ} {r : C → ℕ}

abbrev Omega (n : ℕ) (r : C → ℕ) := ↥(words n r)

def transpose (w : Omega n r) (i j : Fin n) : Omega n r :=
  ⟨swapW w.val i j, swapW_mem w.property i j⟩

def Q (f : Omega n r → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n with i < j,
    avg univ (fun w : Omega n r => psi (f w) (f (transpose w i j)))

def admissible (n : ℕ) (r : C → ℕ) (k : ℝ) : Prop :=
  ∀ f : Omega n r → ℝ, (∀ w, 0 ≤ f w) → k * entropy univ f ≤ Q f

private theorem unordered_eq (A : Fin n → Fin n → ℝ) (hs : ∀ i j, A i j = A j i)
    (hz : ∀ i, A i i = 0) :
    (∑ i, ∑ j with i < j, A i j) = (∑ i, ∑ j, A i j) / 2 := by
  let U := fun i j => if i < j then A i j else 0
  have h (i j) : A i j = U i j + U j i := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [U, hij, not_lt.mpr hij.le]
    · simp [U, hz]
    · simp [U, hji, not_lt.mpr hji.le, hs i j]
  have he : (∑ i, ∑ j, A i j) = (∑ i, ∑ j, U i j) + (∑ i, ∑ j, U j i) := by
    simp only [h, sum_add_distrib]
  have hU : (∑ i, ∑ j, U j i) = ∑ i, ∑ j, U i j := sum_comm
  rw [he, hU]
  simp only [U, sum_filter]
  ring

private theorem avg_Omega (r : C → ℕ) (g : (Fin n → C) → ℝ) :
    avg univ (fun w : Omega n r => g w.val) = avg (words n r) g := by
  change avg (words n r).attach (fun w => g w.val) = _
  rw [avg, avg, card_attach, sum_attach]

theorem entropy_restrict (r : C → ℕ) (f : (Fin n → C) → ℝ) :
    entropy univ (fun w : Omega n r => f w.val) = entropy (words n r) f := by
  unfold entropy
  rw [avg_Omega r (fun w => phi (f w)), avg_Omega r f]

theorem Q_restrict (r : C → ℕ) (f : (Fin n → C) → ℝ) :
    Q (fun w : Omega n r => f w.val) = energy n r f := by
  let A := fun i j w => psi (f w) (f (swapW w i j))
  have hs (i j : Fin n) :
      avg (words n r) (A i j) = avg (words n r) (A j i) := by
    dsimp only [A, swapW]
    rw [Equiv.swap_comm i j]
  have hz (i : Fin n) : avg (words n r) (A i i) = 0 := by
    simp [A, avg, swapW, psi_self]
  have h : Q (fun w : Omega n r => f w.val) =
      ∑ i, ∑ j with i < j, avg (words n r) (A i j) := by
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => avg_Omega r (A i j)))
  rw [h, unordered_eq _ hs hz]
  unfold energy avg
  simp only [← Finset.sum_div]
  have hr : (∑ i, ∑ j, ∑ w ∈ words n r, A i j w) =
      ∑ w ∈ words n r, ∑ i, ∑ j, A i j w := by
    calc
      _ = ∑ i, ∑ w ∈ words n r, ∑ j, A i j w := sum_congr rfl (fun _ _ => sum_comm)
      _ = _ := sum_comm
  rw [hr, div_div, div_div, mul_comm _ (2 : ℝ)]

theorem admissible_iff_feasible (n : ℕ) (r : C → ℕ) (k : ℝ) :
    admissible n r k ↔ feasible n r k := by
  constructor
  · intro hk f hf
    rw [← entropy_restrict r f, ← Q_restrict r f]
    exact hk _ (fun w => hf _ w.property)
  · intro hk f hf
    let g : (Fin n → C) → ℝ := fun w => if h : w ∈ words n r then f ⟨w, h⟩ else 0
    have eg : (fun w : Omega n r => g w.val) = f := by
      funext w
      exact dif_pos w.property
    have hg : ∀ w ∈ words n r, 0 ≤ g w := by
      intro w hw
      dsimp only [g]
      rw [dif_pos hw]
      exact hf _
    have h := hk g hg
    rw [← entropy_restrict r g, ← Q_restrict r g, eg] at h
    exact h

end
end Multislice
