import Multislice.Basic

/-! Unnormalized exchange sums on the Johnson graph. -/

open Finset
noncomputable section

namespace Multislice.Binary

variable {n : ℕ}

/-- Total kernel over unequal pairs oriented from an occupied to a vacant site. -/
def E (s : Finset (Fin n)) (k : ℕ) (f : Finset (Fin n) → ℝ) (K : ℝ → ℝ → ℝ) : ℝ :=
  ∑ w ∈ s.powersetCard k, ∑ i ∈ w, ∑ j ∈ s \ w, K (f w) (f (insert j (w.erase i)))

def M1 (s : Finset (Fin n)) (k : ℕ) (f : Finset (Fin n) → ℝ) (x : Fin n) : ℝ :=
  avg ((s.erase x).powersetCard (k - 1)) (fun t => f (insert x t))

def M0 (s : Finset (Fin n)) (k : ℕ) (f : Finset (Fin n) → ℝ) (x : Fin n) : ℝ :=
  avg ((s.erase x).powersetCard k) f

variable {s : Finset (Fin n)} {k : ℕ}

theorem choose_one (hk : 0 < k) (hlt : k < s.card) :
    (s.card : ℝ) * ↑((s.card - 1).choose (k - 1)) = (s.card.choose k : ℝ) * k := by
  have h := Nat.add_one_mul_choose_eq (s.card - 1) (k - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s.card), Nat.sub_add_cancel hk] at h
  exact_mod_cast h

theorem choose_zero (hk : 0 < k) (hlt : k < s.card) :
    (s.card : ℝ) * ↑((s.card - 1).choose k) = (s.card.choose k : ℝ) * ↑(s.card - k) := by
  have h := Nat.choose_mul_succ_eq (s.card - 1) k
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s.card), Nat.mul_comm _ s.card] at h
  exact_mod_cast h

end Multislice.Binary
