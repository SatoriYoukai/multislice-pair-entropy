import Mathlib

/-! Finite, unnormalized transposition model. -/

open Finset
namespace Multislice
noncomputable section

def phi (x : ℝ) : ℝ := x * Real.log x
def psiP (p x y : ℝ) : ℝ := p * phi x + (1 - p) * phi y - phi (p * x + (1 - p) * y)
def psi (x y : ℝ) : ℝ := (phi x + phi y) / 2 - phi ((x + y) / 2)
def binH (p : ℝ) : ℝ := -phi p - phi (1 - p)

def avg {α : Type} (s : Finset α) (f : α → ℝ) : ℝ := (∑ x ∈ s, f x) / s.card
def entropy {α : Type} (s : Finset α) (f : α → ℝ) : ℝ :=
  avg s (fun x => phi (f x)) - phi (avg s f)

def binQ {n : ℕ} (s : Finset (Fin n)) (k : ℕ) (f : Finset (Fin n) → ℝ) : ℝ :=
  avg (s.powersetCard k) (fun w =>
    ∑ i ∈ w, ∑ j ∈ s \ w, psi (f w) (f (insert j (w.erase i))))

def BinaryBound : Prop :=
  ∀ {n : ℕ} (s : Finset (Fin n)) (k : ℕ), 0 < k → k < s.card →
  ∀ f : Finset (Fin n) → ℝ, (∀ w ∈ s.powersetCard k, 0 ≤ f w) →
    (k : ℝ) * (s.card - k : ℕ) * Real.log 2 * entropy (s.powersetCard k) f ≤
      Real.log (s.card.choose k) * binQ s k f

variable {C : Type} [Fintype C] [DecidableEq C]

def sites {n : ℕ} (w : Fin n → C) (a : C) : Finset (Fin n) :=
  univ.filter fun i => w i = a

def words (n : ℕ) (r : C → ℕ) : Finset (Fin n → C) :=
  univ.filter fun w => ∀ a, (sites w a).card = r a

def swapW {n : ℕ} (w : Fin n → C) (i j : Fin n) : Fin n → C := w ∘ Equiv.swap i j

def push (r : C → ℕ) (p : C → C) (a : C) : ℕ :=
  ∑ i ∈ univ.filter (fun i => p i = a), r i

def merge (a b x : C) : C := if x = b then a else x

def fiber (n : ℕ) (r : C → ℕ) (p : C → C) (v : Fin n → C) : Finset (Fin n → C) :=
  (words n r).filter fun w => p ∘ w = v

def project (n : ℕ) (r : C → ℕ) (p : C → C) (f : (Fin n → C) → ℝ) (v : Fin n → C) : ℝ :=
  avg (fiber n r p v) f

def edge (n : ℕ) (r : C → ℕ) (f : (Fin n → C) → ℝ) (a b : C) : ℝ :=
  avg (words n r) (fun w =>
    ∑ i ∈ sites w a, ∑ j ∈ sites w b, psi (f w) (f (swapW w i j)))

def energy (n : ℕ) (r : C → ℕ) (f : (Fin n → C) → ℝ) : ℝ :=
  avg (words n r) (fun w =>
    (∑ i : Fin n, ∑ j : Fin n, psi (f w) (f (swapW w i j))) / 2)

def total (e : C → C → ℝ) : ℝ := (∑ a, ∑ b, e a b) / 2
def degree (n : ℕ) (r : C → ℕ) : ℝ :=
  (∑ a, (r a : ℝ) * ((n : ℝ) - r a)) / 2

def logCount (n : ℕ) (r : C → ℕ) : ℝ :=
  Real.log ((n.factorial : ℝ) / ∏ a, ((r a).factorial : ℝ))

def feasible (n : ℕ) (r : C → ℕ) (K : ℝ) : Prop :=
  ∀ f : (Fin n → C) → ℝ, (∀ w ∈ words n r, 0 ≤ f w) →
    K * entropy (words n r) f ≤ energy n r f

def active (r : C → ℕ) : Finset C := univ.filter (fun a => 0 < r a)

end
end Multislice
