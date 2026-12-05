module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Isometry

@[expose] public section

/-! The frozen mathematical problem. This file does not import proof modules. -/
noncomputable section
namespace Fivefold

abbrev E := EuclideanSpace ℝ (Fin 3)

def Separated (X : Set E) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ dist x y

def RelativelyDense (X : Set E) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ p : E, ∃ x ∈ X, dist p x ≤ b

def Delone (X : Set E) : Prop := Separated X ∧ RelativelyDense X

def nearestDistance (X : Set E) (p : E) : ℝ := sInf (dist p '' X)

def coveringRadius (X : Set E) : ℝ := sSup (Set.range (nearestDistance X))

def cluster (X : Set E) (R : ℝ) (x : E) : Set E :=
  {y | y ∈ X ∧ dist y x ≤ 2 * R}

def PointedCongruent (X : Set E) (R : ℝ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, ∃ f : E ≃ᵢ E, f x = y ∧ f '' cluster X R x = cluster X R y

/-- cos(2π/5) and the positive square root giving sin(2π/5). -/
def cos72 : ℝ := (Real.sqrt 5 - 1) / 4
def sin72 : ℝ := Real.sqrt (1 - cos72 ^ 2)

def turn (p : E) : E :=
  WithLp.toLp 2 ![cos72 * p 0 - sin72 * p 1, sin72 * p 0 + cos72 * p 1, p 2]

/-- The frame sends the marked center to zero. Its third coordinate axis is free. -/
def HasFivefold (X : Set E) (R : ℝ) (x : E) : Prop :=
  ∃ F : E ≃ᵢ E, F x = 0 ∧ turn '' (F '' cluster X R x) = F '' cluster X R x

/-- Dolbilin's weak fivefold conjecture, with the exact covering radius. -/
def WeakFivefold : Prop :=
  ∀ X : Set E, Delone X → PointedCongruent X (coveringRadius X) →
    ∀ x ∈ X, ¬ HasFivefold X (coveringRadius X) x

end Fivefold

/-- The statement for the Palomar judge only. No solution imports this file.
The radius is exact, the clusters are closed and every center is quantified. -/
theorem Fivefold.weak_fivefold : Fivefold.WeakFivefold := by
  sorry
