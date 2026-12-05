module

public import Challenge
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Tactic.LinearCombination

public section

/-!
# Check the coordinate interpretation of the frozen rotation

This file imports the statement and Mathlib alone. All coordinates use the
frame from `HasFivefold`. The first two coordinates form the rotation plane.
-/

noncomputable section
namespace Fivefold.RotationCheck
open Real

theorem cosine : cos72 = Real.cos (2 * π / 5) := by
  rw [show 2 * π / 5 = 2 * (π / 5) by ring, cos_two_mul, cos_pi_div_five, cos72]
  linarith only [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

theorem sine : sin72 = Real.sin (2 * π / 5) := by
  have hp := Real.sin_pos_of_pos_of_lt_pi (x := 2 * π / 5) (by positivity) (by linarith [pi_pos])
  unfold sin72
  rw [cosine, show 1 - cos (2 * π / 5) ^ 2 = sin (2 * π / 5) ^ 2 by
    linarith only [sin_sq_add_cos_sq (2 * π / 5)], Real.sqrt_sq hp.le]

/-- The usual rotation matrix in the first two coordinates, with angle in radians. -/
def rotate (θ : ℝ) (p : E) : E :=
  WithLp.toLp 2 ![cos θ * p 0 - sin θ * p 1, sin θ * p 0 + cos θ * p 1, p 2]

theorem turn_eq_rotate : turn = rotate (2 * π / 5) := by
  funext p
  unfold turn rotate
  rw [cosine, sine]

theorem hasFivefold_iff (X : Set E) (R : ℝ) (x : E) :
    HasFivefold X R x ↔ ∃ F : E ≃ᵢ E, F x = 0 ∧
      rotate (2 * π / 5) '' (F '' cluster X R x) = F '' cluster X R x := by
  unfold HasFivefold
  rw [turn_eq_rotate]

theorem fixed_iff (p : E) : turn p = p ↔ p 0 = 0 ∧ p 1 = 0 := by
  constructor
  · intro h
    have hx : cos72 * p 0 - sin72 * p 1 = p 0 := congrArg (fun q : E => q 0) h
    have hy : sin72 * p 0 + cos72 * p 1 = p 1 := congrArg (fun q : E => q 1) h
    have hs : 0 < sin72 := by
      rw [sine]
      exact sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos])
    have hz : sin72 * (p 0 ^ 2 + p 1 ^ 2) = 0 := by
      linear_combination p 0 * hy - p 1 * hx
    have hz' := (mul_eq_zero.mp hz).resolve_left hs.ne'
    constructor <;> nlinarith only [hz', sq_nonneg (p 0), sq_nonneg (p 1)]
  · rintro ⟨hx, hy⟩
    ext i
    fin_cases i
    · change cos72 * p 0 - sin72 * p 1 = p 0
      rw [hx, hy, mul_zero, mul_zero, sub_zero]
    · change sin72 * p 0 + cos72 * p 1 = p 1
      rw [hx, hy, mul_zero, mul_zero, add_zero]
    · rfl

private theorem rotate_third (a : ℝ) (p : E) : rotate a p 2 = p 2 := rfl

private theorem rotate_add (a b : ℝ) (p : E) :
    rotate a (rotate b p) = rotate (a + b) p := by
  ext i
  fin_cases i
  · change cos a * (cos b * p 0 - sin b * p 1) - sin a * (sin b * p 0 + cos b * p 1) =
      cos (a + b) * p 0 - sin (a + b) * p 1
    rw [cos_add, sin_add]
    ring
  · change sin a * (cos b * p 0 - sin b * p 1) + cos a * (sin b * p 0 + cos b * p 1) =
      sin (a + b) * p 0 + cos (a + b) * p 1
    rw [cos_add, sin_add]
    ring
  · exact (rotate_third a (rotate b p)).trans
      ((rotate_third b p).trans (rotate_third (a + b) p).symm)

theorem fifth_iterate (p : E) : (turn^[5]) p = p := by
  change turn (turn (turn (turn (turn p)))) = p
  rw [turn_eq_rotate, rotate_add, rotate_add, rotate_add, rotate_add]
  generalize he : 2 * π / 5 = a
  rw [show a + a + a + a + a = 2 * π by rw [← he]; ring]
  ext i
  fin_cases i
  · change cos (2 * π) * p 0 - sin (2 * π) * p 1 = p 0
    simp
  · change sin (2 * π) * p 0 + cos (2 * π) * p 1 = p 1
    simp
  · rfl

theorem exact_period (p : E) (hp : ¬ (p 0 = 0 ∧ p 1 = 0)) :
    Function.minimalPeriod turn p = 5 := by
  have h : Function.IsPeriodicPt turn 5 p := fifth_iterate p
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h.minimalPeriod_dvd with he | he
  · exact (hp ((fixed_iff p).mp (Function.minimalPeriod_eq_one_iff_isFixedPt.mp he))).elim
  · exact he

/-- Turning by 144 degrees and by 72 degrees preserve exactly the same sets. -/
theorem double_invariant_iff (S : Set E) :
    rotate (4 * π / 5) '' S = S ↔ turn '' S = S := by
  have h2 : rotate (4 * π / 5) '' S = turn '' (turn '' S) := by
    rw [turn_eq_rotate, Set.image_image]
    simp_rw [rotate_add, show 2 * π / 5 + 2 * π / 5 = 4 * π / 5 by ring]
  rw [h2]
  constructor
  · intro h
    have h5 : turn '' (turn '' (turn '' (turn '' (turn '' S)))) = S := by
      simp only [Set.image_image]
      change (turn^[5]) '' S = S
      rw [show turn^[5] = id from funext fifth_iterate, Set.image_id]
    rwa [h, h] at h5
  · intro h
    rw [h, h]

private theorem zero_angle : rotate 0 = id := by
  funext p
  ext i
  fin_cases i
  · change cos 0 * p 0 - sin 0 * p 1 = p 0
    simp
  · change sin 0 * p 0 + cos 0 * p 1 = p 1
    simp
  · exact rotate_third 0 p

/-- Reversing the sense of a rotation preserves the same sets. -/
theorem negative_invariant_iff (θ : ℝ) (S : Set E) :
    rotate (-θ) '' S = S ↔ rotate θ '' S = S := by
  constructor
  · intro h
    have e : rotate θ '' (rotate (-θ) '' S) = S := by
      rw [Set.image_image]
      simp_rw [rotate_add, add_neg_cancel, zero_angle, Set.image_id]
    rwa [h] at e
  · intro h
    have e : rotate (-θ) '' (rotate θ '' S) = S := by
      rw [Set.image_image]
      simp_rw [rotate_add, neg_add_cancel, zero_angle, Set.image_id]
    rwa [h] at e

/-- In physical coordinates each of the four generators gives the same
cluster predicate, even when the frame reverses orientation. -/
theorem generators_iff (X : Set E) (R : ℝ) (x : E) (θ : ℝ)
    (hθ : θ = 2 * π / 5 ∨ θ = -(2 * π / 5) ∨ θ = 4 * π / 5 ∨ θ = -(4 * π / 5)) :
    HasFivefold X R x ↔ ∃ F : E ≃ᵢ E, F x = 0 ∧
      (fun p => F.symm (rotate θ (F p))) '' cluster X R x = cluster X R x := by
  have equiv (S : Set E) : rotate θ '' S = S ↔ turn '' S = S := by
    rcases hθ with rfl | rfl | rfl | rfl
    · rw [turn_eq_rotate]
    · rw [negative_invariant_iff, turn_eq_rotate]
    · exact double_invariant_iff S
    · rw [negative_invariant_iff, double_invariant_iff]
  unfold HasFivefold
  apply exists_congr
  intro F
  apply and_congr_right
  intro _
  rw [← equiv]
  have hi : Function.Injective (Set.image (F : E → E)) := Set.image_injective.mpr F.injective
  conv_rhs => rw [← hi.eq_iff]
  simp only [Set.image_image, IsometryEquiv.apply_symm_apply]

#print axioms negative_invariant_iff
#print axioms generators_iff
#print axioms double_invariant_iff
#print axioms cosine
#print axioms sine
#print axioms turn_eq_rotate
#print axioms hasFivefold_iff
#print axioms fixed_iff
#print axioms fifth_iterate
#print axioms exact_period

end Fivefold.RotationCheck
