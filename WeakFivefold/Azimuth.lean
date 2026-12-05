module

public import WeakFivefold.Rotation
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Fivefold

noncomputable section

def cos36 : ℝ := (1 + Real.sqrt 5) / 4

def horizontalDot (p q : E) : ℝ := p 0 * q 0 + p 1 * q 1

def horizontalDet (p q : E) : ℝ := p 0 * q 1 - p 1 * q 0

theorem cos36_pos : 0 < cos36 := by
  unfold cos36
  positivity

theorem cos36_sq : cos36 ^ 2 = (1 + cos72) / 2 := by
  have h : (Real.sqrt (5 : ℝ)) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold cos36 cos72
  nlinarith only [h]

theorem sin72_pos : 0 < sin72 := by
  unfold sin72
  apply Real.sqrt_pos.2
  have h : cos72 ^ 2 < (1 : ℝ) ^ 2 :=
    (sq_lt_sq₀ cos72_pos.le (by norm_num)).2 cos72_lt_one
  linarith

theorem horizontal_lagrange (p q : E) :
    horizontalDot p q ^ 2 + horizontalDet p q ^ 2 =
      (ringRadius p * ringRadius q) ^ 2 := by
  rw [mul_pow, ringRadius_sq, ringRadius_sq]
  unfold horizontalDot horizontalDet ringRadiusSq
  ring

theorem horizontal_dot_turn (p q : E) :
    horizontalDot (turn p) q = cos72 * horizontalDot p q + sin72 * horizontalDet p q := by
  unfold horizontalDot horizontalDet
  rw [turn_apply_zero, turn_apply_one]
  ring

theorem horizontal_dot_turn_inverse (p q : E) :
    horizontalDot ((turn^[4]) p) q =
      cos72 * horizontalDot p q - sin72 * horizontalDet p q := by
  change horizontalDot (turn (turn (turn (turn p)))) q = _
  unfold horizontalDot horizontalDet
  rw [turn_four_apply_zero, turn_four_apply_one]
  ring

private theorem turn_fin_orbit_next (p : E) (j : Fin 5) :
    turn ((turn^[j.val]) p) = (turn^[(j + 1).val]) p := by
  fin_cases j <;> first | rfl | exact turn_iterate_five_apply p

private theorem turn_fin_orbit_prev (p : E) (j : Fin 5) :
    (turn^[4]) ((turn^[j.val]) p) = (turn^[(j - 1).val]) p := by
  apply turn_isometry.injective
  have h : turn ((turn^[4]) ((turn^[j.val]) p)) = (turn^[j.val]) p :=
    turn_iterate_five_apply _
  have hidx : j - 1 + 1 = j := by fin_cases j <;> decide
  rw [h, turn_fin_orbit_next, hidx]

/-- A vector maximizing the horizontal dot product on a fivefold orbit has
horizontal cosine at least cos 36°, obtained by comparing its two neighbors. -/
theorem cos36_mul_radii_le_of_horizontal_local_max {p q : E}
    (hnext : horizontalDot (turn p) q ≤ horizontalDot p q)
    (hprev : horizontalDot ((turn^[4]) p) q ≤ horizontalDot p q) :
    cos36 * ringRadius p * ringRadius q ≤ horizontalDot p q := by
  rw [horizontal_dot_turn] at hnext
  rw [horizontal_dot_turn_inverse] at hprev
  set D := horizontalDot p q
  set A := horizontalDet p q
  have hp : 0 < 1 - cos72 := by linarith [cos72_lt_one]
  have hprod : 0 ≤ (1 - cos72) * D := by linarith only [hnext, hprev]
  have hD : 0 ≤ D := (mul_nonneg_iff_of_pos_left hp).1 hprod
  have hA : |sin72 * A| ≤ (1 - cos72) * D := abs_le.2
    ⟨by linarith only [hprev], by linarith only [hnext]⟩
  have hsq := (sq_le_sq₀ (abs_nonneg _) hprod).2 hA
  rw [sq_abs, mul_pow, mul_pow] at hsq
  have hs : sin72 ^ 2 = (1 - cos72) * (1 + cos72) := by
    nlinarith only [turn_cos_sq_add_sin_sq]
  rw [hs] at hsq
  have hred : (1 + cos72) * A ^ 2 ≤ (1 - cos72) * D ^ 2 := by
    apply (mul_le_mul_iff_right₀ hp).1
    nlinarith only [hsq]
  have hlam : D ^ 2 + A ^ 2 = (ringRadius p * ringRadius q) ^ 2 :=
    horizontal_lagrange p q
  have hlam' := congrArg (fun t : ℝ => ((1 + cos72) / 2) * t) hlam
  have hbound : (cos36 * ringRadius p * ringRadius q) ^ 2 ≤ D ^ 2 := by
    rw [mul_assoc, mul_pow, cos36_sq]
    nlinarith only [hred, hlam']
  have hnonneg : 0 ≤ cos36 * ringRadius p * ringRadius q :=
    mul_nonneg (mul_nonneg cos36_pos.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  exact (sq_le_sq₀ hnonneg hD).1 hbound

/-- A fivefold orbit always has a horizontal azimuthal match within 36°. The numerical
inequality also makes sense, and still holds, when a projected vector vanishes. -/
theorem exists_turn_horizontal_dot_ge (p q : E) :
    ∃ j : Fin 5, cos36 * ringRadius p * ringRadius q ≤ horizontalDot ((turn^[j.val]) p) q := by
  obtain ⟨j, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin 5))
      (fun i => horizontalDot ((turn^[i.val]) p) q) Finset.univ_nonempty
  refine ⟨j, ?_⟩
  have hn : horizontalDot (turn ((turn^[j.val]) p)) q ≤ horizontalDot ((turn^[j.val]) p) q := by
    rw [turn_fin_orbit_next]
    exact hmax (j + 1) (Finset.mem_univ _)
  have hp : horizontalDot ((turn^[4]) ((turn^[j.val]) p)) q ≤ horizontalDot ((turn^[j.val]) p) q := by
    rw [turn_fin_orbit_prev]
    exact hmax (j - 1) (Finset.mem_univ _)
  simpa only [ringRadius_iterate_turn] using cos36_mul_radii_le_of_horizontal_local_max hn hp

private theorem cos36_gt_half_chord_sq : ringChord ^ 2 / 2 < cos36 := by
  rw [ringChord_sq]
  unfold cos36 cos72
  have h : 2 < Real.sqrt (5 : ℝ) := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith only [h]

theorem turn_iterate_isometry (n : ℕ) : Isometry (turn^[n]) := by
  induction n with
  | zero => exact isometry_id
  | succ n ih =>
    rw [Function.iterate_succ]
    exact ih.comp turn_isometry

/-- Off-axis points at the shortest off-axis distance, on the same closed hemisphere
and in different orbits, give a short edge between the two orbits. -/
theorem Model.same_hemisphere_short_pair (M : Model) {p q : E}
    (hp : p ∈ M.K) (hq : q ∈ M.K) (hpa : ¬ Axial p) (hqa : ¬ Axial q)
    (hpd : dist p 0 = M.d) (hqd : dist q 0 = M.d) (hsame : 0 ≤ p 2 * q 2)
    (hdistinct : ∀ j : Fin 5, (turn^[j.val]) p ≠ q) :
    ∃ j : Fin 5, (turn^[j.val]) p ∈ M.K ∧ (turn^[j.val]) p ≠ q ∧
      dist ((turn^[j.val]) p) q < M.d := by
  obtain ⟨j, hdot⟩ := exists_turn_horizontal_dot_ge p q
  let v : E := (turn^[j.val]) p
  have hvm : v ∈ M.K := M.iterate_turn_mem hp j.val
  have hvq : v ≠ q := hdistinct j
  have hvo : dist v 0 = M.d := by
    have hz : (turn^[j.val]) (0 : E) = 0 := Function.iterate_fixed turn_zero j.val
    change dist ((turn^[j.val]) p) 0 = M.d
    rw [← hz, (turn_iterate_isometry j.val).dist_eq]
    exact hpd
  have hvz : v 2 = p 2 := turn_iterate_third p j.val
  have hpR := M.ring_radius_ge hp hpa
  have hqR := M.ring_radius_ge hq hqa
  have hdR : 0 < M.d / ringChord := div_pos M.positive ringChord_pos
  have hrprod : (M.d / ringChord) ^ 2 ≤ ringRadius p * ringRadius q := by
    have hh := mul_le_mul hpR hqR hdR.le (show 0 ≤ ringRadius p from Real.sqrt_nonneg _)
    simpa only [pow_two] using hh
  have hprod := mul_lt_mul_of_pos_right cos36_gt_half_chord_sq (sq_pos_of_pos hdR)
  have hdiv : (M.d / ringChord) * ringChord = M.d :=
    div_mul_cancel₀ _ ringChord_pos.ne'
  have hid : ringChord ^ 2 / 2 * (M.d / ringChord) ^ 2 = M.d ^ 2 / 2 := calc
    _ = ((M.d / ringChord) * ringChord) ^ 2 / 2 := by ring
    _ = _ := by rw [hdiv]
  have hdot' : M.d ^ 2 / 2 < horizontalDot v q := by
    calc
      _ = ringChord ^ 2 / 2 * (M.d / ringChord) ^ 2 := hid.symm
      _ < cos36 * (M.d / ringChord) ^ 2 := hprod
      _ ≤ cos36 * (ringRadius p * ringRadius q) :=
        mul_le_mul_of_nonneg_left hrprod cos36_pos.le
      _ ≤ _ := by simpa only [mul_assoc] using hdot
  refine ⟨j, hvm, hvq, ?_⟩
  have hvSq := dist_sq_xyz v 0
  have hqSq := dist_sq_xyz q 0
  rw [hvo] at hvSq
  rw [hqd] at hqSq
  simp only [PiLp.zero_apply, sub_zero] at hvSq hqSq
  have hsign : 0 ≤ v 2 * q 2 := by rw [hvz]; exact hsame
  unfold horizontalDot at hdot'
  apply (sq_lt_sq₀ dist_nonneg M.positive.le).1
  rw [dist_sq_xyz]
  nlinarith only [hvSq, hqSq, hdot', hsign]

/-- With no short edges, any two points on closest off-axis rings in the same closed
hemisphere belong to the same fivefold orbit. -/
theorem Model.same_hemisphere_same_orbit_of_noShort (M : Model) (hns : M.NoShort) {p q : E}
    (hp : p ∈ M.K) (hq : q ∈ M.K) (hpa : ¬ Axial p) (hqa : ¬ Axial q)
    (hpd : dist p 0 = M.d) (hqd : dist q 0 = M.d) (hsame : 0 ≤ p 2 * q 2) :
    ∃ j : Fin 5, (turn^[j.val]) p = q := by
  by_contra! hdistinct
  obtain ⟨j, hjm, hjq, hjd⟩ :=
    M.same_hemisphere_short_pair hp hq hpa hqa hpd hqd hsame hdistinct
  obtain ⟨T, hT, hm⟩ := M.recenter hq
  let v : E := (turn^[j.val]) p
  have hmem := hm v hjm (hjd.le.trans M.visible)
  have hne : T v ≠ 0 := by
    intro hv
    exact hjq (T.injective (hv.trans hT.symm))
  have hlt : dist (T v) 0 < M.d := by rw [← hT, T.dist_eq]; exact hjd
  exact hns (T v) ⟨hmem, hne, hlt⟩

end

end Fivefold

