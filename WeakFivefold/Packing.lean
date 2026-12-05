module

public import WeakFivefold.Azimuth
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! A2, packing part. Three rational bins in normalized height replace the
polar-angle packing argument. The proof works in the actual cluster, at scale d. -/
noncomputable section
namespace Fivefold

def band (z : ℝ) : Fin 3 :=
  if z < -24 / 100 then 0 else if z ≤ 24 / 100 then 1 else 2

theorem same_band_bound {z w : ℝ}
    (hz : |z| ≤ 7 / 10) (hw : |w| ≤ 7 / 10) (he : band z = band w) :
    |z - w| ≤ 48 / 100 := by
  rw [abs_le] at hz hw ⊢
  unfold band at he
  split_ifs at he <;> first | contradiction | norm_num at he
  all_goals constructor <;> linarith

theorem chord_upper : ringChord ≤ 1176 / 1000 := by
  have hs : (559:ℝ) / 250 < Real.sqrt 5 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  apply (sq_le_sq₀ ringChord_pos.le (by norm_num : (0:ℝ) ≤ 1176/1000)).1
  rw [ringChord_sq]
  unfold cos72
  linarith

theorem cos36_lower : 809 / 1000 ≤ cos36 := by
  unfold cos36
  have hs : (559:ℝ) / 250 < Real.sqrt 5 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith

def latitude (p : E) := p 2 / dist p 0
def equatorialFraction (p : E) := ringRadius p / dist p 0

theorem radial_pythagoras (p : E) :
    dist p 0 ^ 2 = ringRadius p ^ 2 + p 2 ^ 2 := by
  rw [dist_sq_xyz, ringRadius_sq]
  simp [ringRadiusSq]

theorem latitude_unit {p : E} (hp : 0 < dist p 0) :
    equatorialFraction p ^ 2 + latitude p ^ 2 = 1 := by
  unfold equatorialFraction latitude
  rw [div_pow, div_pow, ← add_div, ← radial_pythagoras]
  exact div_self (pow_ne_zero _ hp.ne')

theorem Model.fraction_bounds (M : Model) {p : E} (hp : p ∈ M.K)
    (ha : ¬ Axial p) (hs : dist p 0 ≤ ringChord * M.d) :
    72 / 100 ≤ equatorialFraction p ∧ equatorialFraction p ≤ 1 ∧ |latitude p| ≤ 7 / 10 := by
  have hd := le_of_not_gt (fun h => ha (M.short_axis p hp h))
  have hp0 := M.positive.trans_le hd
  have he : 72 / 100 ≤ equatorialFraction p := by
    apply (le_div_iff₀ hp0).2
    apply le_trans _ (M.ring_radius_ge hp ha)
    apply (le_div_iff₀ ringChord_pos).2
    have hu := hs.trans (mul_le_mul_of_nonneg_right chord_upper M.positive.le)
    have hu' := mul_le_mul_of_nonneg_right chord_upper hp0.le
    linarith
  have hu : equatorialFraction p ≤ 1 :=
    (div_le_one hp0).2 (ringRadius_le_distance p)
  refine ⟨he, hu, ?_⟩
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 7/10)).1
  rw [sq_abs]
  nlinarith [latitude_unit hp0]

theorem band_metric_bound {d a b r s z w : ℝ}
    (hd : 0 < d) (ha : d ≤ a) (hb : d ≤ b)
    (hua : a ≤ 1176/1000*d) (hub : b ≤ 1176/1000*d)
    (hr : 72/100 ≤ r) (hr' : r ≤ 1) (hs : 72/100 ≤ s) (hs' : s ≤ 1)
    (hz : r^2 + z^2 = 1) (hw : s^2 + w^2 = 1)
    (hgap : |z-w| ≤ 48/100) :
    a^2 + b^2 - 2*((809/1000)*(r*a)*(s*b) + z*a*(w*b)) < d^2 := by
  have ha0 := hd.trans_le ha
  have hb0 := hd.trans_le hb
  have hrad : |r-s| ≤ 28/100 := abs_le.mpr (by constructor <;> linarith)
  have hrad2 := pow_le_pow_left₀ (abs_nonneg _) hrad 2
  have hgap2 := pow_le_pow_left₀ (abs_nonneg _) hgap 2
  rw [sq_abs] at hrad2 hgap2
  have hrs : r*s ≤ 1 := by nlinarith
  have hpart : 2 - 2*(809/1000*r*s + z*w) ≤ 691/1000 := by
    linarith only [hrad2,hgap2,hrs,hz,hw]
  have hdif : |a-b| ≤ 176/1000*d := abs_le.mpr (by constructor <;> linarith)
  have hdif2 := pow_le_pow_left₀ (abs_nonneg _) hdif 2
  rw [sq_abs] at hdif2
  have hab := mul_le_mul hua hub hb0.le (by positivity)
  have hpart' := mul_le_mul_of_nonneg_left hpart (mul_nonneg ha0.le hb0.le)
  linarith only [hdif2, hab, hpart', sq_pos_of_pos hd]

theorem Model.same_bin_same_orbit (M : Model) (hns : M.NoShort)
    {p q : E} (hp : p ∈ M.K) (hq : q ∈ M.K) (ha : ¬ Axial p) (hb : ¬ Axial q)
    (hsp : dist p 0 ≤ ringChord * M.d) (hsq : dist q 0 ≤ ringChord * M.d)
    (hbin : band (latitude p) = band (latitude q)) :
    ∃ j : Fin 5, (turn^[j.val]) p = q := by
  obtain ⟨j,hdot⟩ := exists_turn_horizontal_dot_ge p q
  let v := (turn^[j.val]) p
  have hv : v ∈ M.K := M.iterate_turn_mem hp _
  have hd : dist v 0 = dist p 0 := by
    have ht : (turn^[j.val]) 0 = 0 := Function.iterate_fixed turn_zero _
    simpa only [ht] using (turn_iterate_isometry j.val).dist_eq p 0
  have hlp := le_of_not_gt (fun h => ha (M.short_axis p hp h))
  have hlq := le_of_not_gt (fun h => hb (M.short_axis q hq h))
  have hp0 := M.positive.trans_le hlp
  have hq0 := M.positive.trans_le hlq
  obtain ⟨hr,hr',hz⟩ := M.fraction_bounds hp ha hsp
  obtain ⟨hs,hs',hw⟩ := M.fraction_bounds hq hb hsq
  have hu := mul_le_mul_of_nonneg_right chord_upper M.positive.le
  have hbound := band_metric_bound M.positive hlp hlq (hsp.trans hu) (hsq.trans hu)
    hr hr' hs hs' (latitude_unit hp0) (latitude_unit hq0) (same_band_bound hz hw hbin)
  unfold equatorialFraction latitude at hbound
  rw [div_mul_cancel₀ _ hp0.ne', div_mul_cancel₀ _ hq0.ne',
    div_mul_cancel₀ _ hp0.ne', div_mul_cancel₀ _ hq0.ne'] at hbound
  have hdl : 809/1000 * ringRadius p * ringRadius q ≤ horizontalDot v q :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right cos36_lower (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).trans hdot
  have hzv : v 2 = p 2 := turn_iterate_third p _
  have hshort : dist v q < M.d := by
    have he : dist v q ^ 2 = dist v 0 ^ 2 + dist q 0 ^ 2 -
        2 * (horizontalDot v q + v 2 * q 2) := by
      rw [dist_sq_xyz, dist_sq_xyz, dist_sq_xyz]
      simp only [PiLp.zero_apply, sub_zero, horizontalDot]
      ring
    apply (sq_lt_sq₀ dist_nonneg M.positive.le).mp
    rw [he, hd, hzv]
    linarith only [hbound, hdl]
  refine ⟨j, ?_⟩
  by_contra hn
  obtain ⟨T,ht,hm⟩ := M.short_at hq
  have ht0 : dist (T v) 0 = dist v q := by simpa only [ht] using T.dist_eq v q
  exact hns (T v) ⟨(hm v hv hshort).1, fun h => hn (T.injective (h.trans ht.symm)),
    ht0.trans_lt hshort⟩

/-- Every family of pairwise distinct visible orbits up to k*d injects into Fin 3. -/
theorem Model.at_most_three_orbits (M : Model) (hns : M.NoShort)
    {ι : Type} (p : ι → E) (hp : ∀ i, p i ∈ M.K)
    (ha : ∀ i, ¬ Axial (p i)) (hs : ∀ i, dist (p i) 0 ≤ ringChord * M.d)
    (hne : ∀ i j, (∃ n : Fin 5, (turn^[n.val]) (p i) = p j) → i = j) :
    Function.Injective (fun i => band (latitude (p i))) := by
  intro i j he
  exact hne i j (M.same_bin_same_orbit hns (hp i) (hp j) (ha i) (ha j) (hs i) (hs j) he)

end Fivefold
