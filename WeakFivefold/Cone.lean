module

public import WeakFivefold.Cover
public import WeakFivefold.Dimer

@[expose] public section

/-! Visibility of unit-ring sides in the isolated dimer case, at the
physical scale of the coordinate model. -/
noncomputable section
namespace Fivefold.Cone
open scoped RealInnerProductSpace

def B := Real.sqrt ((5 + Real.sqrt 5) / 10)
def H := Real.sqrt ((5 - Real.sqrt 5) / 10)

theorem Bpos : 0 < B := lt_trans (by norm_num) Pairs.cone_constants.1

theorem Hpos : 0 < H :=
  Real.sqrt_pos.2 (by linarith [Pairs.sqrt_five_enclosure.2])

theorem Bsq : B ^ 2 = (5 + Real.sqrt 5) / 10 := Real.sq_sqrt (by positivity)

theorem circle : B ^ 2 + H ^ 2 = 1 := by
  rw [Bsq, H, Real.sq_sqrt (by linarith [Pairs.sqrt_five_enclosure.2])]
  ring

theorem B_eq : B = 1 / ringChord := by
  apply (eq_div_iff ringChord_pos.ne').2
  apply (sq_eq_sq₀ (mul_nonneg Bpos.le ringChord_pos.le) zero_le_one).mp
  rw [mul_pow, Bsq, ringChord_sq, cos72]
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

theorem inner_xyz (p q : E) : ⟪p,q⟫ = horizontalDot p q + p 2 * q 2 := by
  have h := norm_sub_sq_real p q
  rw [← dist_eq_norm, ← dist_zero_right p, ← dist_zero_right q,
    dist_sq_xyz, dist_sq_xyz, dist_sq_xyz] at h
  simp only [PiLp.zero_apply] at h
  unfold horizontalDot
  linarith only [h]

def dir (s t : ℝ) (y : E) : E :=
  WithLp.toLp 2 ![H * t * y 0 / ringRadius y, H * t * y 1 / ringRadius y, B * s]

theorem dir_norm {s t : ℝ} {y : E} (hs : s ^ 2 = 1) (ht : t ^ 2 = 1)
    (hy : 0 < ringRadius y) : ‖dir s t y‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← dist_zero_right, dist_sq_xyz]
  simp only [PiLp.zero_apply, sub_zero]
  change (H * t * y 0 / ringRadius y) ^ 2 + (H * t * y 1 / ringRadius y) ^ 2 +
    (B * s) ^ 2 = _
  rw [div_pow, div_pow, ← add_div, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, ht, hs]
  have hr : y 0 ^ 2 + y 1 ^ 2 = ringRadius y ^ 2 := (ringRadius_sq y).symm
  rw [← mul_add, hr, mul_div_cancel_right₀ _ (pow_ne_zero 2 hy.ne')]
  linarith only [circle]

theorem inner_dir (p y : E) (s t : ℝ) :
    ⟪p,dir s t y⟫ = B * (s * p 2) + H * (t * horizontalDot p y / ringRadius y) := by
  rw [inner_xyz]
  change p 0 * (H * t * y 0 / ringRadius y) + p 1 * (H * t * y 1 / ringRadius y) +
    p 2 * (B * s) = _
  unfold horizontalDot
  ring

variable (M : Model)
def R (p : E) := ringRadius p / M.d
def Z (s : ℝ) (p : E) := s * p 2 / M.d
def P (t : ℝ) (p y : E) := t * horizontalDot p y / ringRadius y / M.d

theorem radial {s : ℝ} (hs : s ^ 2 = 1) (p : E) :
    R M p ^ 2 + Z M s p ^ 2 = dist p 0 ^ 2 / M.d ^ 2 := by
  unfold R Z
  rw [div_pow, div_pow, mul_pow, hs, one_mul, ← add_div, ← radial_pythagoras]

theorem projection_le {t : ℝ} (ht : t ^ 2 = 1) (p : E) {y : E} (hy : 0 < ringRadius y) :
    P M t p y ≤ R M p := by
  unfold P R
  apply div_le_div_of_nonneg_right _ M.positive.le
  apply (div_le_iff₀ hy).2
  have hn : 0 ≤ ringRadius p := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (mul_nonneg hn hy.le)
  rw [mul_pow, ht, one_mul]
  linarith only [horizontal_lagrange p y, sq_nonneg (horizontalDet p y)]

theorem orientation (h : M.Dimer) :
    ∃ s : ℝ, s ^ 2 = 1 ∧ ∀ p, M.Short p → Z M s p ≤ 0 := by
  obtain ⟨a,ha,hu⟩ := h
  rcases le_total (a 2) 0 with hl|hl
  · refine ⟨1, by norm_num, fun p hp => ?_⟩
    rw [hu p hp, Z, one_mul]
    exact div_nonpos_of_nonpos_of_nonneg hl M.positive.le
  · refine ⟨-1, by norm_num, fun p hp => ?_⟩
    rw [hu p hp, Z, neg_one_mul]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl) M.positive.le

structure Box (s : ℝ) (p : E) : Prop where
  mem : p ∈ M.K
  low : B ≤ R M p
  high : R M p < 0.9
  south : 0.27 < Z M s p
  north : Z M s p < 0.73

def Hit (s t : ℝ) (p y : E) :=
  B * (R M p ^ 2 + Z M s p ^ 2) < B * Z M s p + H * P M t p y

theorem hit_exists {s t : ℝ} (hs : s ^ 2 = 1) (ht : t ^ 2 = 1)
    (ho : ∀ p, M.Short p → Z M s p ≤ 0)
    (hsmall : 2 * coveringRadius M.X < ringChord * M.d)
    {y : E} (hy : 0 < ringRadius y) : ∃ p, Box M s p ∧ Hit M s t p y := by
  obtain ⟨p,hp,hn,hc⟩ := M.strict_cone_direction (dir_norm hs ht hy) hsmall
  have hd := M.positive
  have hh : Hit M s t p y := by
    rw [inner_dir, ← B_eq] at hc
    unfold Hit
    rw [radial M hs]
    unfold Z P
    rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
    rw [div_lt_div_iff₀ (by positivity) hd]
    nlinarith only [mul_lt_mul_of_pos_right hc hd]
  have ha : ¬ Axial p := by
    intro ha
    have hz : R M p = 0 := by
      simp [R, ringRadius, ringRadiusSq, ha.1, ha.2]
    have hu : P M t p y = 0 := by simp [P, horizontalDot, ha.1, ha.2]
    have hi := hh
    unfold Hit at hi
    rw [hz, hu, zero_pow (by decide : 2 ≠ 0), zero_add, mul_zero, add_zero] at hi
    have ht' := lt_of_mul_lt_mul_left hi Bpos.le
    have hl : 0 < Z M s p := (sq_nonneg _).trans_lt ht'
    have hlt : Z M s p < 1 := by nlinarith only [ht', sq_nonneg (Z M s p - 1)]
    have hdist : dist p 0 < M.d := by
      apply (sq_lt_sq₀ dist_nonneg hd.le).mp
      have hr := radial M hs p
      rw [hz, zero_pow (by decide : 2 ≠ 0), zero_add] at hr
      exact (div_lt_one (by positivity : 0 < M.d ^ 2)).mp (hr ▸ ht'.trans hlt)
    exact hl.not_ge (ho p ⟨hp,hn,hdist⟩)
  have hR : B ≤ R M p := by
    rw [R, le_div_iff₀ hd, B_eq, one_div, inv_mul_eq_div]
    exact M.ring_radius_ge hp ha
  have hc' := hh
  unfold Hit at hc'
  rw [add_comm (R M p ^ 2)] at hc'
  obtain ⟨hl,hu,hr⟩ := Pairs.cone_cylinder_box_exact hR (projection_le M ht p hy) hc'
  exact ⟨p, ⟨hp,hR,hr,hl,hu⟩, hh⟩

theorem dot_comm (p q : E) : horizontalDot p q = horizontalDot q p := by
  unfold horizontalDot
  ring

theorem dist_horizontal (p q : E) :
    dist p q ^ 2 = ringRadius p ^ 2 + ringRadius q ^ 2 - 2 * horizontalDot p q +
      (p 2 - q 2) ^ 2 := by
  rw [dist_sq_xyz, ringRadius_sq, ringRadius_sq]
  unfold ringRadiusSq horizontalDot
  ring

theorem dot_turn_both (p q : E) : horizontalDot (turn p) (turn q) = horizontalDot p q := by
  have he := congrArg (fun x : ℝ => x ^ 2) (turn_isometry.dist_eq p q)
  rw [dist_horizontal, dist_horizontal, ringRadius_turn, ringRadius_turn, turn_apply_two,
    turn_apply_two] at he
  linarith only [he]

theorem dot_lower (q : E) (j : Fin 5) :
    -cos36 * ringRadius q ^ 2 ≤ horizontalDot q ((turn^[j.val]) q) := by
  have h0 : horizontalDot q q = ringRadius q ^ 2 := by
    rw [ringRadius_sq]
    unfold horizontalDot ringRadiusSq
    ring
  have hd : horizontalDet q q = 0 := by unfold horizontalDet; ring
  have hlo : -cos36 * ringRadius q ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr cos36_pos.le) (sq_nonneg _)
  have hhi := mul_nonneg cos72_pos.le (sq_nonneg (ringRadius q))
  have h2 : horizontalDot (turn (turn q)) q = -cos36 * ringRadius q ^ 2 := by
    rw [ringRadius_sq, horizontalDot, turn_twice_apply_zero, turn_twice_apply_one,
      turnCosTwice_eq]
    unfold ringRadiusSq cos72 cos36
    ring
  rw [dot_comm]
  fin_cases j
  · exact hlo.trans ((sq_nonneg _).trans h0.ge)
  · change _ ≤ horizontalDot (turn q) q
    rw [horizontal_dot_turn, hd, h0, mul_zero, add_zero]
    exact hlo.trans hhi
  · exact h2.ge
  · change _ ≤ horizontalDot ((turn^[3]) q) q
    have he : horizontalDot ((turn^[3]) q) q = horizontalDot ((turn^[5]) q) (turn (turn q)) := by
      change _ = horizontalDot (turn (turn ((turn^[3]) q))) (turn (turn q))
      rw [dot_turn_both, dot_turn_both]
    rw [he, turn_iterate_five_apply, dot_comm, h2]
  · change _ ≤ horizontalDot ((turn^[4]) q) q
    rw [horizontal_dot_turn_inverse, hd, h0, mul_zero, sub_zero]
    exact hlo.trans hhi

theorem opposite_hit_separate {s : ℝ} {p q : E} (hp : 0 < ringRadius p)
    (hq : Box M s q) (hh : Hit M s (-1) q p) (j : Fin 5) : (turn^[j.val]) q ≠ p := by
  intro he
  have hproj : P M (-1) q p ≤ cos36 * R M q := by
    unfold P R
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ M.positive.le
    rw [div_le_iff₀ hp, neg_one_mul, ← he, ringRadius_iterate_turn]
    linarith only [dot_lower q j]
  have hcoef : H * cos36 = B * (1/2) := by
    have hc : H / B * cos36 = 1/2 := by
      rw [H, B, Pairs.cone_exact_ratio, cos36, add_comm (1 : ℝ) (Real.sqrt 5)]
      exact Pairs.cone_exact_halfplane_coefficient
    rw [div_mul_eq_mul_div, div_eq_iff Bpos.ne'] at hc
    rw [hc, mul_comm]
  have hc := mul_le_mul_of_nonneg_left hproj Hpos.le
  rw [← mul_assoc, hcoef] at hc
  have hi : B * (R M q ^ 2 - 1/4) < B * (1/2 * R M q) := by
    unfold Hit at hh
    linarith only [hh, hc, mul_nonneg Bpos.le (sq_nonneg (Z M s q - 1/2))]
  have hl : 0.85065 ≤ R M q := Pairs.cone_constants.1.le.trans hq.low
  exact Pairs.one_orbit_cone_impossible hl (by norm_num : (1:ℝ)/2 ≤ 0.50001)
    (lt_of_mul_lt_mul_left hi Bpos.le)

theorem dist_scaled {s : ℝ} (hs : s ^ 2 = 1) (p q : E) :
    dist p q ^ 2 / M.d ^ 2 =
      R M p ^ 2 + R M q ^ 2 - 2 * (horizontalDot p q / M.d ^ 2) +
        (Z M s p - Z M s q) ^ 2 := by
  unfold R Z
  rw [dist_horizontal, ← sub_div, ← mul_sub, div_pow, div_pow, div_pow, mul_pow, hs,
    one_mul, ← add_div, ← mul_div_assoc, ← sub_div, ← add_div]

theorem box_turn {s : ℝ} {q : E} (hq : Box M s q) (n : ℕ) : Box M s ((turn^[n]) q) := by
  refine ⟨M.iterate_turn_mem hq.mem n, ?_, ?_, ?_, ?_⟩
  · unfold R
    rw [ringRadius_iterate_turn]
    exact hq.low
  · unfold R
    rw [ringRadius_iterate_turn]
    exact hq.high
  · unfold Z
    rw [turn_iterate_third]
    exact hq.south
  · unfold Z
    rw [turn_iterate_third]
    exact hq.north

theorem short_of_scaled {p q : E} (h : dist p q ^ 2 / M.d ^ 2 < 1) :
    dist p q < M.d := by
  have hd := M.positive
  exact (sq_lt_sq₀ dist_nonneg hd.le).mp ((div_lt_one (by positivity)).mp h)

theorem aligned_close {s : ℝ} (hs : s ^ 2 = 1) {p q : E}
    (hp : Box M s p) (hq : Box M s q)
    (hdot : cos36 * ringRadius p * ringRadius q ≤ horizontalDot p q) :
    dist p q < M.d := by
  have hpl : 0.85065 ≤ R M p := Pairs.cone_constants.1.le.trans hp.low
  have hql : 0.85065 ≤ R M q := Pairs.cone_constants.1.le.trans hq.low
  have hdz : (Z M s p - Z M s q) ^ 2 ≤ 0.46 ^ 2 := by
    rw [← sq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr
    rw [abs_le]
    constructor <;> linarith only [hp.south,hp.north,hq.south,hq.north]
  have hdr : (R M p - R M q) ^ 2 ≤ 0.05 ^ 2 := by
    rw [← sq_abs]
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr
    rw [abs_le]
    constructor <;> linarith only [hpl,hql,hp.high,hq.high]
  have hb := Pairs.two_orbit_cone_pair hdz hdr hp.high.le (Bpos.le.trans hq.low)
    hq.high.le (by norm_num : (0:ℝ) ≤ 0.191) le_rfl
  have hk : 0.809 * R M p * R M q ≤ horizontalDot p q / M.d ^ 2 := by
    have hc : (0.809 : ℝ) ≤ cos36 := by linarith only [cos36_lower]
    have h₁ := mul_le_mul_of_nonneg_right hc (show 0 ≤ ringRadius p from Real.sqrt_nonneg _)
    have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ ringRadius q from Real.sqrt_nonneg _)
    unfold R
    rw [← mul_div_assoc (0.809 : ℝ) (ringRadius p) M.d, div_mul_div_comm, ← pow_two]
    exact div_le_div_of_nonneg_right (h₂.trans hdot) (sq_nonneg _)
  apply short_of_scaled M
  rw [dist_scaled M hs]
  linarith only [hk,hb]

theorem forward_close {s : ℝ} (hs : s ^ 2 = 1) {p y : E} (hp : Box M s p)
    (hy : dist y 0 = M.d) (hr : 0.981 < R M y) (hz : -0.19 < Z M s y)
    (hh : Hit M s 1 p y) : dist p y < M.d := by
  have hd := M.positive
  have hpos : 0 < ringRadius y := by
    rw [R, lt_div_iff₀ hd] at hr
    exact (by positivity : 0 < 0.981 * M.d).trans hr
  have hc := Pairs.cone_final_projection Pairs.cone_constants.1 Hpos
    Pairs.cone_constants.2.1 hr hp.low (by linarith only [hp.south] : 0 < Z M s p) hz hh
  have hdot : R M y * P M 1 p y = horizontalDot p y / M.d ^ 2 := by
    unfold R P
    rw [one_mul, div_mul_div_comm, ← pow_two, mul_div_cancel₀ _ hpos.ne']
  rw [hdot] at hc
  have ht := radial M hs y
  rw [hy, div_self (pow_ne_zero 2 hd.ne')] at ht
  apply short_of_scaled M
  rw [dist_scaled M hs]
  linarith only [hc,ht]

theorem other_nearby {s : ℝ} (hs : s ^ 2 = 1) (ho : ∀ p, M.Short p → Z M s p ≤ 0)
    (hsmall : 2 * coveringRadius M.X < ringChord * M.d)
    {p : E} (hp : Box M s p) : ∃ v, Box M s v ∧ M.Linked p v := by
  have hr : 0 < ringRadius p := by
    have hl := Bpos.trans_le hp.low
    rw [R, lt_div_iff₀ M.positive, zero_mul] at hl
    exact hl
  obtain ⟨q,hq,hi⟩ := hit_exists M hs (by norm_num : (-1:ℝ)^2 = 1) ho hsmall hr
  obtain ⟨j,hdot⟩ := exists_turn_horizontal_dot_ge q p
  have hn := opposite_hit_separate M hr hq hi j
  have hv := box_turn M hq j.val
  refine ⟨_, hv, M.linked_symm ⟨hv.mem, hp.mem, hn, aligned_close M hs hv hp ?_⟩⟩
  rw [ringRadius_iterate_turn]
  exact hdot

end Fivefold.Cone

namespace Fivefold
open Cone

/-- D2. Each side of a unit ring lies in the closed cluster at its endpoints. -/
theorem Model.dimer_ring_visible (M : Model) (h : M.Dimer) {y : E}
    (hy : y ∈ M.K) (hu : dist y 0 = M.d) :
    dist (turn y) y ≤ 2 * coveringRadius M.X := by
  by_contra! hbad
  obtain ⟨hsmall,hr,hz⟩ := M.dimer_invisible_bounds h hu hbad
  obtain ⟨s,hs,ho⟩ := orientation M h
  have hd := M.positive
  have hyR : 0.981 < R M y := by
    rw [R, lt_div_iff₀ hd]
    linarith only [hr]
  have hyZ : -0.19 < Z M s y ∧ Z M s y < 0.19 := by
    rw [← abs_lt, Z, abs_div, abs_mul, abs_of_pos hd, div_lt_iff₀ hd]
    have ha : |s| = 1 := (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs,hs,one_pow])
    rw [ha, one_mul]
    linarith only [hz]
  have hpos : 0 < ringRadius y := (by positivity : 0 < 981 / 1000 * M.d).trans hr
  obtain ⟨p,hp,hh⟩ := hit_exists M hs (by norm_num : (1:ℝ)^2 = 1) ho hsmall hpos
  obtain ⟨v,hv,hv'⟩ := other_nearby M hs ho hsmall hp
  have hne : p ≠ y := by
    intro he
    subst p
    linarith only [hp.south,hyZ.2]
  have hlink : M.Linked p y := ⟨hp.mem,hy,hne,forward_close M hs hp hu hyR hyZ.1 hh⟩
  have he := M.linked_unique h hv' hlink
  subst v
  linarith only [hv.south,hyZ.2]

/-- A recentered model frame simultaneously sees the ring center and
both cycle neighbors of the chosen vertex. -/
theorem Model.dimer_ring_neighbors (M : Model) (h : M.Dimer) {y : E}
    (hy : y ∈ M.K) (hu : dist y 0 = M.d) :
    ∃ T : E ≃ᵢ E, T y = 0 ∧ T 0 ∈ M.K ∧ T (turn y) ∈ M.K ∧ T ((turn^[4]) y) ∈ M.K := by
  have hf := M.dimer_ring_visible h hy hu
  have hb : dist ((turn^[4]) y) y ≤ 2 * coveringRadius M.X := by
    rw [← turn_isometry.dist_eq]
    change dist ((turn^[5]) y) (turn y) ≤ _
    rw [turn_iterate_five_apply, dist_comm]
    exact hf
  obtain ⟨T,ht,hm⟩ := M.recenter hy
  exact ⟨T,ht,hm 0 M.origin (by rw [dist_comm,hu]; exact M.visible),
    hm _ (M.rotate hy) hf, hm _ (M.iterate_turn_mem hy 4) hb⟩

end Fivefold
