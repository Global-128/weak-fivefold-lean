module

public import WeakFivefold.Branches
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Fivefold

noncomputable section

theorem turn_apply_zero (p : E) : turn p 0 = cos72 * p 0 - sin72 * p 1 := rfl

theorem turn_apply_one (p : E) : turn p 1 = sin72 * p 0 + cos72 * p 1 := rfl

theorem turn_apply_two (p : E) : turn p 2 = p 2 := rfl

theorem cos72_pos : 0 < cos72 := by
  unfold cos72
  have h : 1 < Real.sqrt (5 : ℝ) := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  linarith

theorem cos72_lt_one : cos72 < 1 := by
  unfold cos72
  have h : Real.sqrt (5 : ℝ) < 5 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  linarith

private theorem cos72_poly : 4 * cos72 ^ 2 + 2 * cos72 = 1 := by
  have h : (Real.sqrt (5 : ℝ)) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold cos72
  nlinarith only [h]

theorem turn_cos_sq_add_sin_sq : cos72 ^ 2 + sin72 ^ 2 = 1 := by
  have hc : cos72 ^ 2 < (1 : ℝ) ^ 2 :=
    (sq_lt_sq₀ cos72_pos.le (by norm_num)).2 cos72_lt_one
  unfold sin72
  rw [Real.sq_sqrt (by linarith)]
  ring

theorem turn_isometry : Isometry turn := by
  apply Isometry.of_dist_eq
  intro p q
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).1
  rw [dist_sq_xyz, dist_sq_xyz]
  simp only [turn_apply_zero, turn_apply_one, turn_apply_two]
  have h := congrArg (fun t : ℝ => t * ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2))
    turn_cos_sq_add_sin_sq
  nlinarith only [h]

@[simp]
theorem turn_zero : turn (0 : E) = 0 := by
  ext i
  fin_cases i <;> simp [turn_apply_zero, turn_apply_one, turn_apply_two]

/-- Twice the rotation's cosine coefficient, written in double-angle form. -/
def turnCosTwice : ℝ := 2 * cos72 ^ 2 - 1

def turnSinTwice : ℝ := 2 * cos72 * sin72

theorem turnCosTwice_eq : turnCosTwice = -cos72 - 1 / 2 := by
  unfold turnCosTwice
  linarith only [cos72_poly]

private theorem turn_twice_cos_sq_add_sin_sq :
    turnCosTwice ^ 2 + turnSinTwice ^ 2 = 1 := by
  have h : 2 * cos72 ^ 2 - 1 = cos72 ^ 2 - sin72 ^ 2 := by
    linarith only [turn_cos_sq_add_sin_sq]
  unfold turnCosTwice turnSinTwice
  rw [h]
  calc
    _ = (cos72 ^ 2 + sin72 ^ 2) ^ 2 := by ring
    _ = _ := by rw [turn_cos_sq_add_sin_sq]; norm_num

theorem turn_twice_apply_zero (p : E) :
    turn (turn p) 0 = turnCosTwice * p 0 - turnSinTwice * p 1 := by
  simp only [turn_apply_zero, turn_apply_one]
  unfold turnCosTwice turnSinTwice
  have h := congrArg (fun t : ℝ => t * p 0) turn_cos_sq_add_sin_sq
  nlinarith only [h]

theorem turn_twice_apply_one (p : E) :
    turn (turn p) 1 = turnSinTwice * p 0 + turnCosTwice * p 1 := by
  simp only [turn_apply_zero, turn_apply_one]
  unfold turnCosTwice turnSinTwice
  have h := congrArg (fun t : ℝ => t * p 1) turn_cos_sq_add_sin_sq
  nlinarith only [h]

private theorem turn_cos_four : turnCosTwice ^ 2 - turnSinTwice ^ 2 = cos72 := by
  calc
    _ = 2 * turnCosTwice ^ 2 - 1 := by linarith only [turn_twice_cos_sq_add_sin_sq]
    _ = cos72 := by rw [turnCosTwice_eq]; nlinarith only [cos72_poly]

private theorem turn_sin_four : 2 * turnCosTwice * turnSinTwice = -sin72 := by
  unfold turnSinTwice
  rw [turnCosTwice_eq]
  calc
    _ = -(4 * cos72 ^ 2 + 2 * cos72) * sin72 := by ring
    _ = _ := by rw [cos72_poly]; ring

theorem turn_four_apply_zero (p : E) :
    turn (turn (turn (turn p))) 0 = cos72 * p 0 + sin72 * p 1 := by
  rw [turn_twice_apply_zero (turn (turn p)), turn_twice_apply_zero, turn_twice_apply_one]
  calc
    _ = (turnCosTwice ^ 2 - turnSinTwice ^ 2) * p 0 -
      (2 * turnCosTwice * turnSinTwice) * p 1 := by ring
    _ = _ := by rw [turn_cos_four, turn_sin_four]; ring

theorem turn_four_apply_one (p : E) :
    turn (turn (turn (turn p))) 1 = -sin72 * p 0 + cos72 * p 1 := by
  rw [turn_twice_apply_one (turn (turn p)), turn_twice_apply_zero, turn_twice_apply_one]
  calc
    _ = (2 * turnCosTwice * turnSinTwice) * p 0 +
      (turnCosTwice ^ 2 - turnSinTwice ^ 2) * p 1 := by ring
    _ = _ := by rw [turn_cos_four, turn_sin_four]

theorem turn_iterate_five_apply (p : E) : (turn^[5]) p = p := by
  change turn (turn (turn (turn (turn p)))) = p
  ext i
  fin_cases i
  · change turn (turn (turn (turn (turn p)))) 0 = p 0
    simp only [turn_apply_zero (turn (turn (turn (turn p)))),
      turn_four_apply_zero, turn_four_apply_one]
    have h := congrArg (fun t : ℝ => t * p 0) turn_cos_sq_add_sin_sq
    nlinarith only [h]
  · change turn (turn (turn (turn (turn p)))) 1 = p 1
    simp only [turn_apply_one (turn (turn (turn (turn p)))),
      turn_four_apply_zero, turn_four_apply_one]
    have h := congrArg (fun t : ℝ => t * p 1) turn_cos_sq_add_sin_sq
    nlinarith only [h]
  · change turn (turn (turn (turn (turn p)))) 2 = p 2
    simp only [turn_apply_two]

theorem turn_iterate_five : turn^[5] = id := funext turn_iterate_five_apply

/-- The inverse rotation consists of four forward steps. -/
def turnEquiv : E ≃ᵢ E :=
  IsometryEquiv.mk' turn (turn^[4]) turn_iterate_five_apply turn_isometry

/-- The squared transverse radius of a point about the distinguished axis. -/
def ringRadiusSq (p : E) : ℝ := p 0 ^ 2 + p 1 ^ 2

def ringRadius (p : E) : ℝ := Real.sqrt (ringRadiusSq p)

def ringChord : ℝ := Real.sqrt (2 * (1 - cos72))

theorem ringChord_pos : 0 < ringChord := by
  unfold ringChord
  exact Real.sqrt_pos.2 (by linarith [cos72_lt_one])

theorem ringChord_sq : ringChord ^ 2 = 2 * (1 - cos72) :=
  Real.sq_sqrt (by linarith [cos72_lt_one])

theorem ringChord_bounds : (1175 / 1000 : ℝ) < ringChord ∧ ringChord < (1176 / 1000 : ℝ) := by
  have h5l : (2236 / 1000 : ℝ) < Real.sqrt 5 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have h5u : Real.sqrt 5 < (2237 / 1000 : ℝ) :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have h := ringChord_sq
  unfold cos72 at h
  constructor
  · apply (sq_lt_sq₀ (by norm_num) ringChord_pos.le).1
    nlinarith only [h, h5u]
  · apply (sq_lt_sq₀ ringChord_pos.le (by norm_num)).1
    nlinarith only [h, h5l]

theorem ringRadius_sq (p : E) : ringRadius p ^ 2 = ringRadiusSq p := by
  unfold ringRadius
  exact Real.sq_sqrt (by unfold ringRadiusSq; positivity)

theorem ringRadius_turn (p : E) : ringRadius (turn p) = ringRadius p := by
  unfold ringRadius
  congr 1
  unfold ringRadiusSq
  rw [turn_apply_zero, turn_apply_one]
  have h := congrArg (fun t : ℝ => t * (p 0 ^ 2 + p 1 ^ 2)) turn_cos_sq_add_sin_sq
  nlinarith only [h]

theorem ringRadius_iterate_turn (p : E) (n : ℕ) :
    ringRadius ((turn^[n]) p) = ringRadius p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ringRadius_turn, ih]

theorem turn_iterate_third (p : E) (n : ℕ) : (turn^[n]) p 2 = p 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', turn_apply_two, ih]

theorem dist_turn_sq (p : E) :
    dist (turn p) p ^ 2 = 2 * (1 - cos72) * ringRadiusSq p := by
  rw [dist_sq_xyz, turn_apply_zero, turn_apply_one, turn_apply_two]
  unfold ringRadiusSq
  have h := congrArg (fun t : ℝ => t * (p 0 ^ 2 + p 1 ^ 2)) turn_cos_sq_add_sin_sq
  nlinarith only [h]

theorem dist_turn_twice_sq (p : E) :
    dist (turn (turn p)) p ^ 2 = 2 * (1 - turnCosTwice) * ringRadiusSq p := by
  rw [dist_sq_xyz, turn_twice_apply_zero, turn_twice_apply_one,
    turn_apply_two, turn_apply_two]
  unfold ringRadiusSq
  have h := congrArg (fun t : ℝ => t * (p 0 ^ 2 + p 1 ^ 2)) turn_twice_cos_sq_add_sin_sq
  nlinarith only [h]

theorem dist_turn_eq_chord_mul_radius (p : E) :
    dist (turn p) p = ringChord * ringRadius p := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg ringChord_pos.le (Real.sqrt_nonneg _))).1
  rw [dist_turn_sq, mul_pow]
  change 2 * (1 - cos72) * ringRadiusSq p =
    Real.sqrt (2 * (1 - cos72)) ^ 2 * Real.sqrt (ringRadiusSq p) ^ 2
  have hp : 0 ≤ ringRadiusSq p := by unfold ringRadiusSq; positivity
  rw [Real.sq_sqrt (by linarith [cos72_lt_one]), Real.sq_sqrt hp]

private theorem axial_of_radius_sq_zero {p : E} (h : ringRadiusSq p = 0) : Axial p := by
  unfold ringRadiusSq at h
  constructor <;> nlinarith only [h, sq_nonneg (p 0), sq_nonneg (p 1)]

theorem axial_of_turn_fixed {p : E} (h : turn p = p) : Axial p := by
  have hzero := dist_turn_sq p
  rw [h, dist_self] at hzero
  have hc : 0 < 2 * (1 - cos72) := by linarith [cos72_lt_one]
  exact axial_of_radius_sq_zero ((mul_eq_zero.mp (by linarith only [hzero])).resolve_left
    (ne_of_gt hc))

theorem axial_of_turn_twice_fixed {p : E} (h : turn (turn p) = p) : Axial p := by
  have hzero := dist_turn_twice_sq p
  rw [h, dist_self] at hzero
  have hc : 0 < 2 * (1 - turnCosTwice) := by linarith [turnCosTwice_eq, cos72_pos]
  exact axial_of_radius_sq_zero ((mul_eq_zero.mp (by linarith only [hzero])).resolve_left
    (ne_of_gt hc))

private theorem axial_of_short_iterate_fixed {p : E} {n : ℕ}
    (hn : 0 < n) (hn' : n < 5) (h : (turn^[n]) p = p) : Axial p := by
  interval_cases n
  · exact axial_of_turn_fixed h
  · exact axial_of_turn_twice_fixed h
  · apply axial_of_turn_twice_fixed
    change (turn^[2]) p = p
    calc
      _ = (turn^[2]) ((turn^[3]) p) := by rw [h]
      _ = (turn^[5]) p := (Function.iterate_add_apply turn 2 3 p).symm
      _ = p := turn_iterate_five_apply p
  · apply axial_of_turn_fixed
    change (turn^[1]) p = p
    calc
      _ = (turn^[1]) ((turn^[4]) p) := by rw [h]
      _ = (turn^[5]) p := (Function.iterate_add_apply turn 1 4 p).symm
      _ = p := turn_iterate_five_apply p

/-- The five orbit points of an off-axis point are distinct. -/
theorem turn_orbit_injective {p : E} (hp : ¬ Axial p) :
    Function.Injective (fun i : Fin 5 => (turn^[i.val]) p) := by
  intro i j hij
  have imposs {a b : Fin 5} (hab : (a : ℕ) < b)
      (heq : (turn^[a.val]) p = (turn^[b.val]) p) : False := by
    have hn : 0 < b.val - a.val := by omega
    have hn' : b.val - a.val < 5 := by omega
    have hsum : a.val + (b.val - a.val) = b.val := by omega
    have hinj : Function.Injective (turn^[a.val]) := turn_isometry.injective.iterate _
    have heq' : (turn^[a.val]) ((turn^[b.val - a.val]) p) = (turn^[a.val]) p := by
      rw [← Function.iterate_add_apply, hsum]
      exact heq.symm
    exact hp (axial_of_short_iterate_fixed hn hn' (hinj heq'))
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact (imposs hlt hij).elim
  · exact heq
  · exact (imposs hgt hij.symm).elim

theorem Model.iterate_turn_mem (M : Model) {p : E} (hp : p ∈ M.K) (n : ℕ) :
    (turn^[n]) p ∈ M.K := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact M.rotate ih

private theorem axial_equal_radius_dist {p q : E} (hp : Axial p) (hq : Axial q)
    (hne : p ≠ q) (h : dist p 0 = dist q 0) : dist p q = 2 * dist p 0 := by
  have hcoords : p 2 ≠ q 2 := by
    intro hco
    apply hne
    ext i
    fin_cases i
    · exact hp.1.trans hq.1.symm
    · exact hp.2.trans hq.2.symm
    · exact hco
  rw [axial_norm hp, axial_norm hq] at h
  have hs : (p 2) ^ 2 = (q 2) ^ 2 := by
    have heq := congrArg (fun t : ℝ => t ^ 2) h
    simpa only [sq_abs] using heq
  have hn := (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left hcoords
  rw [axial_distance hp hq, axial_norm hp,
    show p 2 - q 2 = 2 * p 2 by linarith, abs_mul, abs_of_nonneg (by norm_num)]

private theorem turn_two_chord_lt_twice {p : E} (hna : ¬ Axial p) :
    dist (turn (turn p)) p < 2 * dist (turn p) p := by
  have hr0 : 0 ≤ ringRadiusSq p := by unfold ringRadiusSq; positivity
  have hrp : 0 < ringRadiusSq p :=
    lt_of_le_of_ne hr0 (fun h => hna (axial_of_radius_sq_zero h.symm))
  have hfactor : 2 * (1 - turnCosTwice) < 8 * (1 - cos72) := by
    unfold turnCosTwice
    have hc : 0 < 1 - cos72 := by linarith [cos72_lt_one]
    nlinarith only [sq_pos_of_pos hc]
  have hmul := mul_lt_mul_of_pos_right hfactor hrp
  apply (sq_lt_sq₀ dist_nonneg (mul_nonneg (by norm_num) dist_nonneg)).1
  rw [dist_turn_twice_sq, mul_pow, dist_turn_sq]
  nlinarith only [hmul]

/-- Both edges to consecutive orbit neighbors are visible if they are short. Recenter
at their common vertex to show that short sides would put three noncollinear points
on a single axis. -/
theorem Model.ring_side_ge (M : Model) {p : E} (hp : p ∈ M.K) (hna : ¬ Axial p) :
    M.d ≤ dist (turn p) p := by
  by_contra! hshort
  let q := turn p
  let r := (turn^[4]) p
  have hq : q ∈ M.K := M.rotate hp
  have hr : r ∈ M.K := M.iterate_turn_mem hp 4
  have htr : turn r = p := by
    change (turn^[5]) p = p
    exact turn_iterate_five_apply p
  have hdr : dist r p = dist q p := by
    rw [← turn_isometry.dist_eq r p, htr]
    exact dist_comm p q
  obtain ⟨T, hT, his⟩ := M.short_at hp
  have hqa := (his q hq hshort).2
  have hra := (his r hr (hdr.trans_lt hshort)).2
  have hn : q ≠ r := by
    intro h
    have heq : (turn^[((1 : Fin 5).val)]) p = (turn^[((4 : Fin 5).val)]) p := h
    have : (1 : Fin 5) = 4 := turn_orbit_injective hna heq
    norm_num at this
  have hdist : dist (T q) 0 = dist (T r) 0 := by
    rw [← hT, T.dist_eq, T.dist_eq, hdr]
  have hquad := axial_equal_radius_dist hqa hra (fun h => hn (T.injective h)) hdist
  rw [T.dist_eq, ← hT, T.dist_eq] at hquad
  have hdiag : dist q r = dist (turn (turn p)) p := by
    rw [← turn_isometry.dist_eq q r, htr]
  have hc := turn_two_chord_lt_twice hna
  linarith only [hquad, hdiag, hc]

/-- Every visible off-axis orbit has transverse radius at least the shortest off-axis
distance divided by the unit pentagon chord. -/
theorem Model.ring_radius_ge (M : Model) {p : E} (hp : p ∈ M.K) (hna : ¬ Axial p) :
    M.d / ringChord ≤ ringRadius p := by
  have hside := M.ring_side_ge hp hna
  rw [dist_turn_eq_chord_mul_radius, mul_comm] at hside
  exact (div_le_iff₀ ringChord_pos).2 hside

/-- The squared axial height bound for a closest off-axis ring. -/
theorem Model.unit_ring_height_sq_le (M : Model) {p : E} (hp : p ∈ M.K)
    (hna : ¬ Axial p) (hunit : dist p 0 = M.d) :
    p 2 ^ 2 ≤ M.d ^ 2 - (M.d / ringChord) ^ 2 := by
  have hs := M.ring_radius_ge hp hna
  have hd' : 0 ≤ M.d / ringChord := div_nonneg M.positive.le ringChord_pos.le
  have hr' : 0 ≤ ringRadius p := Real.sqrt_nonneg _
  have hsq := (sq_le_sq₀ hd' hr').2 hs
  have hd := dist_sq_xyz p 0
  rw [hunit] at hd
  change M.d ^ 2 = (p 0 - 0) ^ 2 + (p 1 - 0) ^ 2 + (p 2 - 0) ^ 2 at hd
  rw [ringRadius_sq] at hsq
  unfold ringRadiusSq at hsq
  nlinarith only [hsq, hd]

theorem Model.mem_radial_bound (M : Model) {p : E} (hp : p ∈ M.K) :
    dist p 0 ≤ 2 * coveringRadius M.X := by
  obtain ⟨x, hx⟩ := M.delone.nonempty
  obtain ⟨F, hF, he⟩ := M.frames x hx
  rw [← he] at hp
  obtain ⟨y, hy, rfl⟩ := hp
  rw [← hF, F.dist_eq]
  exact hy.2

theorem ringRadius_le_distance (p : E) : ringRadius p ≤ dist p 0 := by
  have hn : 0 ≤ ringRadius p := Real.sqrt_nonneg _
  apply (sq_le_sq₀ hn dist_nonneg).1
  rw [ringRadius_sq, dist_sq_xyz]
  unfold ringRadiusSq
  simp [PiLp.zero_apply, sq_nonneg]

theorem Model.unit_ring_side_visible_of_cover (M : Model) {p : E}
    (hunit : dist p 0 = M.d) (hcover : ringChord * M.d ≤ 2 * coveringRadius M.X) :
    dist (turn p) p ≤ 2 * coveringRadius M.X := by
  rw [dist_turn_eq_chord_mul_radius]
  apply le_trans _ hcover
  apply mul_le_mul_of_nonneg_left _ ringChord_pos.le
  simpa only [hunit] using ringRadius_le_distance p

end

end Fivefold

