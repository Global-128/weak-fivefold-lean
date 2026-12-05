module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace Fivefold.Icosa

noncomputable section

/-- The inradius of a regular icosahedron of edge length one. -/
def inradius : ℝ := Real.sqrt 3 * (3 + Real.sqrt 5) / 12

/-- The circumradius of a regular icosahedron of edge length one. -/
def circumradius : ℝ := Real.sqrt ((5 + Real.sqrt 5) / 8)

def cos72 : ℝ := (Real.sqrt 5 - 1) / 4

def pentagonChord : ℝ := Real.sqrt (2 * (1 - cos72))

def goldenRatio : ℝ := (1 + Real.sqrt 5) / 2

private theorem sqrt_five_lb : (2236 / 1000 : ℝ) < Real.sqrt 5 :=
  (Real.lt_sqrt (by norm_num)).2 (by norm_num)

private theorem sqrt_five_ub : Real.sqrt 5 < (2237 / 1000 : ℝ) :=
  (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)

theorem inradius_bounds : (7557 / 10000 : ℝ) < inradius ∧ inradius < 1 := by
  have hl : (1732 / 1000 : ℝ) < Real.sqrt 3 :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hu : Real.sqrt 3 < (1733 / 1000 : ℝ) :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  have h1 := mul_lt_mul_of_pos_right hl (show 0 < 3 + Real.sqrt 5 by positivity)
  have h2 := mul_lt_mul_of_pos_left
    (show 3 + (2236 / 1000 : ℝ) < 3 + Real.sqrt 5 by linarith [sqrt_five_lb])
    (show (0 : ℝ) < 1732 / 1000 by norm_num)
  have h3 := mul_lt_mul_of_pos_right hu (show 0 < 3 + Real.sqrt 5 by positivity)
  have h4 := mul_lt_mul_of_pos_left
    (show 3 + Real.sqrt 5 < 3 + (2237 / 1000 : ℝ) by linarith [sqrt_five_ub])
    (show (0 : ℝ) < 1733 / 1000 by norm_num)
  constructor <;> unfold inradius <;> linarith

theorem circumradius_sq :
    circumradius ^ 2 = (5 + Real.sqrt 5) / 8 := by
  unfold circumradius
  exact Real.sq_sqrt (by positivity)

theorem circumradius_pos : 0 < circumradius := by
  unfold circumradius
  positivity

theorem circumradius_sq_upper : circumradius ^ 2 < (905 / 1000 : ℝ) := by
  rw [circumradius_sq]
  linarith [sqrt_five_ub]

theorem circumradius_upper : circumradius < (952 / 1000 : ℝ) := by
  have hs : circumradius ^ 2 < (952 / 1000 : ℝ) ^ 2 := by
    linarith [circumradius_sq_upper]
  exact (sq_lt_sq₀ circumradius_pos.le (by norm_num)).1 hs

theorem radius_identity : circumradius ^ 2 - inradius ^ 2 = 1 / 3 := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [circumradius_sq]
  unfold inradius
  rw [div_pow, mul_pow, h3]
  nlinarith only [h5]

/-- The inverse of the relevant part of the squared support bound (B.2). -/
def F (s : ℝ) : ℝ := inradius + Real.sqrt (s ^ 2 - 1 / 3)

def centerSeparation (d : ℝ) : ℝ := F (F d)

theorem F_mono_on_ge_one {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) : F s ≤ F t := by
  have hsq : s ^ 2 ≤ t ^ 2 := (sq_le_sq₀ (by linarith) (by linarith)).2 hst
  exact add_le_add_right (Real.sqrt_le_sqrt (sub_le_sub_right hsq _)) _

theorem F_gt_self {s : ℝ} (hs : 1 ≤ s) : s < F s := by
  have hip : 0 < inradius := by linarith [inradius_bounds.1]
  have hsi : s * inradius ≥ inradius := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hs hip.le
  have hi2 : inradius ^ 2 < 1 ^ 2 :=
    (sq_lt_sq₀ hip.le (by norm_num)).2 inradius_bounds.2
  have hsip : 0 ≤ s - inradius := by linarith [inradius_bounds.2]
  have hlt : (s - inradius) ^ 2 < s ^ 2 - 1 / 3 := by
    nlinarith only [hsi, hi2, inradius_bounds.1]
  unfold F
  have := (Real.lt_sqrt hsip).2 hlt
  linarith

/-- The excess in the radial bound increases with the prescribed separation. -/
theorem F_sub_self_mono_on_ge_one {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) :
    F s - s ≤ F t - t := by
  let a := Real.sqrt (s ^ 2 - 1 / 3)
  have hsn : 0 ≤ s := by linarith
  have harg : 0 ≤ s ^ 2 - 1 / 3 := by nlinarith
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = s ^ 2 - 1 / 3 := Real.sq_sqrt harg
  have has : a ≤ s := (Real.sqrt_le_left hsn).2 (by linarith)
  have hprod : 0 ≤ (s - a) * (t - s) :=
    mul_nonneg (sub_nonneg.mpr has) (sub_nonneg.mpr hst)
  have hnonneg : 0 ≤ t - (s - a) := by linarith
  have hsq : (t - (s - a)) ^ 2 ≤ t ^ 2 - 1 / 3 := by
    nlinarith only [ha2, hprod]
  have hle := Real.le_sqrt_of_sq_le hsq
  have hab : t - (s - a) ≤ Real.sqrt (t ^ 2 - 1 / 3) := hle
  unfold F
  change inradius + a - s ≤ inradius + Real.sqrt (t ^ 2 - 1 / 3) - t
  linarith only [hab, hnonneg]

theorem centerSeparation_base : (2217 / 1000 : ℝ) < centerSeparation 1 := by
  have hroot : (8164 / 10000 : ℝ) < Real.sqrt ((1 : ℝ) ^ 2 - 1 / 3) :=
    (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hF1 : (15721 / 10000 : ℝ) < F 1 := by
    unfold F
    linarith [inradius_bounds.1]
  have hsq : (15721 / 10000 : ℝ) ^ 2 < (F 1) ^ 2 :=
    (sq_lt_sq₀ (by norm_num) (by linarith)).2 hF1
  have hroot2 : (14613 / 10000 : ℝ) < Real.sqrt ((F 1) ^ 2 - 1 / 3) :=
    (Real.lt_sqrt (by norm_num)).2 (by linarith)
  change (2217 / 1000 : ℝ) < inradius + Real.sqrt ((F 1) ^ 2 - 1 / 3)
  linarith [inradius_bounds.1]

/-- The strict rational lower bound in (B.4). -/
theorem centerSeparation_gt {d : ℝ} (hd : 1 ≤ d) :
    d + 1217 / 1000 < centerSeparation d := by
  have hF1 : 1 ≤ F 1 := (F_gt_self (le_refl (1 : ℝ))).le
  have hmono := F_mono_on_ge_one (le_refl (1 : ℝ)) hd
  have hfirst := F_sub_self_mono_on_ge_one (le_refl (1 : ℝ)) hd
  have hsecond := F_sub_self_mono_on_ge_one hF1 hmono
  have hbase : (2217 / 1000 : ℝ) < F (F 1) := centerSeparation_base
  unfold centerSeparation
  linarith only [hfirst, hsecond, hbase]

/-- Solving the squared nearest-vertex support bound for the center distance. -/
theorem F_le_of_support_bound {s t : ℝ} (hs : 1 ≤ s) (ht : 0 ≤ t)
    (h : s ^ 2 ≤ (t - inradius) ^ 2 + 1 / 3) : F s ≤ t := by
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  have harg : 0 ≤ s ^ 2 - 1 / 3 := by linarith
  have hroot : inradius < Real.sqrt (s ^ 2 - 1 / 3) :=
    (Real.lt_sqrt (by linarith [inradius_bounds.1])).2 (by
      have hr := circumradius_sq_upper
      rw [← radius_identity]
      linarith only [hs2, hr])
  have habs : Real.sqrt (s ^ 2 - 1 / 3) ≤ |t - inradius| := by
    have hsq : Real.sqrt (s ^ 2 - 1 / 3) ^ 2 ≤ |t - inradius| ^ 2 := by
      rw [Real.sq_sqrt harg, sq_abs]
      linarith
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) (abs_nonneg _)).1 hsq
  have ht' : 0 ≤ t - inradius := by
    by_contra! hneg
    rw [abs_of_neg hneg] at habs
    linarith
  rw [abs_of_nonneg ht'] at habs
  unfold F
  linarith

/-- Twice applying the nearest-vertex estimate yields the center-separation bound. -/
theorem centerSeparation_le_of_support_bound {d D : ℝ} (hd : 1 ≤ d) (hD : 0 ≤ D)
    (support : (F d) ^ 2 ≤ (D - inradius) ^ 2 + 1 / 3) :
    centerSeparation d ≤ D :=
  F_le_of_support_bound (hd.trans (F_gt_self hd).le) hD support

theorem cos72_bounds : 0 ≤ cos72 ∧ cos72 ≤ 1 / 3 := by
  unfold cos72
  constructor <;> linarith [sqrt_five_lb, sqrt_five_ub]

theorem pentagonChord_pos : 0 < pentagonChord := by
  unfold pentagonChord
  exact Real.sqrt_pos.2 (by linarith [cos72_bounds.2])

theorem pentagonChord_upper : pentagonChord < (1176 / 1000 : ℝ) := by
  unfold pentagonChord
  apply (Real.sqrt_lt (by linarith [cos72_bounds.2]) (by norm_num)).2
  unfold cos72
  nlinarith only [sqrt_five_lb]

theorem goldenRatio_upper : goldenRatio < (1619 / 1000 : ℝ) := by
  unfold goldenRatio
  linarith [sqrt_five_ub]

/-- The squared coefficient in the closest-azimuth radial center step (B.5). -/
def radialStepSq : ℝ := (1 - 2 * (Real.sqrt 5 / 5)) ^ 2 +
    (8 / 5) * (1 - (1 + Real.sqrt 5) / 4)

theorem radialStepSq_eq : radialStepSq = 3 - (6 / 5) * Real.sqrt 5 := by
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold radialStepSq
  nlinarith only [h5]

theorem radialStepSq_upper : radialStepSq < (57 / 100 : ℝ) ^ 2 := by
  rw [radialStepSq_eq]
  nlinarith only [sqrt_five_lb]

/-- The scalar estimate after two radial center rings have supplied an azimuthal match. -/
theorem near_centers_of_radial_step {s D : ℝ} (hs : 0 < s) (hD : 0 ≤ D)
    (h : D ^ 2 ≤ s ^ 2 * radialStepSq) : D < (57 / 100 : ℝ) * s := by
  have hp := mul_lt_mul_of_pos_left radialStepSq_upper (sq_pos_of_pos hs)
  have hsq : D ^ 2 < ((57 / 100 : ℝ) * s) ^ 2 := by
    rw [mul_pow]
    calc
      D ^ 2 ≤ s ^ 2 * radialStepSq := h
      _ < s ^ 2 * (57 / 100 : ℝ) ^ 2 := hp
      _ = (57 / 100 : ℝ) ^ 2 * s ^ 2 := by ring
  exact (sq_lt_sq₀ hD (by positivity)).1 hsq

/-- The radial center step contradicts separated mutually axial contacts. -/
theorem axial_radial_step_conflict {d D : ℝ} (hd : 1 ≤ d) (hD : 0 ≤ D)
    (hnear : D ^ 2 ≤ (2 * circumradius + d) ^ 2 * radialStepSq)
    (hsep : centerSeparation d ≤ D) : False := by
  have hs : 0 < 2 * circumradius + d := by linarith [circumradius_pos]
  have hsmall := near_centers_of_radial_step hs hD hnear
  have hlarge := centerSeparation_gt hd
  linarith only [hsmall, hlarge, hsep, circumradius_upper, hd]

/-- The radial center step also contradicts separated centers with a short pair step. -/
theorem short_pair_radial_step_conflict {b D : ℝ} (hb : 0 < b) (hb' : b < 1) (hD : 0 ≤ D)
    (hnear : D ^ 2 ≤ (2 * circumradius + b) ^ 2 * radialStepSq)
    (hsep : centerSeparation 1 ≤ D) : False := by
  have hs : 0 < 2 * circumradius + b := by linarith [circumradius_pos]
  have hsmall := near_centers_of_radial_step hs hD hnear
  linarith only [hsmall, hsep, centerSeparation_base, circumradius_upper, hb']

/-- The largest radial length of an external center, measured from the contact vertex. -/
def externalRadius (d : ℝ) : ℝ := Real.sqrt (d ^ 2 + d + circumradius ^ 2)

theorem externalRadius_nonneg (d : ℝ) : 0 ≤ externalRadius d := Real.sqrt_nonneg _

theorem externalRadius_sq {d : ℝ} (hd : 0 ≤ d) :
    externalRadius d ^ 2 = d ^ 2 + d + circumradius ^ 2 := by
  unfold externalRadius
  exact Real.sq_sqrt (by positivity)

theorem externalRadius_upper {d : ℝ} (hd : 1 ≤ d) :
    externalRadius d < d + 705 / 1000 := by
  have hd0 : 0 ≤ d := by linarith
  unfold externalRadius
  apply (Real.sqrt_lt (by positivity) (by linarith)).2
  nlinarith only [circumradius_sq_upper, hd]

/-- A strengthened version of the projection margin in (B.9). -/
theorem external_projection_margin {d : ℝ} (hd : 1 ≤ d) :
    2 * circumradius * externalRadius d / 3 <
      centerSeparation d ^ 2 - externalRadius d ^ 2 - circumradius ^ 2 := by
  have hc := centerSeparation_gt hd
  have hc2 : (d + 1217 / 1000) ^ 2 < centerSeparation d ^ 2 :=
    (sq_lt_sq₀ (by linarith) (by linarith)).2 hc
  have hw := externalRadius_upper hd
  have hw0 := externalRadius_nonneg d
  have hw2 : externalRadius d ^ 2 < (d + 705 / 1000) ^ 2 :=
    (sq_lt_sq₀ hw0 (by linarith)).2 hw
  have hprod := mul_le_mul (circumradius_upper.le) hw.le hw0
    (show (0 : ℝ) ≤ 952 / 1000 by norm_num)
  nlinarith only [hc2, hw2, hprod, circumradius_sq_upper, hd]

theorem inclination_gt_one_third {d length vertical : ℝ} (hd : 1 ≤ d)
    (hl : 0 ≤ length) (hlW : length ≤ externalRadius d)
    (hsep : centerSeparation d ^ 2 ≤ length ^ 2 + circumradius ^ 2 +
      2 * circumradius * length * vertical) : (1 / 3 : ℝ) < vertical := by
  by_contra! hv
  have hprod : length * vertical ≤ externalRadius d / 3 := calc
    _ ≤ length * (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left hv hl
    _ ≤ externalRadius d * (1 / 3 : ℝ) := mul_le_mul_of_nonneg_right hlW (by norm_num)
    _ = _ := by ring
  have hprod' := mul_le_mul_of_nonneg_left hprod
    (show 0 ≤ 2 * circumradius by linarith [circumradius_pos])
  have hp : length ^ 2 ≤ externalRadius d ^ 2 :=
    (sq_le_sq₀ hl (externalRadius_nonneg _)).2 hlW
  linarith only [hprod', hp, hsep, external_projection_margin hd]

private theorem transverse_lower {v h : ℝ} (hv : 1 / 3 ≤ v) (hv' : v ≤ 1)
    (hh : 0 ≤ h) (hunit : v ^ 2 + h ^ 2 = 1) :
    Real.sqrt 2 * (1 - v) ≤ h := by
  have hprod := mul_nonneg (show 0 ≤ 1 - v by linarith)
    (show 0 ≤ 3 * v - 1 by linarith)
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : (Real.sqrt 2 * (1 - v)) ^ 2 ≤ h ^ 2 := by
    rw [mul_pow, h2]
    nlinarith only [hunit, hprod]
  exact (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hv')) hh).1 hsq

private theorem bilinear_cone_bound {u a b : ℝ} (hu' : u ≤ 1 / 3)
    (ha : 1 / 3 ≤ a) (ha' : a ≤ 1) (hb : 1 / 3 ≤ b) (hb' : b ≤ 1) :
    u ≤ a * b + 2 * u * (1 - a) * (1 - b) := by
  let α := (3 * a - 1) / 2
  let β := (3 * b - 1) / 2
  have ha0 : 0 ≤ α := by dsimp [α]; linarith
  have hb0 : 0 ≤ β := by dsimp [β]; linarith
  have ha1 : 0 ≤ 1 - α := by dsimp [α]; linarith
  have hb1 : 0 ≤ 1 - β := by dsimp [β]; linarith
  have hcorner0 : 0 ≤ (1 - u) / 9 := by linarith
  have hcorner1 : 0 ≤ 1 / 3 - u := sub_nonneg.mpr hu'
  have hcorner2 : 0 ≤ 1 - u := by linarith
  have h := add_nonneg
    (add_nonneg
      (mul_nonneg (mul_nonneg ha1 hb1) hcorner0)
      (mul_nonneg (add_nonneg (mul_nonneg ha0 hb1) (mul_nonneg ha1 hb0)) hcorner1))
    (mul_nonneg (mul_nonneg ha0 hb0) hcorner2)
  calc
    u = 0 + u := by ring
    _ ≤ ((1 - α) * (1 - β) * ((1 - u) / 9) +
      (α * (1 - β) + (1 - α) * β) * (1 / 3 - u) +
      α * β * (1 - u)) + u := add_le_add_left h u
    _ = a * b + 2 * u * (1 - a) * (1 - b) := by dsimp [α, β]; ring

/-- A pair of directions above the one-third inclination cap has angular cosine at least
the horizontal azimuthal cosine lower bound, if that lower bound is at most one third. -/
theorem cone_direction_dot_lower {u a b p q : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1 / 3)
    (ha : 1 / 3 ≤ a) (ha' : a ≤ 1) (hb : 1 / 3 ≤ b) (hb' : b ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (h₁ : a ^ 2 + p ^ 2 = 1) (h₂ : b ^ 2 + q ^ 2 = 1) :
    u ≤ a * b + u * p * q := by
  have haT := transverse_lower ha ha' hp h₁
  have hbT := transverse_lower hb hb' hq h₂
  have hT := mul_le_mul haT hbT
    (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr hb')) hp
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hT' : 2 * (1 - a) * (1 - b) ≤ p * q := by
    calc
      2 * (1 - a) * (1 - b) = (Real.sqrt 2 * Real.sqrt 2) * (1 - a) * (1 - b) := by rw [h2]
      _ = (Real.sqrt 2 * (1 - a)) * (Real.sqrt 2 * (1 - b)) := by ring
      _ ≤ p * q := hT
  have hup := mul_le_mul_of_nonneg_left hT' hu
  have hpol := bilinear_cone_bound hu' ha ha' hb hb'
  nlinarith only [hup, hpol]

/-- The squared diameter bound for bounded lengths and fixed lower directional cosine. -/
theorem cone_chord_sq_le {u W a b dot : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 1 / 2)
    (ha : 0 ≤ a) (ha' : a ≤ W) (hb : 0 ≤ b) (hb' : b ≤ W)
    (hcos : u ≤ dot) :
    a ^ 2 + b ^ 2 - 2 * (a * b) * dot ≤ 2 * (1 - u) * W ^ 2 := by
  have hsqA := mul_nonneg ha (sub_nonneg.mpr ha')
  have hsqB := mul_nonneg hb (sub_nonneg.mpr hb')
  have hdot := mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr hcos)
  have hgap := mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')
  have hgap' := mul_nonneg hu hgap
  have hrest := mul_nonneg (mul_nonneg (show 0 ≤ 1 - 2 * u by linarith)
    (ha.trans ha')) (show 0 ≤ (W - a) + (W - b) by linarith)
  nlinarith only [hsqA, hsqB, hdot, hgap', hrest]

theorem external_diameter_lt_separation {d : ℝ} (hd : 1 ≤ d) (hd' : d ≤ goldenRatio) :
    pentagonChord * externalRadius d < centerSeparation d := by
  have hW := externalRadius_upper hd
  have h := mul_le_mul pentagonChord_upper.le hW.le (externalRadius_nonneg d)
    (show (0 : ℝ) ≤ 1176 / 1000 by norm_num)
  have hratio := goldenRatio_upper
  have hsep := centerSeparation_gt hd
  nlinarith only [h, hd', hratio, hsep]

/-- The closing scalar contradiction: all six centers have the required separation,
but an azimuthally matched pair of the five outer centers has too short a chord. -/
theorem external_center_pair_conflict {d l₁ l₂ v₁ v₂ h₁ h₂ dot : ℝ}
    (hd : 1 ≤ d) (hd' : d ≤ goldenRatio)
    (hl₁ : 0 ≤ l₁) (hl₁' : l₁ ≤ externalRadius d)
    (hl₂ : 0 ≤ l₂) (hl₂' : l₂ ≤ externalRadius d)
    (hv₁ : v₁ ≤ 1) (hv₂ : v₂ ≤ 1) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    (hunit₁ : v₁ ^ 2 + h₁ ^ 2 = 1) (hunit₂ : v₂ ^ 2 + h₂ ^ 2 = 1)
    (houter₁ : centerSeparation d ^ 2 ≤ l₁ ^ 2 + circumradius ^ 2 +
      2 * circumradius * l₁ * v₁)
    (houter₂ : centerSeparation d ^ 2 ≤ l₂ ^ 2 + circumradius ^ 2 +
      2 * circumradius * l₂ * v₂)
    (hazimuth : v₁ * v₂ + cos72 * h₁ * h₂ ≤ dot)
    (hpair : centerSeparation d ^ 2 ≤ l₁ ^ 2 + l₂ ^ 2 - 2 * (l₁ * l₂) * dot) :
    False := by
  have hvertical₁ := inclination_gt_one_third hd hl₁ hl₁' houter₁
  have hvertical₂ := inclination_gt_one_third hd hl₂ hl₂' houter₂
  have hcos := cone_direction_dot_lower cos72_bounds.1 cos72_bounds.2
    hvertical₁.le hv₁ hvertical₂.le hv₂ hh₁ hh₂ hunit₁ hunit₂
  have hchord := cone_chord_sq_le cos72_bounds.1 (by linarith [cos72_bounds.2])
    hl₁ hl₁' hl₂ hl₂' (hcos.trans hazimuth)
  have hk2 : pentagonChord ^ 2 = 2 * (1 - cos72) :=
    Real.sq_sqrt (by linarith [cos72_bounds.2])
  have htotal : centerSeparation d ^ 2 ≤ (pentagonChord * externalRadius d) ^ 2 := by
    rw [mul_pow, hk2]
    exact hpair.trans hchord
  have ht : 0 ≤ pentagonChord * externalRadius d :=
    mul_nonneg pentagonChord_pos.le (externalRadius_nonneg _)
  have hcenter : 0 ≤ centerSeparation d := by linarith [centerSeparation_gt hd]
  exact (not_le_of_gt (external_diameter_lt_separation hd hd'))
    ((sq_le_sq₀ hcenter ht).1 htotal)

section Geometry

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The exact vertex-radius and directional support properties used in the center estimate. -/
structure RadialSupport (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  center : E
  vertices : Set E
  radius_exact : ∀ v ∈ vertices, ‖v - center‖ = circumradius
  support : ∀ w : E, ∃ v ∈ vertices, inradius * ‖w‖ ≤ ⟪w, v - center⟫_ℝ

/-- The support-point estimate (B.2) in a real inner-product space. -/
theorem RadialSupport.exists_vertex_bound (P : RadialSupport E) (p : E) :
    ∃ v ∈ P.vertices, ‖p - v‖ ^ 2 ≤ (‖p - P.center‖ - inradius) ^ 2 + 1 / 3 := by
  obtain ⟨v, hv, hs⟩ := P.support (p - P.center)
  refine ⟨v, hv, ?_⟩
  have hsub : p - v = (p - P.center) - (v - P.center) := by abel
  rw [hsub, norm_sub_sq_real, P.radius_exact v hv]
  nlinarith only [hs, radius_identity]

/-- The bound in (B.3) obtained by two genuine applications of the support-point estimate. -/
theorem RadialSupport.center_distance_ge {P Q : RadialSupport E} {d : ℝ}
    (hd : 1 ≤ d) (hsep : ∀ p ∈ P.vertices, ∀ q ∈ Q.vertices, d ≤ ‖p - q‖) :
    centerSeparation d ≤ ‖Q.center - P.center‖ := by
  have hd0 : 0 ≤ d := by linarith
  have hvertex : ∀ p ∈ P.vertices, F d ≤ ‖p - Q.center‖ := by
    intro p hp
    obtain ⟨q, hq, hbound⟩ := Q.exists_vertex_bound p
    have hsq := (sq_le_sq₀ hd0 (norm_nonneg (p - q))).2 (hsep p hp q hq)
    exact F_le_of_support_bound hd (norm_nonneg _) (hsq.trans hbound)
  obtain ⟨p, hp, hbound⟩ := P.exists_vertex_bound Q.center
  have hp' : F d ≤ ‖Q.center - p‖ := by
    rw [norm_sub_rev]
    exact hvertex p hp
  have hF : 0 ≤ F d := by linarith [F_gt_self hd]
  exact centerSeparation_le_of_support_bound hd (norm_nonneg _)
    (((sq_le_sq₀ hF (norm_nonneg _)).2 hp').trans hbound)

/-- If two icosahedral centers satisfy the double-ring step bound, their vertex sets cannot
have cross-distance at least one. -/
theorem RadialSupport.double_ring_conflict {P Q : RadialSupport E}
    (hsep : ∀ p ∈ P.vertices, ∀ q ∈ Q.vertices, 1 ≤ ‖p - q‖)
    (hnear : ‖Q.center - P.center‖ ^ 2 ≤ (2 * circumradius) ^ 2 * radialStepSq) :
    False := by
  have hlarge := RadialSupport.center_distance_ge (le_refl (1 : ℝ)) hsep
  have hsmall := near_centers_of_radial_step (show 0 < 2 * circumradius by
    linarith [circumradius_pos]) (norm_nonneg _) hnear
  linarith only [hlarge, hsmall, centerSeparation_base, circumradius_upper]

/-- The radial estimate expanded in the real inner-product geometry of two center rings.
The last hypothesis expresses an azimuthal angle at most $36^\circ$. -/
theorem radial_ring_geom_sq {e p q : E} {s : ℝ}
    (he : ‖e‖ = 1) (hp : ⟪e, p⟫_ℝ = 0) (hq : ⟪e, q⟫_ℝ = 0)
    (hpR : ‖p‖ = (2 * Real.sqrt 5 / 5) * s)
    (hqR : ‖q‖ = (2 * Real.sqrt 5 / 5) * s)
    (hazimuth : (4 / 5) * s ^ 2 * ((1 + Real.sqrt 5) / 4) ≤ ⟪p, q⟫_ℝ) :
    ‖(((1 - 2 * (Real.sqrt 5 / 5)) * s) : ℝ) • e + (p - q)‖ ^ 2 ≤
      s ^ 2 * radialStepSq := by
  let δ : ℝ := (1 - 2 * (Real.sqrt 5 / 5)) * s
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hR2 : ((2 * Real.sqrt 5 / 5) * s) ^ 2 = (4 / 5) * s ^ 2 := calc
    _ = (4 / 25 : ℝ) * (Real.sqrt 5) ^ 2 * s ^ 2 := by ring
    _ = _ := by rw [h5]; ring
  have hperp : ⟪e, p - q⟫_ℝ = 0 := by rw [inner_sub_right, hp, hq, sub_zero]
  have hhorizontal : ‖p - q‖ ^ 2 ≤ (8 / 5) * s ^ 2 * (1 - (1 + Real.sqrt 5) / 4) := by
    rw [norm_sub_sq_real, hpR, hqR, hR2]
    linarith only [hazimuth]
  change ‖δ • e + (p - q)‖ ^ 2 ≤ s ^ 2 * radialStepSq
  rw [norm_add_sq_real, real_inner_smul_left, hperp, norm_smul, Real.norm_eq_abs, he,
    mul_one, sq_abs]
  unfold δ radialStepSq
  linarith only [hhorizontal]

/-- The closing center contradiction expressed in terms of vectors, rather than length
identities supplied by the caller. The directional data describe the two chosen outer
centers after the azimuthal matching step. -/
theorem external_center_vector_conflict {d v₁ v₂ h₁ h₂ : ℝ} {e p q : E}
    (hd : 1 ≤ d) (hd' : d ≤ goldenRatio) (he : ‖e‖ = 1)
    (hp : ‖p‖ ≤ externalRadius d) (hq : ‖q‖ ≤ externalRadius d)
    (hpv : ⟪p, e⟫_ℝ = ‖p‖ * v₁) (hqv : ⟪q, e⟫_ℝ = ‖q‖ * v₂)
    (hv₁ : v₁ ≤ 1) (hv₂ : v₂ ≤ 1) (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂)
    (hunit₁ : v₁ ^ 2 + h₁ ^ 2 = 1) (hunit₂ : v₂ ^ 2 + h₂ ^ 2 = 1)
    (houter₁ : centerSeparation d ≤ ‖p + circumradius • e‖)
    (houter₂ : centerSeparation d ≤ ‖q + circumradius • e‖)
    (hazimuth : (v₁ * v₂ + cos72 * h₁ * h₂) * (‖p‖ * ‖q‖) ≤ ⟪p, q⟫_ℝ)
    (hpair : centerSeparation d ≤ ‖p - q‖) : False := by
  have hcenter : 0 ≤ centerSeparation d := by linarith [centerSeparation_gt hd]
  have hp0 : 0 < ‖p‖ := by
    by_contra! hn
    have hz : ‖p‖ = 0 := le_antisymm hn (norm_nonneg _)
    have hzero : p = 0 := norm_eq_zero.mp hz
    rw [hzero, zero_add, norm_smul_of_nonneg circumradius_pos.le, he, mul_one] at houter₁
    linarith only [houter₁, centerSeparation_gt hd, hd, circumradius_upper]
  have hq0 : 0 < ‖q‖ := by
    by_contra! hn
    have hz : ‖q‖ = 0 := le_antisymm hn (norm_nonneg _)
    have hzero : q = 0 := norm_eq_zero.mp hz
    rw [hzero, zero_add, norm_smul_of_nonneg circumradius_pos.le, he, mul_one] at houter₂
    linarith only [houter₂, centerSeparation_gt hd, hd, circumradius_upper]
  let dot := ⟪p, q⟫_ℝ / (‖p‖ * ‖q‖)
  have haz : v₁ * v₂ + cos72 * h₁ * h₂ ≤ dot :=
    (le_div_iff₀ (mul_pos hp0 hq0)).2 hazimuth
  have hdot : (‖p‖ * ‖q‖) * dot = ⟪p, q⟫_ℝ := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ (ne_of_gt (mul_pos hp0 hq0))
  have houter₁sq := (sq_le_sq₀ hcenter (norm_nonneg _)).2 houter₁
  have houter₂sq := (sq_le_sq₀ hcenter (norm_nonneg _)).2 houter₂
  have hpairsq := (sq_le_sq₀ hcenter (norm_nonneg _)).2 hpair
  rw [norm_add_sq_real, real_inner_smul_right, hpv,
    norm_smul_of_nonneg circumradius_pos.le, he, mul_one] at houter₁sq
  rw [norm_add_sq_real, real_inner_smul_right, hqv,
    norm_smul_of_nonneg circumradius_pos.le, he, mul_one] at houter₂sq
  rw [norm_sub_sq_real, ← hdot, ← mul_assoc] at hpairsq
  exact external_center_pair_conflict hd hd' hp0.le hp hq0.le hq hv₁ hv₂ hh₁ hh₂
    hunit₁ hunit₂ (by linarith only [houter₁sq]) (by linarith only [houter₂sq]) haz
    (by linarith only [hpairsq])

end Geometry


end

end Fivefold.Icosa

