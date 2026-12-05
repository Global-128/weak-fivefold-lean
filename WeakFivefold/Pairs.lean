module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Logic.Relation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Fivefold.Pairs

open scoped InnerProductSpace

/-! D. Scalar inequalities for the cone used in the visibility argument. -/

theorem sqrt_five_enclosure : (2.23606 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2.23607 := by
  constructor
  · apply (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2.23606)).2
    norm_num
  · apply (Real.sqrt_lt (by norm_num : (0 : ℝ) ≤ 5)
      (by norm_num : (0 : ℝ) ≤ 2.23607)).2
    norm_num

theorem cone_constants :
    (0.85065 : ℝ) < Real.sqrt ((5 + Real.sqrt 5) / 10) ∧
      Real.sqrt ((5 - Real.sqrt 5) / 10) < 0.52574 ∧
      (Real.sqrt 5 - 1) / 2 < 0.61804 := by
  obtain ⟨hl, hu⟩ := sqrt_five_enclosure
  refine ⟨?_, ?_, ?_⟩
  · apply (Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 0.85065)).2
    nlinarith only [hl]
  · apply (Real.sqrt_lt (by linarith : (0 : ℝ) ≤ (5 - Real.sqrt 5) / 10)
      (by norm_num : (0 : ℝ) ≤ 0.52574)).2
    nlinarith only [hl]
  · linarith

theorem cone_quadratic {B H z ρ proj : ℝ} (hB : 0 < B) (hH : 0 ≤ H)
    (hproj : proj ≤ ρ) (hcone : B * (z ^ 2 + ρ ^ 2) < B * z + H * proj) :
    z ^ 2 - z + ρ ^ 2 - (H / B) * ρ < 0 := by
  have hm := mul_le_mul_of_nonneg_left hproj hH
  have hb : z ^ 2 - z + ρ ^ 2 < (H * ρ) / B :=
    (lt_div_iff₀ hB).2 (by linarith only [hm, hcone])
  rw [show H * ρ / B = (H / B) * ρ by ring] at hb
  linarith only [hb]

private theorem quad_rising {r x c : ℝ} (hr : r ≤ x) (hc : 0 ≤ x + r - c) :
    r ^ 2 - c * r ≤ x ^ 2 - c * x := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hr) hc]

theorem cone_cylinder_box {B c z ρ : ℝ}
    (hB : 0.85065 < B) (hc : c < 0.61804) (hρ : B ≤ ρ)
    (hcone : z ^ 2 - z + ρ ^ 2 - c * ρ < 0) :
    0.27 < z ∧ z < 0.73 ∧ ρ < 0.9 := by
  have hr0 : 0.85065 ≤ ρ := le_trans hB.le hρ
  have hrpos : 0 < ρ := by linarith only [hr0]
  have hs := mul_lt_mul_of_pos_right hc hrpos
  have hbase := quad_rising hr0 (show 0 ≤ ρ + 0.85065 - 0.61804 by linarith only [hr0])
  have hz : 0.1971 < z - z ^ 2 := by nlinarith only [hbase, hs, hcone]
  have hl : 0.27 < z := by
    by_contra! h
    have hp := mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ (0.73 : ℝ) - z by linarith only [h])
    nlinarith only [hp, hz]
  have hu : z < 0.73 := by
    by_contra! h
    have hp := mul_nonneg (show 0 ≤ z - (0.27 : ℝ) by linarith only [h])
      (sub_nonneg.mpr h)
    nlinarith only [hp, hz]
  refine ⟨hl, hu, ?_⟩
  by_contra! h
  have hlarge := quad_rising h (show 0 ≤ ρ + 0.9 - 0.61804 by linarith only [h])
  nlinarith only [hcone, hs, hlarge, sq_nonneg (z - 1 / 2)]

theorem one_orbit_cone_impossible {ρ c : ℝ}
    (hρ : 0.85065 ≤ ρ) (hc : c ≤ 0.50001) :
    ¬ ρ ^ 2 - 1 / 4 < c * ρ := by
  have hprod := mul_le_mul_of_nonneg_right hc (show 0 ≤ ρ by linarith only [hρ])
  have hbase := quad_rising hρ (show 0 ≤ ρ + 0.85065 - 0.50001 by linarith only [hρ])
  intro h
  nlinarith only [hprod, hbase, h]

theorem two_orbit_cone_pair {dz dr r₁ r₂ q : ℝ}
    (hdz : dz ^ 2 ≤ 0.46 ^ 2) (hdr : dr ^ 2 ≤ 0.05 ^ 2)
    (hu₁ : r₁ ≤ 0.9) (hr₂ : 0 ≤ r₂) (hu₂ : r₂ ≤ 0.9)
    (hq : 0 ≤ q) (hqu : q ≤ 0.191) :
    dz ^ 2 + dr ^ 2 + 2 * r₁ * r₂ * q < 1 := by
  have hp : r₁ * r₂ ≤ 0.9 * 0.9 := mul_le_mul hu₁ hu₂ hr₂ (by norm_num)
  have hprod := mul_le_mul hp hqu hq (show (0 : ℝ) ≤ 0.9 * 0.9 by norm_num)
  nlinarith only [hdz, hdr, hprod]

theorem cone_final_projection {B H r ρ z s proj : ℝ}
    (hB : 0.85065 < B) (hH : 0 < H) (hHu : H < 0.52574)
    (hr : 0.981 < r) (hρ : B ≤ ρ) (hz : 0 < z) (hs : -0.19 < s)
    (hcone : B * (ρ ^ 2 + z ^ 2) < B * z + H * proj) :
    0 < r * proj + s * z - (ρ ^ 2 + z ^ 2) / 2 := by
  have hrpos : 0 < r := by linarith only [hr]
  have hρ0 : (0.85065 : ℝ) ≤ ρ := le_trans hB.le hρ
  have hρsq : (0.85065 : ℝ) ^ 2 ≤ ρ ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hρ0)
      (show 0 ≤ ρ + 0.85065 by linarith only [hρ0])]
  have hMz : 0 < ρ ^ 2 + z ^ 2 - z := by
    nlinarith only [hρsq, sq_nonneg (z - 1 / 2)]
  have hRB : (1.58 : ℝ) * H < r * B := by
    have hw := mul_lt_mul_of_pos_left hB hrpos
    have hs₁ := mul_lt_mul_of_pos_right hr (show (0 : ℝ) < 0.85065 by norm_num)
    have hs₂ := mul_lt_mul_of_pos_left hHu (show (0 : ℝ) < 1.58 by norm_num)
    linarith only [hw, hs₁, hs₂]
  have hc : B * (ρ ^ 2 + z ^ 2 - z) < H * proj := by
    linarith only [hcone]
  have hproduct : H * ((1.58 : ℝ) * (ρ ^ 2 + z ^ 2 - z)) < H * (r * proj) :=
    calc
      _ = (1.58 * H) * (ρ ^ 2 + z ^ 2 - z) := by ring
      _ < (r * B) * (ρ ^ 2 + z ^ 2 - z) := mul_lt_mul_of_pos_right hRB hMz
      _ = r * (B * (ρ ^ 2 + z ^ 2 - z)) := by ring
      _ < r * (H * proj) := mul_lt_mul_of_pos_left hc hrpos
      _ = _ := by ring
  have hp : (1.58 : ℝ) * (ρ ^ 2 + z ^ 2 - z) < r * proj := by
    by_contra! h
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left h hH.le)) hproduct
  have hsz := mul_lt_mul_of_pos_right hs hz
  have hquad : 0 < 1.08 * (ρ ^ 2 + z ^ 2) - 1.77 * z := by
    nlinarith only [hρsq, sq_nonneg (z - (59 : ℝ) / 72)]
  linarith only [hp, hsz, hquad]

/-! E. Midpoint separation and the two-step collision certificate. -/

section InnerProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem opposite_sq_sum (e a : V) :
    ‖e + a‖ ^ 2 + ‖e - a‖ ^ 2 = 2 * ‖e‖ ^ 2 + 2 * ‖a‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

theorem dimer_four_cross_sq_sum (e a b : V) :
    ‖e + a + b‖ ^ 2 + ‖e + a - b‖ ^ 2 +
      ‖e - a + b‖ ^ 2 + ‖e - a - b‖ ^ 2 =
        4 * ‖e‖ ^ 2 + 4 * ‖a‖ ^ 2 + 4 * ‖b‖ ^ 2 := by
  linarith only [opposite_sq_sum (e + a) b, opposite_sq_sum (e - a) b,
    opposite_sq_sum e a]

theorem dimer_midpoint_sq_separation (e a b : V) {h d : ℝ}
    (ha : ‖a‖ ^ 2 = h ^ 2 / 4) (hb : ‖b‖ ^ 2 = h ^ 2 / 4)
    (h₁ : d ^ 2 ≤ ‖e + a + b‖ ^ 2) (h₂ : d ^ 2 ≤ ‖e + a - b‖ ^ 2)
    (h₃ : d ^ 2 ≤ ‖e - a + b‖ ^ 2) (h₄ : d ^ 2 ≤ ‖e - a - b‖ ^ 2) :
    d ^ 2 - h ^ 2 / 2 ≤ ‖e‖ ^ 2 := by
  linarith only [ha, hb, h₁, h₂, h₃, h₄, dimer_four_cross_sq_sum e a b]

theorem dimer_midpoint_sq_exact (e a b : V) {h d : ℝ}
    (ha : ‖a‖ ^ 2 = h ^ 2 / 4) (hb : ‖b‖ ^ 2 = h ^ 2 / 4)
    (h₁ : ‖e + a + b‖ ^ 2 = d ^ 2) (h₂ : ‖e + a - b‖ ^ 2 = d ^ 2)
    (h₃ : ‖e - a + b‖ ^ 2 = d ^ 2) (h₄ : ‖e - a - b‖ ^ 2 = d ^ 2) :
    ‖e‖ ^ 2 = d ^ 2 - h ^ 2 / 2 := by
  linarith only [ha, hb, h₁, h₂, h₃, h₄, dimer_four_cross_sq_sum e a b]

theorem rotated_chord_sq (v v' : V) {r c : ℝ}
    (hv : ‖v‖ ^ 2 = r ^ 2) (hv' : ‖v'‖ ^ 2 = r ^ 2)
    (hc : ⟪v, v'⟫_ℝ = c * r ^ 2) :
    ‖v - v'‖ ^ 2 = 2 * (1 - c) * r ^ 2 := by
  rw [norm_sub_sq_real, hv, hv', hc]
  ring

theorem midpoint_star_chord_bound {rad k c : ℝ} (hRad : 0 < rad) (hk : 0 < k)
    (hku : k ≤ 1.176) (hc : 0.309 ≤ c) (hcu : c < 1) :
    0 < k * (1 - c) * rad ∧ k * (1 - c) * rad < rad := by
  have hsub : 0 < 1 - c := sub_pos.mpr hcu
  refine ⟨mul_pos (mul_pos hk hsub) hRad, ?_⟩
  have hp := mul_le_mul hku (show 1 - c ≤ (0.691 : ℝ) by linarith only [hc])
    hsub.le (show (0 : ℝ) ≤ 1.176 by norm_num)
  have htop : k * (1 - c) < 1 := by linarith only [hp]
  simpa only [one_mul] using mul_lt_mul_of_pos_right htop hRad

theorem midpoint_star_chord_conflict {rad k c d : ℝ} (hRad : 0 < rad) (hk : 0 < k)
    (hku : k ≤ 1.176) (hc : 0.309 ≤ c) (hcu : c < 1)
    (hd : d = k * (1 - c) * rad) (hsep : rad ^ 2 ≤ d ^ 2) : False := by
  obtain ⟨hd0, hdu⟩ := midpoint_star_chord_bound hRad hk hku hc hcu
  rw [← hd] at hd0 hdu
  exact (not_lt_of_ge hsep) ((sq_lt_sq₀ hd0.le hRad.le).2 hdu)

theorem reciprocity_cross_ring_bound :
    (1 - 2 / Real.sqrt 5) ^ 2 + (8 / 5) * (1 - (1 + Real.sqrt 5) / 4) <
      (0.57 : ℝ) ^ 2 ∧ (0.57 : ℝ) < 2 / Real.sqrt 5 := by
  obtain ⟨hl, hu⟩ := sqrt_five_enclosure
  have hg : 0 < Real.sqrt (5 : ℝ) := by linarith only [hl]
  have hlo : (0.8944 : ℝ) < 2 / Real.sqrt 5 :=
    (lt_div_iff₀ hg).2 (by linarith only [hu])
  have hhi : 2 / Real.sqrt 5 < (0.8945 : ℝ) :=
    (div_lt_iff₀ hg).2 (by linarith only [hl])
  have hs : (1 - 2 / Real.sqrt 5) ^ 2 < (0.1056 : ℝ) ^ 2 := by
    apply (sq_lt_sq₀ (by linarith only [hhi]) (by norm_num)).2
    linarith only [hlo]
  constructor <;> linarith only [hl, hs, hlo]

theorem cone_unit_pair_sq_lt_one (p y : V) {B H r ρ z s proj : ℝ}
    (hB : 0.85065 < B) (hH : 0 < H) (hHu : H < 0.52574)
    (hr : 0.981 < r) (hρ : B ≤ ρ) (hz : 0 < z) (hs : -0.19 < s)
    (hcone : B * (ρ ^ 2 + z ^ 2) < B * z + H * proj)
    (hp : ‖p‖ ^ 2 = ρ ^ 2 + z ^ 2) (hy : ‖y‖ ^ 2 = 1)
    (hDot : ⟪p, y⟫_ℝ = r * proj + s * z) :
    ‖p - y‖ ^ 2 < 1 := by
  have hc := cone_final_projection hB hH hHu hr hρ hz hs hcone
  rw [norm_sub_sq_real, hp, hy, hDot]
  linarith only [hc]

/-! F. Matching roots, axis geometry and preservation along graph paths. -/

theorem match_scalar_factor {h t w s : ℝ}
    (hsq : s ^ 2 = (h - 2 * t) ^ 2 + 2 * w)
    (hproj : t ^ 2 * s ^ 2 = (w - t * (h - 2 * t)) ^ 2) :
    w = 0 ∨ w = 2 * t * (h - t) := by
  rw [hsq] at hproj
  have hf : w * (w - 2 * t * (h - t)) = 0 := by
    nlinarith only [hproj]
  rcases mul_eq_zero.mp hf with hw | hw
  · exact Or.inl hw
  · exact Or.inr (sub_eq_zero.mp hw)

private theorem eq_of_nonneg_of_sq_eq {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hsq : a ^ 2 = b ^ 2) : a = b := by
  have hp : (a - b) * (a + b) = 0 := by nlinarith only [hsq]
  rcases mul_eq_zero.mp hp with h | h
  · exact sub_eq_zero.mp h
  · linarith only [ha, hb, h]

theorem cone_exact_ratio :
    Real.sqrt ((5 - Real.sqrt 5) / 10) / Real.sqrt ((5 + Real.sqrt 5) / 10) =
      (Real.sqrt 5 - 1) / 2 := by
  have hg : Real.sqrt (5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hg₃ := congrArg (fun x : ℝ => Real.sqrt 5 * x) hg
  obtain ⟨hlo, hhi⟩ := sqrt_five_enclosure
  have hB0 : 0 < (5 + Real.sqrt 5) / 10 := by linarith only [hlo]
  have hH0 : 0 ≤ (5 - Real.sqrt 5) / 10 := by linarith only [hhi]
  have hB := Real.sq_sqrt hB0.le
  have hH := Real.sq_sqrt hH0
  apply (div_eq_iff (ne_of_gt (Real.sqrt_pos.2 hB0))).2
  apply eq_of_nonneg_of_sq_eq (Real.sqrt_nonneg _)
    (mul_nonneg (by linarith only [hlo]) (Real.sqrt_nonneg _))
  rw [mul_pow, hB, hH]
  nlinarith only [hg, hg₃]

theorem cone_exact_halfplane_coefficient :
    (Real.sqrt 5 - 1) / 2 * ((Real.sqrt 5 + 1) / 4) = 1 / 2 := by
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

theorem cone_cylinder_box_exact {z ρ proj : ℝ}
    (hρ : Real.sqrt ((5 + Real.sqrt 5) / 10) ≤ ρ) (hproj : proj ≤ ρ)
    (hcone : Real.sqrt ((5 + Real.sqrt 5) / 10) * (z ^ 2 + ρ ^ 2) <
      Real.sqrt ((5 + Real.sqrt 5) / 10) * z +
        Real.sqrt ((5 - Real.sqrt 5) / 10) * proj) :
    0.27 < z ∧ z < 0.73 ∧ ρ < 0.9 := by
  obtain ⟨hB, _, hj⟩ := cone_constants
  have hquad := cone_quadratic (show 0 < Real.sqrt ((5 + Real.sqrt 5) / 10) by
    linarith only [hB]) (Real.sqrt_nonneg _) hproj hcone
  rw [cone_exact_ratio] at hquad
  exact cone_cylinder_box hB hj hρ hquad

theorem nonnegative_height_match {h t w s : ℝ}
    (hh : 0 < h) (ht : 0 ≤ t) (hΔ : 0 < h - 2 * t) (hs : h ≤ s)
    (hsq : s ^ 2 = (h - 2 * t) ^ 2 + 2 * w)
    (hproj : t ^ 2 * s ^ 2 = (w - t * (h - 2 * t)) ^ 2) :
    s = h ∧ w = 2 * t * (h - t) := by
  have hs0 : 0 ≤ s := le_trans hh.le hs
  have hw : w = 2 * t * (h - t) := by
    rcases match_scalar_factor hsq hproj with hzero | hx
    · have hx : s = h - 2 * t := eq_of_nonneg_of_sq_eq hs0 hΔ.le
        (by simpa only [hzero, mul_zero, add_zero] using hsq)
      have ht0 : t = 0 := by linarith only [ht, hs, hx]
      simp only [ht0, mul_zero, zero_mul, hzero]
    · exact hx
  refine ⟨eq_of_nonneg_of_sq_eq hs0 hh.le ?_, hw⟩
  rw [hw] at hsq
  nlinarith only [hsq]

theorem negative_height_match {h t w s : ℝ}
    (hh : 0 < h) (ht : t < 0) (hw0 : 0 ≤ w) (hs0 : 0 ≤ s)
    (hsq : s ^ 2 = (h - 2 * t) ^ 2 + 2 * w)
    (hproj : t ^ 2 * s ^ 2 = (w - t * (h - 2 * t)) ^ 2) :
    w = 0 ∧ s = h - 2 * t ∧ h < s := by
  have hΔ : 0 < h - 2 * t := by linarith only [hh, ht]
  have hw : w = 0 := by
    rcases match_scalar_factor hsq hproj with hw | hw
    · exact hw
    · have hneg := mul_neg_of_neg_of_pos ht (show 0 < h - t by linarith only [hh, ht])
      exfalso
      nlinarith only [hneg, hw, hw0]
  have hs : s = h - 2 * t := eq_of_nonneg_of_sq_eq hs0 hΔ.le
    (by simpa only [hw, mul_zero, add_zero] using hsq)
  exact ⟨hw, hs, by linarith only [ht, hs]⟩

theorem ring_match_vector_identities (u p q : V) {h t r : ℝ}
    (hu : ‖u‖ ^ 2 = 1) (hp : ‖p‖ ^ 2 = r ^ 2) (hq : ‖q‖ ^ 2 = r ^ 2)
    (hpu : ⟪p, u⟫_ℝ = 0) (hqu : ⟪q, u⟫_ℝ = 0) :
    let delta := h - 2 * t
    let w := r ^ 2 - ⟪p, q⟫_ℝ
    let pq := (q - p) + delta • u
    ‖pq‖ ^ 2 = delta ^ 2 + 2 * w ∧
      ⟪-p - t • u, pq⟫_ℝ = w - t * delta := by
  dsimp only
  have hsqp : ⟪p, p⟫_ℝ = r ^ 2 := by rw [real_inner_self_eq_norm_sq, hp]
  have hsqu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu]
  have hup : ⟪u, p⟫_ℝ = 0 := by rwa [real_inner_comm p u]
  have huq : ⟪u, q⟫_ℝ = 0 := by rwa [real_inner_comm q u]
  have hperp : ⟪q - p, (h - 2 * t) • u⟫_ℝ = 0 := by
    rw [real_inner_smul_right, inner_sub_left, hpu, hqu, sub_zero, mul_zero]
  constructor
  · rw [norm_add_sq_real, norm_sub_sq_real, real_inner_comm p q, hperp,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hu, hp, hq]
    ring
  · simp only [inner_add_right, inner_sub_left, inner_sub_right, inner_neg_left,
      real_inner_smul_left, real_inner_smul_right, hsqp, hsqu, hpu, hup, huq]
    ring

theorem geometric_match_nonnegative (u p q : V) {h t r : ℝ}
    (hu : ‖u‖ ^ 2 = 1) (hp : ‖p‖ ^ 2 = r ^ 2) (hq : ‖q‖ ^ 2 = r ^ 2)
    (hpu : ⟪p, u⟫_ℝ = 0) (hqu : ⟪q, u⟫_ℝ = 0)
    (hh : 0 < h) (ht : 0 ≤ t) (hΔ : 0 < h - 2 * t)
    (hMin : h ≤ ‖(q - p) + (h - 2 * t) • u‖)
    (hHeight : |⟪-p - t • u, (q - p) + (h - 2 * t) • u⟫_ℝ| =
      |t| * ‖(q - p) + (h - 2 * t) • u‖) :
    ‖(q - p) + (h - 2 * t) • u‖ = h ∧
      r ^ 2 - ⟪p, q⟫_ℝ = 2 * t * (h - t) := by
  obtain ⟨hNorm, hDot⟩ := ring_match_vector_identities u p q (h := h) (t := t)
    hu hp hq hpu hqu
  have hSqHeight := congrArg (fun a : ℝ => a ^ 2) hHeight
  simp only [hDot, mul_pow, sq_abs] at hSqHeight
  exact nonnegative_height_match hh ht hΔ hMin hNorm hSqHeight.symm

theorem geometric_match_negative (u p q : V) {h t r : ℝ}
    (hu : ‖u‖ ^ 2 = 1) (hp : ‖p‖ ^ 2 = r ^ 2) (hq : ‖q‖ ^ 2 = r ^ 2)
    (hpu : ⟪p, u⟫_ℝ = 0) (hqu : ⟪q, u⟫_ℝ = 0)
    (hh : 0 < h) (ht : t < 0)
    (hHeight : |⟪-p - t • u, (q - p) + (h - 2 * t) • u⟫_ℝ| =
      |t| * ‖(q - p) + (h - 2 * t) • u‖) :
    r ^ 2 - ⟪p, q⟫_ℝ = 0 ∧ ‖(q - p) + (h - 2 * t) • u‖ = h - 2 * t ∧
      h < ‖(q - p) + (h - 2 * t) • u‖ := by
  obtain ⟨hNorm, hDot⟩ := ring_match_vector_identities u p q (h := h) (t := t)
    hu hp hq hpu hqu
  have hW : 0 ≤ r ^ 2 - ⟪p, q⟫_ℝ := by
    have hn := sq_nonneg ‖p - q‖
    rw [norm_sub_sq_real, hp, hq] at hn
    linarith only [hn]
  have hSqHeight := congrArg (fun a : ℝ => a ^ 2) hHeight
  simp only [hDot, mul_pow, sq_abs] at hSqHeight
  exact negative_height_match hh ht hW (norm_nonneg _) hNorm hSqHeight.symm

theorem dimer_axis_geometry (e u v : V) {h t : ℝ} (hh : 0 < h)
    (hu : ‖u‖ ^ 2 = 1) (hv : ‖v‖ ^ 2 = 1)
    (hx : ⟪e + (h / 2) • (u - v), u⟫_ℝ = t)
    (hy : ⟪-e + (h / 2) • (u - v), u⟫_ℝ = t)
    (hp : ⟪-e + (h / 2) • (v - u), v⟫_ℝ = t)
    (hq : ⟪e + (h / 2) • (v - u), v⟫_ℝ = t)
    (hunit : ‖e + (h / 2) • (u - v)‖ ^ 2 = 1) :
    ⟪e, u⟫_ℝ = 0 ∧ ⟪e, v⟫_ℝ = 0 ∧
      ⟪u, v⟫_ℝ = 1 - 2 * t / h ∧ ‖e‖ ^ 2 = 1 - h * t := by
  simp only [inner_add_left, inner_neg_left, real_inner_smul_left, inner_sub_left,
    real_inner_self_eq_norm_sq, hu, hv] at hx hy hp hq
  rw [real_inner_comm u v] at hx hy
  have heu : ⟪e, u⟫_ℝ = 0 := by linarith only [hx, hy]
  have hev : ⟪e, v⟫_ℝ = 0 := by linarith only [hp, hq]
  have huvProd : h * ⟪u, v⟫_ℝ = h - 2 * t := by nlinarith only [hx, hy]
  have huv : ⟪u, v⟫_ℝ = 1 - 2 * t / h := by
    have hxdiv : ⟪u, v⟫_ℝ = (h - 2 * t) / h :=
      (eq_div_iff (ne_of_gt hh)).2 (by linarith only [huvProd])
    rw [hxdiv, sub_div, div_self (ne_of_gt hh)]
  have heuv : ⟪e, (h / 2) • (u - v)⟫_ℝ = 0 := by
    rw [real_inner_smul_right, inner_sub_right, heu, hev, sub_zero, mul_zero]
  rw [norm_add_sq_real, heuv, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    norm_sub_sq_real, hu, hv] at hunit
  have hunit' := congrArg (fun a : ℝ => h * a) huvProd
  exact ⟨heu, hev, huv, by nlinarith only [hunit, hunit']⟩

theorem distinct_perpendicular_axes_disjoint (m n u v : V) (hmn : m ≠ n)
    (hu : ⟪u, n - m⟫_ℝ = 0) (hv : ⟪v, n - m⟫_ℝ = 0) :
    ¬ ∃ a b : ℝ, m + a • u = n + b • v := by
  intro ⟨a, b, hab⟩
  have hi := congrArg (fun p : V => ⟪p, n - m⟫_ℝ) hab
  simp only [inner_add_left, real_inner_smul_left, hu, hv, mul_zero, add_zero] at hi
  have hn : ‖n - m‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, hi, sub_self]
  have hz : ‖n - m‖ = 0 := by
    exact eq_of_nonneg_of_sq_eq (norm_nonneg _) (by norm_num) (by simpa using hn)
  exact hmn (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

end InnerProduct

/-- Scalar triple product in Cartesian coordinates. -/
def orientedVolume (u e v : Fin 3 → ℝ) : ℝ :=
  u 0 * (e 1 * v 2 - e 2 * v 1) -
    u 1 * (e 0 * v 2 - e 2 * v 0) +
    u 2 * (e 0 * v 1 - e 1 * v 0)

theorem orientedVolume_relabel (u e v : Fin 3 → ℝ) :
    orientedVolume (-u) e (-v) = orientedVolume u e v := by
  simp only [orientedVolume, Pi.neg_apply]
  ring

theorem orientedVolume_reverse_edge (u e v : Fin 3 → ℝ) :
    orientedVolume v (-e) u = orientedVolume u e v := by
  simp only [orientedVolume, Pi.neg_apply]
  ring

theorem same_signed_axis_coordinates {c₁ c₂ s₁ s₂ : ℝ} (hc : c₁ = c₂)
    (h₁ : c₁ ^ 2 + s₁ ^ 2 = 1) (h₂ : c₂ ^ 2 + s₂ ^ 2 = 1)
    (hSign : 0 < s₁ * s₂) : s₁ = s₂ := by
  rw [hc] at h₁
  have hfactor : (s₁ - s₂) * (s₁ + s₂) = 0 := by nlinarith only [h₁, h₂]
  rcases mul_eq_zero.mp hfactor with he | he
  · exact sub_eq_zero.mp he
  · have hs : s₁ = -s₂ := by linarith only [he]
    rw [hs] at hSign
    nlinarith only [hSign, sq_nonneg s₂]

theorem star_mark_constant_on_paths {Vertex Mark : Type*}
    {adj : Vertex → Vertex → Prop} (mark : Vertex → Mark)
    (edgeMark : Vertex → Vertex → Mark)
    (hLocal : ∀ {a b}, adj a b → edgeMark a b = mark a)
    (hSymm : ∀ {a b}, adj a b → edgeMark a b = edgeMark b a)
    (hAdj : ∀ {a b}, adj a b → adj b a) {a b : Vertex}
    (hpath : Relation.ReflTransGen adj a b) :
    mark a = mark b := by
  induction hpath with
  | refl => rfl
  | tail _ hEdge ih =>
    exact ih.trans ((hLocal hEdge).symm.trans ((hSymm hEdge).trans (hLocal (hAdj hEdge))))

theorem star_extension_along_paths {Vertex : Type*} {adj : Vertex → Vertex → Prop}
    {preserved : Vertex → Prop} {a b : Vertex}
    (hRoot : preserved a) (hStep : ∀ {v w}, adj v w → preserved v → preserved w)
    (hPath : Relation.ReflTransGen adj a b) : preserved b := by
  induction hPath with
  | refl => exact hRoot
  | tail _ hEdge ih => exact hStep hEdge ih

end Fivefold.Pairs
