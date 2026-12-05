module

public import WeakFivefold.ColumnRings

@[expose] public section

/-! Realization of the positive ring parameters directly from the normalized height. -/
noncomputable section
namespace Fivefold.Coordinates
open Real Fivefold.Cycle

structure Regular (R : Cycle.Ring) : Prop where
  longitude_eq : R.U = longitude R.a
  radius : R.P ^ 2 = 1 - R.U ^ 2

private theorem u_bounds : 309 / 1000 ≤ cos72 ∧ cos72 ≤ 310 / 1000 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have h' := Real.sqrt_nonneg 5
  unfold cos72
  constructor <;> nlinarith

private theorem latitude_sq {a r u P : ℝ} (hr : 0 < r) (hP : 0 < P)
    (hr2 : r^2 = 1-a^2) (hu : u = longitude a) (hP2 : P^2 = 1-u^2) :
    (a * (1-u) / (r * P))^2 * (1+u) = a^2 * (1-cos72) := by
  have e : 1-u = (1-cos72) * r^2 := by rw [hu, longitude,hr2]; ring
  rw [div_pow,div_mul_eq_mul_div]
  apply (div_eq_iff (sq_pos_of_pos (mul_pos hr hP)).ne').mpr
  rw [mul_pow r P,hP2]
  linarith only [congrArg (fun t : ℝ => a^2 * (1-u) * (1+u) * t) e]

private theorem cos_lower : 14 / 100 ≤ cos (3 * π / 8) ^ 2 := by
  have h := cos_two_mul (3 * π / 8)
  rw [show 2 * (3 * π / 8) = π - π/4 by ring, cos_pi_sub,cos_pi_div_four] at h
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  nlinarith

/-- A reverse ring may have side exactly one, so its longitude bound is closed. -/
structure Rim where
  a : ℝ
  r : ℝ
  U : ℝ
  P : ℝ
  θ : ℝ
  ha : 0 < a
  har : a < r
  hU : U ≤ 1 / 2
  hP : 0 < P
  ht : 3 * π / 8 ≤ θ ∧ θ ≤ π / 2
  unit : a ^ 2 + r ^ 2 = 1
  latitude : r * P * cos θ = a * (1 - U)
  longitude_eq : U = longitude a
  radius : P^2 = 1-U^2

def Rim.k (S : Rim) := 1 - 2*S.U

def Regular.rim {R : Cycle.Ring} (g : Regular R) : Rim :=
  ⟨R.a,R.r,R.U,R.P,R.θ,R.ha,R.har,R.hU.le,R.hP,R.ht,R.unit,R.latitude,g.longitude_eq,g.radius⟩

theorem rim_of_longitude {a : ℝ} (ha : 0 < a) (hb : longitude a ≤ 1/2) :
    ∃ S : Rim, S.a = a := by
  let u := longitude a
  have hu : u = longitude a := rfl
  have hu0 : 309 / 1000 ≤ u := longitude_lower a
  have hu1 : u ≤ 1 / 2 := hb
  have bound : a^2 ≤ 3/10 := by
    unfold longitude at hb
    nlinarith only [hb, u_bounds.1, mul_le_mul_of_nonneg_right
      (sub_le_sub_left u_bounds.2 1) (sq_nonneg a)]
  let r := √(1-a^2)
  let P := √(1-u^2)
  have h1 : 0 < 1 - a^2 := by nlinarith
  have h2 : 0 < 1 - u^2 := by nlinarith
  have hr : 0 < r := sqrt_pos.mpr h1
  have hP : 0 < P := sqrt_pos.mpr h2
  have hr2 : r^2 = 1-a^2 := Real.sq_sqrt h1.le
  have hP2 : P^2 = 1-u^2 := Real.sq_sqrt h2.le
  let c := a*(1-u)/(r*P)
  have hc : 0 < c := div_pos (mul_pos ha (by linarith)) (mul_pos hr hP)
  have he : c^2 * (1+u) = a^2 * (1-cos72) := latitude_sq hr hP hr2 hu hP2
  have hc2 : c^2 ≤ 14/100 := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < 1+u)
    rw [he]
    have ul : u = cos72 + (1-cos72)*a^2 := rfl
    linarith only [ul,hu1,u_bounds.1]
  have hc1 : c ≤ 1 := by nlinarith
  have ht : 3 * π / 8 ≤ arccos c := by
    have he : c ≤ cos (3 * π / 8) :=
      (sq_le_sq₀ hc.le (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],by linarith [pi_pos]⟩)).mp
        (hc2.trans cos_lower)
    have h := arccos_le_arccos he
    rwa [arccos_cos (by linarith [pi_pos]) (by linarith [pi_pos])] at h
  exact ⟨⟨a,r,u,P,arccos c,ha,by nlinarith,hu1,hP,⟨ht,arccos_le_pi_div_two.mpr hc.le⟩,
    by linarith,by
      rw [cos_arccos (by linarith) hc1, mul_comm]
      exact div_mul_cancel₀ _ (mul_pos hr hP).ne',hu,hP2⟩,rfl⟩

theorem ring_of_longitude {a : ℝ} (ha : 0 < a) (hb : longitude a < 1/2) :
    ∃ R : Cycle.Ring, Regular R ∧ R.a = a := by
  obtain ⟨S,he⟩ := rim_of_longitude ha hb.le
  have hη : 0 < 1-2*cos72 := by linarith [u_bounds.2]
  have hu : S.U < 1/2 := by rwa [S.longitude_eq,he]
  have hlong : 2*(1-S.U) = (1+√(1-2*cos72)^2)*S.r^2 := by
    rw [Real.sq_sqrt hη.le,S.longitude_eq,longitude]
    linarith only [congrArg (fun t : ℝ => 2*(1-cos72)*t) S.unit]
  let R : Cycle.Ring :=
    ⟨S.a,S.r,S.U,S.P,S.θ,√(1-2*cos72),S.ha,S.har,hu,S.hP,S.ht,sqrt_pos.mpr hη,
      by nlinarith [Real.sq_sqrt hη.le,cos72_pos],S.unit,hlong,S.latitude⟩
  exact ⟨R,⟨S.longitude_eq,S.radius⟩,he⟩

theorem regular_ring {a : ℝ} (ha : 0 < a) (hb : a ≤ 1 / 2) :
    ∃ R : Cycle.Ring, Regular R ∧ R.a = a := by
  apply ring_of_longitude ha
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hb 2) (sub_nonneg.mpr cos72_lt_one.le)
  unfold longitude
  linarith [u_bounds.2]

theorem Regular.sq {R : Cycle.Ring} (h : Regular R) :
    cos R.θ ^ 2 * (1+R.U) = R.a^2 * (1-cos72) := by
  have hr := R.ha.trans R.har
  have he : cos R.θ = R.a * (1-R.U) / (R.r * R.P) := by
    apply (eq_div_iff (mul_pos hr R.hP).ne').mpr
    rw [mul_comm]; exact R.latitude
  rw [he]
  exact latitude_sq hr R.hP (by linarith [R.unit]) h.longitude_eq h.radius

theorem Rim.sq (S : Rim) :
    cos S.θ ^ 2 * (1+S.U) = S.a^2 * (1-cos72) := by
  have hr := S.ha.trans S.har
  have he : cos S.θ = S.a * (1-S.U) / (S.r * S.P) := by
    apply (eq_div_iff (mul_pos hr S.hP).ne').mpr
    rw [mul_comm]; exact S.latitude
  rw [he]
  exact latitude_sq hr S.hP (by linarith [S.unit]) S.longitude_eq S.radius

theorem Regular.order {R : Cycle.Ring} (h : Regular R) (S : Rim) (ab : R.a ≤ S.a) :
    S.r ≤ R.r ∧ S.θ ≤ R.θ := by
  have hab := pow_le_pow_left₀ R.ha.le ab 2
  have hr := R.ha.trans R.har
  have hs := S.ha.trans S.har
  have hu := longitude_lower R.a
  have hv := longitude_lower S.a
  rw [← h.longitude_eq] at hu
  rw [← S.longitude_eq] at hv
  have cmp : R.U ≤ S.U := by
    rw [h.longitude_eq,S.longitude_eq,longitude,longitude]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr cos72_lt_one.le)) _
  have a : (1 - cos R.θ ^ 2) * (1+R.U) = 1+cos72 := by
    have e := h.sq
    rw [h.longitude_eq,longitude] at e ⊢
    linarith
  have b : (1 - cos S.θ ^ 2) * (1+S.U) = 1+cos72 := by
    have e := S.sq
    rw [S.longitude_eq,longitude] at e ⊢
    linarith
  have hb : 0 ≤ 1 - cos S.θ ^ 2 := by nlinarith [sin_sq_add_cos_sq S.θ]
  have hcos : cos R.θ ^ 2 ≤ cos S.θ ^ 2 := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < 1+R.U)
    linarith only [a,b,mul_le_mul_of_nonneg_left cmp hb]
  constructor
  · nlinarith [R.unit,S.unit]
  · by_contra! hlt
    have lt := Real.strictAntiOn_cos
      (show R.θ ∈ Set.Icc (0:ℝ) π from ⟨by linarith [R.ht.1,pi_pos],by linarith [R.ht.2,pi_pos]⟩)
      (show S.θ ∈ Set.Icc (0:ℝ) π from ⟨by linarith [S.ht.1,pi_pos],by linarith [S.ht.2,pi_pos]⟩) hlt
    have sn := cos_nonneg_of_mem_Icc (show S.θ ∈ Set.Icc (-(π/2)) (π/2) from
      ⟨by linarith [S.ht.1,pi_pos],S.ht.2⟩)
    exact (not_lt_of_ge hcos) ((sq_lt_sq₀ sn (sn.trans lt.le)).mpr lt)

end Fivefold.Coordinates
