module

public import WeakFivefold.EdgeBasis
public import WeakFivefold.Star

@[expose] public section

/-! A finite substitute for a crystallographic group argument. Two pairs
of points in a short word orbit suffice for the small-gap regime. -/
noncomputable section
namespace Fivefold.FiniteStar
open Real Fivefold.Coordinates

/-- Half turn interchanging the two marked dimers. -/
def jump (L c s : ℝ) (p : E) : E :=
  canon (L-p 0) (-c*p 1+s*p 2) (s*p 1+c*p 2)

theorem jump_twice {L c s : ℝ} (hc : c^2+s^2=1) (p : E) :
    jump L c s (jump L c s p) = p := by
  ext i
  fin_cases i
  · change L-(L-p 0) = p 0; ring
  · change -c*(-c*p 1+s*p 2)+s*(s*p 1+c*p 2)=p 1
    linarith only [congrArg (fun t : ℝ => t*p 1) hc]
  · change s*(-c*p 1+s*p 2)+c*(s*p 1+c*p 2)=p 2
    linarith only [congrArg (fun t : ℝ => t*p 2) hc]

def halfTurn (L c s : ℝ) (hc : c^2+s^2=1) : E ≃ᵢ E :=
  IsometryEquiv.mk' (jump L c s) (jump L c s) (jump_twice hc) (by
    apply isometry_iff_dist_eq.mpr
    intro p q
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_sq_xyz,dist_sq_xyz]
    change (L-p 0-(L-q 0))^2+(-c*p 1+s*p 2-(-c*q 1+s*q 2))^2+
      (s*p 1+c*p 2-(s*q 1+c*q 2))^2 = _
    linarith only [congrArg (fun t : ℝ => t*((p 1-q 1)^2+(p 2-q 2)^2)) hc])

def X (c : ℝ) := 2*(cos72*(1-cos72) + c*sin72^2)-1
def Y (c : ℝ) := (1-cos72)*c-cos72
def nearSq (c : ℝ) := X c ^ 2 + 2*(1+c)*sin72^2*Y c ^ 2
def farSq (c : ℝ) := (1-2*cos72)^2 + 2*(1-c)*sin72^2

private theorem bounds :
    309 / 1000 < cos72 ∧ cos72 < 310 / 1000 ∧ 90/100 < sin72^2 ∧ sin72^2 < 905/1000 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hs := Real.sqrt_nonneg 5
  have hu : 309 / 1000 < cos72 ∧ cos72 < 310 / 1000 := by
    unfold cos72
    constructor <;> nlinarith
  exact ⟨hu.1,hu.2,by nlinarith [hu.1,hu.2,turn_cos_sq_add_sin_sq],
    by nlinarith [hu.1,hu.2,turn_cos_sq_add_sin_sq]⟩

theorem far_bounds {c : ℝ} (hm : 7/10 ≤ c) (hc : c ≤ 1) :
    0 < farSq c ∧ farSq c < 69/100 := by
  obtain ⟨a,b,d,e⟩ := bounds
  unfold farSq
  have h₁ := mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg sin72)
  have h₂ := mul_le_mul (by linarith : 1-c ≤ 3/10) e.le (sq_nonneg _) (by norm_num)
  constructor <;> nlinarith

theorem near_bounds {c : ℝ} (hc : 0 ≤ c) (hm : c ≤ 7/10) :
    0 < nearSq c ∧ nearSq c < 69/100 := by
  obtain ⟨a,b,d,e⟩ := bounds
  have y : -(31/100) < Y c ∧ Y c < 31/100 := by
    unfold Y
    have := mul_le_mul (by linarith : 1-cos72 ≤ 7/10) hm hc (by norm_num)
    constructor <;> nlinarith
  have x : -(7/10) < X c ∧ X c < 71/100 := by
    unfold X
    have := mul_le_mul hm e.le (sq_nonneg _) (by norm_num)
    have hh := mul_nonneg hc (sq_nonneg sin72)
    constructor <;> nlinarith
  have fac : 0 < 2*(1+c)*sin72^2 := mul_pos (by linarith) (by linarith)
  unfold nearSq
  constructor
  · by_cases h : Y c = 0
    · have hl : 4/10 < c := by
        unfold Y at h
        nlinarith
      have xp : 0 < X c := by
        unfold X
        nlinarith [mul_lt_mul_of_pos_right hl (by linarith : 0 < sin72^2)]
      rw [h]; nlinarith
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos fac (sq_pos_of_ne_zero h))
  · have y2 : Y c ^ 2 ≤ (31/100 : ℝ)^2 := by nlinarith [y.1,y.2]
    have x2 : X c ^ 2 ≤ (71/100 : ℝ)^2 := by nlinarith [x.1,x.2]
    have up : 2*(1+c)*sin72^2 ≤ 34/10 := by
      nlinarith [mul_le_mul_of_nonneg_left e.le (by linarith : 0 ≤ 1+c)]
    rcases le_total c (4/10) with u|u
    · have x3 : X c ^ 2 ≤ (6/10 : ℝ)^2 := by
        have aux : -(6/10) < X c ∧ X c < 6/10 := by
          unfold X
          have := mul_le_mul u e.le (sq_nonneg _) (by norm_num)
          have hh := mul_nonneg hc (sq_nonneg sin72)
          constructor <;> nlinarith
        nlinarith [aux.1,aux.2]
      have up' : 2*(1+c)*sin72^2 ≤ 28/10 := by
        nlinarith [mul_le_mul_of_nonneg_left e.le (by linarith : 0 ≤ 1+c)]
      linarith only [x3,mul_le_mul up' y2 (sq_nonneg _) (by norm_num)]
    · have y3 : Y c ^ 2 ≤ (19/100 : ℝ)^2 := by
        have aux : -(19/100) < Y c ∧ Y c < 19/100 := by
          unfold Y
          have := mul_le_mul (by linarith : 1-cos72 ≤ 7/10) hm hc (by norm_num)
          constructor <;> nlinarith
        nlinarith [aux.1,aux.2]
      linarith only [x2,mul_le_mul up y3 (sq_nonneg _) (by norm_num)]

theorem far_distance {L c s : ℝ} (hc : c^2+s^2=1) :
    dist ((turn^[4]) (canon L 0 0)) (jump L c s (turn (canon L 0 0))) ^ 2 =
      L^2 * farSq c := by
  let p := canon L 0 0
  change dist (turn (turn (turn (turn p)))) (jump L c s (turn p)) ^ 2 = _
  rw [dist_sq_xyz,turn_four_apply_zero,turn_four_apply_one]
  simp [jump,canon,p,turn_apply_zero,turn_apply_one,turn_apply_two,farSq]
  linarith only [congrArg (fun t : ℝ => t * (L*sin72)^2) hc]

private theorem jump_displacement {L c s u v : ℝ} (hc : c^2+s^2=1) :
    dist (canon u v (s*L*sin72)) (jump L c s (canon u v (s*L*sin72))) ^ 2 =
      (2*u-L)^2 + 2*(1+c)*(v-(1-c)*L*sin72)^2 := by
  rw [dist_sq_xyz]
  change (u-(L-u))^2 + (v-(-c*v+s*(s*L*sin72)))^2 +
    (s*L*sin72-(s*v+c*(s*L*sin72)))^2 = _
  have he : s^2 = 1-c^2 := by linarith
  rw [show s*(s*L*sin72) = (1-c^2)*L*sin72 by rw [← he]; ring,
    show s*L*sin72-(s*v+c*(s*L*sin72)) = s*((1-c)*L*sin72-v) by ring,mul_pow s,he]
  ring

theorem near_distance {L c s : ℝ} (hc : c^2+s^2=1) :
    let p := turn (jump L c s (turn (canon L 0 0)))
    dist p (jump L c s p) ^ 2 = L^2 * nearSq c := by
  let u := L * (cos72*(1-cos72)+c*sin72^2)
  let v := L * sin72 * (1-cos72-c*cos72)
  have h : turn (jump L c s (turn (canon L 0 0))) = canon u v (s*L*sin72) := by
    ext i
    fin_cases i <;> simp [turn_apply_zero,turn_apply_one,turn_apply_two,jump,canon,u,v] <;> ring
  dsimp only
  rw [h,jump_displacement hc]
  unfold nearSq X Y u v
  ring

theorem close_centers {P : E → Prop} {L c s : ℝ} (hc : c^2+s^2=1)
    (hc0 : 0 ≤ c) (hl : 0 < L) (he : P (canon L 0 0))
    (r : ∀ p, P p → P (turn p)) (t : ∀ p, P p → P (jump L c s p)) :
    ∃ p q, P p ∧ P q ∧ p ≠ q ∧ dist p q ^ 2 < 69/100 * L^2 := by
  have aux (p q : E) (_hp : P p) (_hq : P q) (z : ℝ) (hz : 0 < z ∧ z < 69/100)
      (hd : dist p q ^ 2 = L^2*z) : p ≠ q ∧ dist p q ^ 2 < 69/100 * L^2 := by
    constructor
    · rintro rfl
      rw [dist_self] at hd
      linarith only [hd,mul_pos (sq_pos_of_pos hl) hz.1]
    · rw [hd,mul_comm (69/100:ℝ)]; exact mul_lt_mul_of_pos_left hz.2 (sq_pos_of_pos hl)
  have h₁ := r _ he
  have h₂ := t _ h₁
  rcases le_total c (7/10) with h|h
  · have hv := r _ h₂
    exact ⟨_,_,hv,t _ hv,aux _ _ hv (t _ hv) _ (near_bounds hc0 h) (near_distance hc)⟩
  · have hw : P ((turn^[4]) (canon L 0 0)) := r _ (r _ (r _ h₁))
    exact ⟨_,_,hw,h₂,aux _ _ hw h₂ _ (far_bounds h (by nlinarith [sq_nonneg s])) (far_distance hc)⟩

end Fivefold.FiniteStar
