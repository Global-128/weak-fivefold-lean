module

public import WeakFivefold.RingParameters

@[expose] public section

/-! Two explicit orthogonal changes of coordinates for an oriented edge. -/
noncomputable section
namespace Fivefold.Coordinates
open Real Fivefold.Cycle

def canon (u v w : ℝ) : E := WithLp.toLp 2 ![u,v,w]

def plane (c s t : ℝ) (p : E) : E :=
  canon (c * p 0 + s * p 1) (s * p 0 - c * p 1) (t * p 2)

def planeIso (c s t : ℝ) (hc : c^2+s^2=1) (ht : t^2=1) : E ≃ᵢ E :=
  IsometryEquiv.mk' (plane c s t) (plane c s t) (by
    intro p
    ext i
    fin_cases i
    · change c*(c*p 0+s*p 1) + s*(s*p 0-c*p 1) = p 0
      linarith only [congrArg (fun u : ℝ => u*p 0) hc]
    · change s*(c*p 0+s*p 1) - c*(s*p 0-c*p 1) = p 1
      linarith only [congrArg (fun u : ℝ => u*p 1) hc]
    · change t*(t*p 2)=p 2
      linarith only [congrArg (fun u : ℝ => u*p 2) ht]) (by
    apply isometry_iff_dist_eq.mpr
    intro p q
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_sq_xyz,dist_sq_xyz]
    change (c*p 0+s*p 1-(c*q 0+s*q 1))^2+(s*p 0-c*p 1-(s*q 0-c*q 1))^2+
      (t*p 2-t*q 2)^2 = _
    linarith only [congrArg (fun u : ℝ => u*((p 0-q 0)^2+(p 1-q 1)^2)) hc,
      congrArg (fun u : ℝ => u*(p 2-q 2)^2) ht])

private def tilt (a r t : ℝ) (p : E) : E :=
  canon (r*p 2-a*p 0) (t*p 1) (r*p 0+a*p 2)

private def tiltIso (a r t : ℝ) (hc : a^2+r^2=1) (ht : t^2=1) : E ≃ᵢ E :=
  IsometryEquiv.mk' (tilt a r t) (tilt a r t) (by
    intro p
    ext i
    fin_cases i
    · change r*(r*p 0+a*p 2)-a*(r*p 2-a*p 0)=p 0
      linarith only [congrArg (fun u : ℝ => u*p 0) hc]
    · change t*(t*p 1)=p 1
      linarith only [congrArg (fun u : ℝ => u*p 1) ht]
    · change r*(r*p 2-a*p 0)+a*(r*p 0+a*p 2)=p 2
      linarith only [congrArg (fun u : ℝ => u*p 2) hc]) (by
    apply isometry_iff_dist_eq.mpr
    intro p q
    apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
    rw [dist_sq_xyz,dist_sq_xyz]
    change (r*p 2-a*p 0-(r*q 2-a*q 0))^2+(t*p 1-t*q 1)^2+
      (r*p 0+a*p 2-(r*q 0+a*q 2))^2 = _
    linarith only [congrArg (fun u : ℝ => u*((p 0-q 0)^2+(p 2-q 2)^2)) hc,
      congrArg (fun u : ℝ => u*(p 1-q 1)^2) ht])

variable {M : Model} {R S : Cycle.Ring} {x y : E}

theorem AxisFrame.scale_height (A : AxisFrame M x) (z : E) :
    M.d * A.height z = A.sign * A.F z 2 := by
  unfold height
  rw [mul_div_cancel₀ _ M.positive.ne']

theorem oriented_axis {F : E ≃ᵢ E} (hf : F x = 0)
    (hk : F '' cluster M.X (coveringRadius M.X) x = M.K) {a : ℝ}
    (ha : |F y 2| = M.d * a) :
    ∃ A : AxisFrame M x, A.F = F ∧ A.height y = a := by
  let s : ℝ := if F y 2 < 0 then -1 else 1
  have hs : s^2 = 1 := by unfold s; split <;> norm_num
  let A : AxisFrame M x := ⟨F,hf,hk,s,hs⟩
  refine ⟨A,rfl,?_⟩
  apply mul_left_cancel₀ M.positive.ne'
  rw [A.scale_height, ← ha]
  change s * F y 2 = _
  unfold s
  split
  · rename_i h; rw [abs_of_neg h]; ring
  · rename_i h; rw [abs_of_nonneg (le_of_not_gt h),one_mul]

theorem axis_to_edge (A : AxisFrame M x) (hu : dist y x = M.d)
    (ha : A.height y = R.a) (n : E) :
    ∃ f : EdgeFrame M x y, 0 ≤ f.F n 1 ∧
      ∀ z, R.a * f.F z 2 + R.r * f.F z 0 = M.d * A.height z := by
  let p := A.F y
  have ht : A.sign * p 2 = M.d * R.a := by rw [← ha, A.scale_height]
  have hd := mul_pos M.positive (R.ha.trans R.har)
  have hp : dist p 0 = M.d := by
    change dist (A.F y) 0 = _
    rw [← A.origin,A.F.dist_eq,hu]
  have eq : p 0^2+p 1^2=(M.d*R.r)^2 := by
    have h := dist_sq_xyz p 0
    rw [hp] at h
    simp only [PiLp.zero_apply,sub_zero] at h
    have w := congrArg (fun t : ℝ => t^2) ht
    dsimp only at w
    rw [mul_pow,A.sign_sq,one_mul] at w
    linarith only [w,h,congrArg (fun t : ℝ => M.d^2*t) R.unit]
  let c := p 0 / (M.d*R.r)
  let s := p 1 / (M.d*R.r)
  have hcs : c^2+s^2=1 := by
    unfold c s
    rw [div_pow,div_pow,← add_div,eq,div_self (sq_pos_of_pos hd).ne']
  let G := A.F.trans (planeIso c s A.sign hcs A.sign_sq)
  have g0 : G y 0 = M.d*R.r := by
    change c*p 0 + s*p 1 = _
    unfold c s
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]
    apply (div_eq_iff hd.ne').mpr
    linarith only [eq]
  have g1 : G y 1 = 0 := by
    change s*p 0-c*p 1=0
    unfold c s
    ring
  have g2 : G y 2 = M.d * R.a := ht
  let t : ℝ := if G n 1 < 0 then -1 else 1
  have ts : t^2=1 := by unfold t; split <;> norm_num
  let F := G.trans (tiltIso R.a R.r t R.unit ts)
  have gx : G x = 0 := by
    change plane _ _ _ (A.F x) = 0
    rw [A.origin]
    ext i
    fin_cases i <;> simp [plane,canon]
  have fx : F x = 0 := by
    change tilt _ _ _ (G x) = 0
    rw [gx]
    ext i
    fin_cases i <;> simp [tilt,canon]
  have fx0 : F y 0 = 0 := by
    change R.r*G y 2-R.a*G y 0=0
    rw [g0,g2]; ring
  have fx1 : F y 1 = 0 := by change t*G y 1=0; rw [g1,mul_zero]
  have fx2 : F y 2 = M.d := by
    change R.r*G y 0 + R.a*G y 2 = _
    rw [g0,g2]
    linarith only [congrArg (fun v : ℝ => M.d*v) R.unit]
  refine ⟨⟨F,fx,fx0,fx1,fx2⟩,?_,?_⟩
  · change 0 ≤ t*G n 1
    unfold t
    split <;> linarith
  · intro z
    change R.a*(R.r*G z 0+R.a*G z 2)+R.r*(R.r*G z 2-R.a*G z 0) = _
    have hw : G z 2 = M.d * A.height z := (A.scale_height z).symm
    linarith only [hw,congrArg (fun v : ℝ => G z 2*v) R.unit]

end Fivefold.Coordinates
