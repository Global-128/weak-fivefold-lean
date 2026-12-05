module

public import WeakFivefold.EdgeBasis

@[expose] public section

/-! Determine the azimuth of a second oriented axis from one auxiliary point. -/
noncomputable section
namespace Fivefold.Coordinates
open Real Fivefold.Cycle

variable {M : Model} {R : Cycle.Ring} {S : Rim} {x y : E}

theorem AxisFrame.marker (A : AxisFrame M y) : ∃ n : E, Axial (A.F n) ∧ A.height n = 1 := by
  let v := canon 0 0 (A.sign*M.d)
  refine ⟨A.F.symm v, by rw [A.F.apply_symm_apply]; exact ⟨rfl,rfl⟩,?_⟩
  apply mul_left_cancel₀ M.positive.ne'
  rw [A.scale_height,A.F.apply_symm_apply]
  change A.sign * (A.sign*M.d) = M.d * 1
  rw [← mul_assoc,← sq,A.sign_sq,one_mul,mul_one]

private theorem upper_arc {u v r : ℝ} (hr : 0 < r) (hv : 0 ≤ v)
    (hs : u^2+v^2=r^2) :
    ∃ ψ, (0 ≤ ψ ∧ ψ ≤ π) ∧ u = r * cos ψ ∧ v = r * sin ψ := by
  have he := abs_le.mp ((sq_le_sq₀ (abs_nonneg u) hr.le).mp (by
    rw [sq_abs]; nlinarith))
  have a : -1 ≤ u/r := (le_div_iff₀ hr).mpr (by linarith)
  have b : u/r ≤ 1 := (div_le_iff₀ hr).mpr (by linarith)
  let ψ := arccos (u/r)
  have lo : 0 ≤ ψ := arccos_nonneg _
  have hi : ψ ≤ π := arccos_le_pi _
  have hc : u = r * cos ψ := by
    unfold ψ
    rw [cos_arccos a b,mul_div_cancel₀ _ hr.ne']
  refine ⟨ψ,⟨lo,hi⟩,hc,?_⟩
  apply (sq_eq_sq₀ hv (mul_nonneg hr.le (sin_nonneg_of_nonneg_of_le_pi lo hi))).mp
  rw [hc] at hs
  linarith only [hs,congrArg (fun w : ℝ => w*r^2) (sin_sq_add_cos_sq ψ)]

theorem aligned_edge (A : AxisFrame M x) (B : AxisFrame M y) (hu : dist y x = M.d)
    (ha : A.height y = R.a) (hb : B.height x = S.a) :
    ∃ (f : EdgeFrame M x y) (ψ : ℝ), (0 ≤ ψ ∧ ψ ≤ π) ∧
      (∀ z, R.a * f.F z 2 + R.r * f.F z 0 = M.d * A.height z) ∧
      ∀ z, M.d * B.height z =
        S.a * (M.d - f.F z 2) + S.r * (f.F z 0 * cos ψ + f.F z 1 * sin ψ) := by
  obtain ⟨n,hn,h1⟩ := B.marker
  obtain ⟨f,hn1,fa⟩ := axis_to_edge A hu ha n
  have hy := B.axial_square hn
  rw [h1,one_pow,mul_one] at hy
  have hx := B.axial_expansion hn x
  rw [h1,hb,dist_comm x n,dist_comm x y,hu] at hx
  have nz : f.F n 2 = M.d * (1-S.a) := by
    apply mul_left_cancel₀ M.positive.ne'
    linarith only [hx,hy,f.distanceY n,f.distanceX n]
  have nr : f.F n 0 ^ 2 + f.F n 1 ^ 2 = (M.d * S.r)^2 := by
    have h := f.distanceY n
    rw [nz,hy] at h
    linarith only [h,congrArg (fun t : ℝ => M.d^2*t) S.unit]
  obtain ⟨ψ,hψ,nx,ny⟩ := upper_arc (mul_pos M.positive (S.ha.trans S.har)) hn1 nr
  refine ⟨f,ψ,hψ,fa,fun z => ?_⟩
  have h := B.axial_expansion hn z
  rw [h1, f.distanceY z, ← f.F.dist_eq z n, dist_sq_xyz, nx,ny,nz] at h
  have h' := f.distanceY n
  rw [hy,nx,ny,nz] at h'
  apply mul_left_cancel₀ M.positive.ne'
  linarith only [h,h']

def makeView (R : Cycle.Ring) (S : Rim) (h : R.a ≤ S.a) (g : S.r ≤ R.r ∧ S.θ ≤ R.θ)
    (ψ : ℝ) (hψ : 0 ≤ ψ ∧ ψ ≤ π) (forward : Bool) : View R :=
  ⟨S.a,S.r,S.U,S.P,S.θ,ψ,forward,h,S.ha.trans S.har,g.1,S.hU,S.hP,⟨S.ht.1,g.2⟩,hψ⟩

end Fivefold.Coordinates
