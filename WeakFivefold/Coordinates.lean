module

public import WeakFivefold.Branches
public import WeakFivefold.Cycle
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Metric realization of the coordinate equations of C4 and C7.
The points are in the original Euclidean space, at the scale d of the model.
An axis frame carries a marked cluster to the common model cluster. An edge
frame instead has its third direction along the chosen unit edge.
-/

noncomputable section
namespace Fivefold.Coordinates

open Real Fivefold.Cycle

variable {M : Model} {R : Cycle.Ring} {v v' : View R} {x y z w : E}

/-- The signed axial coordinate in a marked cluster frame. Either physical
orientation is allowed, independently at each center. -/
structure AxisFrame (M : Model) (z : E) where
  F : E ≃ᵢ E
  origin : F z = 0
  cluster_eq : F '' cluster M.X (coveringRadius M.X) z = M.K
  sign : ℝ
  sign_sq : sign ^ 2 = 1

namespace AxisFrame

def height (A : AxisFrame M z) (p : E) : ℝ := A.sign * (A.F p) 2 / M.d

theorem scaled (A : AxisFrame M z) (p : E) :
    (A.F p) 2 = A.sign * M.d * A.height p := by
  unfold height
  rw [← mul_div_assoc]
  apply (eq_div_iff M.positive.ne').mpr
  linarith only [congrArg (fun t : ℝ => t * M.d * (A.F p) 2) A.sign_sq]

theorem short_axial (A : AxisFrame M z) (hw : w ∈ M.X) (hlt : dist w z < M.d) :
    Axial (A.F w) := by
  have hmem : A.F w ∈ M.K := by
    rw [← A.cluster_eq]
    exact ⟨w, ⟨hw,hlt.le.trans M.visible⟩, rfl⟩
  apply M.short_axis _ hmem
  rw [← A.origin, A.F.dist_eq]
  exact hlt

/-- The signed square-length expansion along the axis, with no choice of a
sign for the short edge made in advance. -/
theorem axial_expansion (A : AxisFrame M z) (hw : Axial (A.F w)) (p : E) :
    dist p w ^ 2 = dist p z ^ 2 +
      M.d ^ 2 * (A.height w ^ 2 - 2 * A.height p * A.height w) := by
  rw [← A.F.dist_eq p w, ← A.F.dist_eq p z, A.origin, dist_sq_xyz, dist_sq_xyz]
  simp only [hw.1, hw.2, PiLp.zero_apply, sub_zero]
  rw [A.scaled w, A.scaled p]
  linarith only [congrArg
    (fun t : ℝ => t * M.d ^ 2 * (A.height w ^ 2 - 2 * A.height p * A.height w))
      A.sign_sq]

theorem axial_square (A : AxisFrame M z) (hw : Axial (A.F w)) :
    dist w z ^ 2 = M.d ^ 2 * A.height w ^ 2 := by
  rw [← A.F.dist_eq w z, A.origin, axial_norm hw, sq_abs, A.scaled w, mul_pow, mul_pow,
    A.sign_sq, one_mul]

/-- C7. Recover both signed witness equations from four point distances
and the two projections at the target. The short point need only belong to
the global set, since the short-distance test puts it in the target cluster. -/
theorem witness (A : AxisFrame M z) {sq T : ℝ} (hw : w ∈ M.X)
    (hxz : dist x z = M.d) (hyw : dist y w = M.d)
    (hyz : dist y z ^ 2 = M.d ^ 2 * (1 + R.k))
    (hxw : dist x w ^ 2 = M.d ^ 2 * (1 + v.k))
    (hwz : dist w z ^ 2 = M.d ^ 2 * sq) (hshort : sq < 1)
    (hx : A.height x = v'.b) (hy : A.height y = T) :
    v.Witness v' sq T := by
  have hd := M.positive
  have hd2 := sq_pos_of_pos hd
  have hlt : dist w z < M.d := by
    apply (sq_lt_sq₀ dist_nonneg hd.le).mp
    rw [hwz]
    exact mul_lt_of_lt_one_right hd2 hshort
  have hn : w ≠ z := by
    intro he
    rw [he] at hyw
    rw [hyw] at hyz
    linarith only [hyz, mul_pos hd2 R.k_pos]
  have hwax := A.short_axial hw hlt
  have hs : A.height w ^ 2 = sq :=
    mul_left_cancel₀ hd2.ne' ((A.axial_square hwax).symm.trans hwz)
  have hne : A.height w ≠ 0 := by
    intro he
    have hsq := A.axial_square hwax
    rw [he] at hsq
    linarith only [hsq, sq_pos_of_pos (dist_pos.mpr hn)]
  have h₁ : A.height w ^ 2 - 2 * v'.b * A.height w = v.k := by
    have h := A.axial_expansion hwax x
    rw [hx, hxw, hxz] at h
    apply mul_left_cancel₀ hd2.ne'
    linarith only [h]
  have h₂ : 2 * A.height w * T = R.k + A.height w ^ 2 := by
    have h := A.axial_expansion hwax y
    rw [hy, hyw, hyz] at h
    apply mul_left_cancel₀ hd2.ne'
    linarith only [h]
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine ⟨-A.height w, neg_pos.mpr hneg, by rw [neg_sq, hs], Or.inr ⟨?_,?_⟩⟩
    · linarith only [h₁]
    · linarith only [h₂]
  · exact ⟨A.height w, hpos, hs, Or.inl ⟨h₁,h₂⟩⟩

end AxisFrame

/-- Cylindrical coordinates in an edge frame. The parameters z and r
are dimensionless, while the three Cartesian coordinates retain scale d. -/
structure Polar (p : E) (d z r θ : ℝ) : Prop where
  first : p 0 = d * r * cos θ
  second : p 1 = d * r * sin θ
  third : p 2 = d * z

/-- Finite-dimensional cosine law for two polar triples. -/
theorem polar_distance {p q : E} {d z₁ z₂ r₁ r₂ α β : ℝ}
    (h : Polar p d z₁ r₁ α) (g : Polar q d z₂ r₂ β) :
    dist p q ^ 2 = d ^ 2 * ((z₁ - z₂) ^ 2 + r₁ ^ 2 + r₂ ^ 2 -
      2 * r₁ * r₂ * cos (α - β)) := by
  rw [dist_sq_xyz, h.first, h.second, h.third, g.first, g.second, g.third, cos_sub]
  linarith only [congrArg (fun t : ℝ => d ^ 2 * r₁ ^ 2 * t) (sin_sq_add_cos_sq α),
    congrArg (fun t : ℝ => d ^ 2 * r₂ ^ 2 * t) (sin_sq_add_cos_sq β)]

/-- C4 before fixing the sign of the transverse angle. The first two
equations are the unit distance and side length, and the third is height
on the ring axis. A half-plane condition selects the correct point. -/
theorem recover_row {d a r U P φ θ X Y Z : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hp : 0 < P)
    (unit : X ^ 2 + Y ^ 2 + Z ^ 2 = d ^ 2)
    (other : X ^ 2 + Y ^ 2 + (Z - d) ^ 2 = d ^ 2 * (2 - 2 * U))
    (height : a * Z + r * (X * cos φ + Y * sin φ) = d * a)
    (radius : P ^ 2 = 1 - U ^ 2)
    (latitude : r * P * cos θ = a * (1 - U))
    (half : (Y * cos φ - X * sin φ) * sin θ ≥ 0) :
    X = d * P * cos (φ + θ) ∧ Y = d * P * sin (φ + θ) ∧ Z = d * U := by
  have hz : Z = d * U := by
    apply mul_left_cancel₀ hd.ne'
    linarith only [unit, other]
  have hx : X * cos φ + Y * sin φ = d * P * cos θ := by
    rw [hz] at height
    apply mul_left_cancel₀ hr.ne'
    linarith only [height, congrArg (fun t : ℝ => d * t) latitude]
  have hxy : X ^ 2 + Y ^ 2 = d ^ 2 * P ^ 2 := by
    rw [hz] at unit
    linarith only [unit, congrArg (fun t : ℝ => d ^ 2 * t) radius]
  have hy2 : (Y * cos φ - X * sin φ) ^ 2 = (d * P * sin θ) ^ 2 := by
    have hs :
        (X * cos φ + Y * sin φ) ^ 2 + (Y * cos φ - X * sin φ) ^ 2 =
        (d * P) ^ 2 := by
      calc
        _ = (X ^ 2 + Y ^ 2) * (sin φ ^ 2 + cos φ ^ 2) := by ring
        _ = _ := by rw [sin_sq_add_cos_sq, hxy]; ring
    rw [hx] at hs
    linarith only [hs, congrArg (fun t : ℝ => (d * P) ^ 2 * t) (sin_sq_add_cos_sq θ)]
  have hy : Y * cos φ - X * sin φ = d * P * sin θ := by
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hy2 with hh | hh
    · exact hh
    · have hprod := mul_nonneg (mul_pos hd hp).le half
      have hzero : (d * P * sin θ) ^ 2 = 0 := by
        linarith only [hprod, congrArg (fun t : ℝ => t * (d * P * sin θ)) hh,
          sq_nonneg (d * P * sin θ)]
      rw [sq_eq_zero_iff.mp hzero, neg_zero] at hh
      rw [hh, sq_eq_zero_iff.mp hzero]
  refine ⟨?_, ?_, hz⟩
  · rw [cos_add]
    linarith only [congrArg (fun t : ℝ => t * cos φ) hx,
      congrArg (fun t : ℝ => t * sin φ) hy,
      congrArg (fun t : ℝ => X * t) (sin_sq_add_cos_sq φ)]
  · rw [sin_add]
    linarith only [congrArg (fun t : ℝ => t * sin φ) hx,
      congrArg (fun t : ℝ => t * cos φ) hy,
      congrArg (fun t : ℝ => Y * t) (sin_sq_add_cos_sq φ)]

/-- Local coordinates with x at the origin and y at physical height d. -/
structure EdgeFrame (M : Model) (x y : E) where
  F : E ≃ᵢ E
  origin : F x = 0
  edgeX : (F y) 0 = 0
  edgeY : (F y) 1 = 0
  edgeZ : (F y) 2 = M.d

namespace EdgeFrame

variable (f : EdgeFrame M x y)

theorem distanceX (p : E) :
    dist p x ^ 2 = (f.F p) 0 ^ 2 + (f.F p) 1 ^ 2 + (f.F p) 2 ^ 2 := by
  rw [← f.F.dist_eq p x, f.origin, dist_sq_xyz]
  simp

theorem distanceY (p : E) :
    dist p y ^ 2 = (f.F p) 0 ^ 2 + (f.F p) 1 ^ 2 + ((f.F p) 2 - M.d) ^ 2 := by
  rw [← f.F.dist_eq p y, dist_sq_xyz, f.edgeX, f.edgeY, f.edgeZ, sub_zero, sub_zero]

def axisProjection (v : View R) (p : E) : ℝ :=
  v.b * (M.d - (f.F p) 2) + v.rb * ((f.F p) 0 * cos v.ψ + (f.F p) 1 * sin v.ψ)

/-- A point in the ring centered at x. The last inequality distinguishes
the two adjacent vertices without presupposing a transverse angle. -/
structure BasePoint (R : Cycle.Ring) (z : E) (θ : ℝ) : Prop where
  unit : dist z x = M.d
  side : dist z y ^ 2 = M.d ^ 2 * (1 + R.k)
  height : R.a * (f.F z) 2 + R.r * (f.F z) 0 = M.d * R.a
  half : 0 ≤ (f.F z) 1 * sin θ

/-- A point in the ring centered at y and containing x. -/
structure OtherPoint (v : View R) (w : E) (β : ℝ) : Prop where
  mem : w ∈ M.X
  unit : dist y w = M.d
  side : dist x w ^ 2 = M.d ^ 2 * (1 + v.k)
  height : f.axisProjection v w = M.d * v.b
  half : 0 ≤ ((f.F w) 1 * cos v.ψ - (f.F w) 0 * sin v.ψ) * sin β

theorem base_polar {θ : ℝ} (p : f.BasePoint R z θ) (ht : cos θ = cos R.θ)
    (hr : R.P ^ 2 = 1 - R.U ^ 2) :
    Polar (f.F z) M.d R.U R.P θ := by
  have h₁ := f.distanceX z
  rw [p.unit] at h₁
  have h₂ := f.distanceY z
  rw [p.side, Ring.k] at h₂
  have h := recover_row (φ := 0) (θ := θ) (a := R.a) M.positive
    (R.ha.trans R.har) R.hP h₁.symm (by linarith only [h₂])
    (by simpa using p.height) hr (by rw [ht]; exact R.latitude)
    (by simpa using p.half)
  rw [zero_add] at h
  exact ⟨h.1, h.2.1, h.2.2⟩

theorem other_polar {β : ℝ} (p : f.OtherPoint v w β) (ht : cos β = cos v.β)
    (hr : v.Q ^ 2 = 1 - v.V ^ 2)
    (hangle : v.rb * v.Q * cos v.β = v.b * (1 - v.V)) :
    Polar (f.F w) M.d (1 - v.V) v.Q (v.ψ + β) := by
  have h₁ := f.distanceY w
  rw [dist_comm w y, p.unit] at h₁
  have h₂ := f.distanceX w
  rw [dist_comm w x, p.side, View.k] at h₂
  have h := recover_row (φ := v.ψ) (θ := β) (a := v.b)
    (X := (f.F w) 0) (Y := (f.F w) 1) (Z := M.d - (f.F w) 2)
    M.positive v.hr v.hq (by linarith only [h₁]) (by linarith only [h₂])
    p.height hr (by rw [ht]; exact hangle) p.half
  exact ⟨h.1, h.2.1, by linarith only [h.2.2]⟩

theorem row_projection {θ : ℝ} (v : View R) (p : Polar (f.F z) M.d R.U R.P θ) :
    f.axisProjection v z =
      M.d * (v.b * (1 - R.U) + v.rb * R.P * cos (v.ψ - θ)) := by
  rw [axisProjection, p.first, p.second, p.third, cos_sub]
  ring

theorem cross_distance {θ β : ℝ} (p : Polar (f.F z) M.d R.U R.P θ)
    (q : Polar (f.F w) M.d (1 - v.V) v.Q (v.ψ + β)) :
    dist w z ^ 2 = M.d ^ 2 * v.sqDist (v.ψ + β - θ) := by
  rw [← f.F.dist_eq w z, polar_distance q p, View.sqDist]
  ring

end EdgeFrame

/-- A marked pair of rings in E. Only the physical distances, axis
projections, angle conventions and half-plane tests enter this record. -/
structure Chart (M : Model) {R : Cycle.Ring} (v : View R) (x y : E) where
  edge : EdgeFrame M x y
  axis : AxisFrame M y
  aligned : ∀ p, M.d * axis.height p = edge.axisProjection v p
  zp : E
  zm : E
  wp : E
  wm : E
  basePos : edge.BasePoint R zp R.θ
  baseNeg : edge.BasePoint R zm (-R.θ)
  otherPos : edge.OtherPoint v wp v.β
  otherNeg : edge.OtherPoint v wm (-v.β)
  baseRadius : R.P ^ 2 = 1 - R.U ^ 2
  otherRadius : v.Q ^ 2 = 1 - v.V ^ 2
  otherLatitude : v.rb * v.Q * cos v.β = v.b * (1 - v.V)

namespace Chart

variable (C : Chart M v x y)

def rightPoint : E := if v.forward then C.zp else C.zm
def leftPoint : E := if v.forward then C.zm else C.zp

theorem basePos_polar : Polar (C.edge.F C.zp) M.d R.U R.P R.θ :=
  C.edge.base_polar C.basePos rfl C.baseRadius

theorem baseNeg_polar : Polar (C.edge.F C.zm) M.d R.U R.P (-R.θ) :=
  C.edge.base_polar C.baseNeg (cos_neg _) C.baseRadius

theorem otherPos_polar : Polar (C.edge.F C.wp) M.d (1 - v.V) v.Q (v.ψ + v.β) :=
  C.edge.other_polar C.otherPos rfl C.otherRadius C.otherLatitude

theorem otherNeg_polar : Polar (C.edge.F C.wm) M.d (1 - v.V) v.Q (v.ψ + -v.β) :=
  C.edge.other_polar C.otherNeg (cos_neg _) C.otherRadius C.otherLatitude

theorem base_height : C.axis.height x = v.b := by
  apply mul_left_cancel₀ M.positive.ne'
  rw [C.aligned, EdgeFrame.axisProjection, C.edge.origin]
  simp
  ring

theorem plus_projection : C.axis.height C.zp = v.plus := by
  apply mul_left_cancel₀ M.positive.ne'
  rw [C.aligned, C.edge.row_projection v C.basePos_polar]
  rfl

theorem minus_projection : C.axis.height C.zm = v.minus := by
  apply mul_left_cancel₀ M.positive.ne'
  rw [C.aligned, C.edge.row_projection v C.baseNeg_polar, sub_neg_eq_add]
  rfl

theorem left_projection : C.axis.height C.leftPoint = v.left := by
  unfold leftPoint View.left
  split
  · exact C.minus_projection
  · exact C.plus_projection

theorem right_projection : C.axis.height C.rightPoint = v.right := by
  unfold rightPoint View.right
  split
  · exact C.plus_projection
  · exact C.minus_projection

theorem right_distances :
    dist x C.rightPoint = M.d ∧ dist y C.rightPoint ^ 2 = M.d ^ 2 * (1 + R.k) := by
  rw [dist_comm x C.rightPoint, dist_comm y C.rightPoint]
  unfold rightPoint
  split
  · exact ⟨C.basePos.unit, C.basePos.side⟩
  · exact ⟨C.baseNeg.unit, C.baseNeg.side⟩

theorem left_distances :
    dist x C.leftPoint = M.d ∧ dist y C.leftPoint ^ 2 = M.d ^ 2 * (1 + R.k) := by
  rw [dist_comm x C.leftPoint, dist_comm y C.leftPoint]
  unfold leftPoint
  split
  · exact ⟨C.baseNeg.unit, C.baseNeg.side⟩
  · exact ⟨C.basePos.unit, C.basePos.side⟩

end Chart

end Fivefold.Coordinates
