module

public import WeakFivefold.Align

@[expose] public section

/-! Turn the two half-plane choices into a labeled coordinate chart without
choosing the same local orientation independently at every vertex. -/
noncomputable section
namespace Fivefold.Coordinates
open Real Fivefold.Cycle

variable {M : Model} {R : Cycle.Ring} {S : Rim} {x y z w : E}

structure SideAt (A : AxisFrame M x) (a k : ℝ) (y z : E) : Prop where
  mem : z ∈ M.X
  unit : dist z x = M.d
  side : dist z y ^ 2 = M.d ^ 2 * (1+k)
  height : A.height z = a

abbrev Side (A : AxisFrame M x) (R : Cycle.Ring) := SideAt A R.a R.k
abbrev ReverseSide (A : AxisFrame M x) (S : Rim) := SideAt A S.a S.k

private theorem unique_polar {p q : E} {d t r φ : ℝ}
    (a : Polar p d t r φ) (b : Polar q d t r φ) : p = q := by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [dist_sq_xyz, a.first,b.first,a.second,b.second,a.third,b.third]
  ring

private theorem label {z w : E} (hn : z ≠ w) (P : E → ℝ → Prop) (t : ℝ)
    (a : P z t ∨ P z (-t)) (b : P w t ∨ P w (-t))
    (u : ∀ s, cos s = cos t → P z s → P w s → z = w) :
    ∃ v : Bool, P (if v then z else w) t ∧ P (if v then w else z) (-t) := by
  rcases a with a|a <;> rcases b with b|b
  · exact (hn (u _ rfl a b)).elim
  · exact ⟨true,a,b⟩
  · exact ⟨false,b,a⟩
  · exact (hn (u _ (cos_neg _) a b)).elim

theorem label_base {A : AxisFrame M x} (f : EdgeFrame M x y)
    (h : Regular R) (e : ∀ z, R.a * f.F z 2 + R.r * f.F z 0 = M.d * A.height z)
    (hz : Side A R y z) (hw : Side A R y w) (hn : z ≠ w) :
    ∃ b : Bool, f.BasePoint R (if b then z else w) R.θ ∧
      f.BasePoint R (if b then w else z) (-R.θ) := by
  have aux (p : E) (hp : Side A R y p) :
      f.BasePoint R p R.θ ∨ f.BasePoint R p (-R.θ) := by
    have g := e p
    rw [hp.height] at g
    rcases le_total 0 (f.F p 1 * sin R.θ) with a|a
    · exact Or.inl ⟨hp.unit,hp.side,g,a⟩
    · exact Or.inr ⟨hp.unit,hp.side,g,by rw [sin_neg]; linarith⟩
  refine label hn (f.BasePoint R) R.θ (aux z hz) (aux w hw) ?_
  intro s hs a b
  exact f.F.injective (unique_polar (f.base_polar a hs h.radius) (f.base_polar b hs h.radius))

theorem label_other {B : AxisFrame M y} (f : EdgeFrame M x y) (S : Rim)
    (v : View R) (hv : v.b = S.a) (hr : v.rb = S.r) (hu : v.V = S.U)
    (hq : v.Q = S.P) (hβ : v.β = S.θ)
    (e : ∀ z, M.d * B.height z = f.axisProjection v z)
    (hz : ReverseSide B S x z) (hw : ReverseSide B S x w) (hn : z ≠ w) :
    ∃ b : Bool, f.OtherPoint v (if b then z else w) v.β ∧
      f.OtherPoint v (if b then w else z) (-v.β) := by
  have aux (p : E) (hp : ReverseSide B S x p) :
      f.OtherPoint v p v.β ∨ f.OtherPoint v p (-v.β) := by
    have a : dist y p = M.d := by rw [dist_comm,hp.unit]
    have b : dist x p ^ 2 = M.d ^ 2 * (1+v.k) := by
      rw [dist_comm,hp.side,View.k,Rim.k,hu]
    have c : f.axisProjection v p = M.d * v.b := by rw [← e,hp.height,hv]
    rcases le_total 0 ((f.F p 1 * cos v.ψ - f.F p 0 * sin v.ψ) * sin v.β) with g|g
    · exact Or.inl ⟨hp.mem,a,b,c,g⟩
    · exact Or.inr ⟨hp.mem,a,b,c,by rw [sin_neg]; linarith⟩
  have hr' : v.Q ^ 2 = 1-v.V ^ 2 := by rw [hu,hq]; exact S.radius
  have ht : v.rb * v.Q * cos v.β = v.b * (1-v.V) := by
    rw [hr,hq,hβ,hv,hu]; exact S.latitude
  refine label hn (f.OtherPoint v) v.β (aux z hz) (aux w hw) ?_
  intro s hs a b
  exact f.F.injective (unique_polar (f.other_polar a hs hr' ht) (f.other_polar b hs hr' ht))

theorem realize_chart {A : AxisFrame M x} {B : AxisFrame M y} {p q : E}
    (h : Regular R) (ab : R.a ≤ S.a) (hu : dist y x = M.d)
    (ha : A.height y = R.a) (hb : B.height x = S.a)
    (hz : Side A R y z) (hw : Side A R y w) (hn : z ≠ w)
    (hp : ReverseSide B S x p) (hq : ReverseSide B S x q) (hne : p ≠ q) :
    ∃ (v : View R) (C : Chart M v x y),
      C.rightPoint = z ∧ C.leftPoint = w ∧ v.V = longitude v.b := by
  obtain ⟨f,ψ,hψ,fa,fb⟩ := aligned_edge A B hu ha hb
  obtain ⟨b,bp,bm⟩ := label_base f h fa hz hw hn
  let v := makeView R S ab (h.order S ab) ψ hψ b
  have he : ∀ z, M.d * B.height z = f.axisProjection v z := fb
  obtain ⟨c,op,om⟩ := label_other f S v rfl rfl rfl rfl rfl he hp hq hne
  let C : Chart M v x y :=
    ⟨f,B,he,if b then z else w,if b then w else z,if c then p else q,if c then q else p,
      bp,bm,op,om,h.radius,S.radius,S.latitude⟩
  refine ⟨v,C,?_,?_,S.longitude_eq⟩
  · change (if b then (if b then z else w) else (if b then w else z)) = z
    cases b <;> rfl
  · change (if b then (if b then w else z) else (if b then z else w)) = w
    cases b <;> rfl

end Fivefold.Coordinates
