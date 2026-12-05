module

public import WeakFivefold.Active
public import WeakFivefold.SitePentagon
public import WeakFivefold.DimerEquator
public import WeakFivefold.DimerChart
public import WeakFivefold.Contact

@[expose] public section

/-! The exceptional endpoint belongs to the reverse ring only. The chosen
ring has strictly positive excess unless all unit rings have unit sides. -/
noncomputable section
namespace Fivefold.Model
open Fivefold.Coordinates Fivefold.Cycle
variable (M : Model)

theorem unit_side_longitude {p : E} (hp : M.UnitSite p) :
    dist (turn p) p ^ 2 = M.d^2 * (2-2*longitude (|p 2|/M.d)) := by
  have hr := M.unit_radius_identity hp
  have e : M.d^2*(|p 2|/M.d)^2 = p 2^2 := by
    rw [← mul_pow,mul_div_cancel₀ _ M.positive.ne',sq_abs]
  rw [dist_turn_sq,← ringRadius_sq,longitude]
  linarith only [congrArg (fun t : ℝ => 2*(1-cos72)*t) hr,
    congrArg (fun t : ℝ => 2*(1-cos72)*t) e]

theorem longitude_bound {p : E} (hp : M.UnitSite p) (ap : ¬ Axial p) :
    longitude (|p 2|/M.d) ≤ 1/2 := by
  have hs := pow_le_pow_left₀ M.positive.le (M.ring_side_ge hp.1 ap) 2
  rw [M.unit_side_longitude hp] at hs
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos M.positive)
  linarith only [hs]

theorem dimer_positive (h : M.Dimer) {a p : E} (ha : M.Short a) (hp : M.UnitSite p)
    (ap : ¬ Axial p) : 0 < |p 2| := by
  apply abs_pos.mpr
  intro he
  apply M.dimer_equator_impossible h ha hp ap he
  have g := M.dimer_active_bound h ha hp (b := 0) (by rw [he,abs_zero,mul_zero])
  simpa using g

theorem dimer_selected (h : M.Dimer) {a q : E} (ha : M.Short a) (hq : M.UnitSite q)
    (aq : ¬ Axial q) (hl : M.d < dist (turn q) q) :
    ∃ (R : Cycle.Ring) (p : E), Regular R ∧ M.UnitSite p ∧ ¬ Axial p ∧
      |p 2| = M.d * R.a ∧ ∀ z, M.UnitSite z → ¬ Axial z → |p 2| ≤ |z 2| := by
  let U := {z | M.UnitSite z ∧ ¬ Axial z}
  have fin : U.Finite := M.finite.subset fun _ hz => hz.1.1
  obtain ⟨p,⟨hp,ap⟩,least⟩ := Set.exists_min_image U (fun z => |z 2|) fin ⟨q,hq,aq⟩
  have hd := M.positive
  have hu : longitude (|q 2|/M.d) < 1/2 := by
    have hs := (sq_lt_sq₀ hd.le dist_nonneg).mpr hl
    rw [M.unit_side_longitude hq] at hs
    apply lt_of_mul_lt_mul_left _ (sq_nonneg M.d)
    linarith only [hs]
  have hle : longitude (|p 2|/M.d) ≤ longitude (|q 2|/M.d) := by
    have sq := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hd.le)
      (div_le_div_of_nonneg_right (least q ⟨hq,aq⟩) hd.le) 2
    unfold longitude
    linarith only [mul_le_mul_of_nonneg_left sq (sub_nonneg.mpr cos72_lt_one.le)]
  obtain ⟨R,g,he⟩ := ring_of_longitude (div_pos (M.dimer_positive h ha hp ap) hd) (hle.trans_lt hu)
  exact ⟨R,p,g,hp,ap,by rw [he,mul_div_cancel₀ _ hd.ne'],fun z hz az => least z ⟨hz,az⟩⟩

theorem dimer_vertex_chart (h : M.Dimer) {x y z w : E} {A : AxisFrame M x}
    {R : Cycle.Ring} {a : E} (hs : M.Short a) (hx : x ∈ M.X) (g : Regular R)
    (least : ∀ q, M.UnitSite q → ¬ Axial q → M.d * R.a ≤ |q 2|)
    (hp : M.UnitSite (A.F y)) (ap : ¬ Axial (A.F y)) (ha : A.height y = R.a)
    (hz : Side A R y z) (hw : Side A R y w) (ne : z ≠ w) :
    ∃ (v : View R) (C : Chart M v x y),
      C.rightPoint = z ∧ C.leftPoint = w ∧ v.V = longitude v.b := by
  obtain ⟨hy,hu⟩ := (M.realizes_unit A.origin A.cluster_eq y).mp hp
  obtain ⟨G,hg,hk⟩ := M.frames y hy
  have gu := (M.realizes_unit hg hk x).mpr ⟨hx,by rw [dist_comm,hu]⟩
  have ga := M.dimer_reciprocity h hx hy A.origin A.cluster_eq hg hk hu ap
  obtain ⟨S,he⟩ := rim_of_longitude (div_pos (M.dimer_positive h hs gu ga) M.positive)
    (M.longitude_bound gu ga)
  have e : |G x 2| = M.d * S.a := by rw [he,mul_div_cancel₀ _ M.positive.ne']
  obtain ⟨B,hb,ht⟩ := oriented_axis hg hk e
  have ab := le_of_mul_le_mul_left ((least _ gu ga).trans_eq e) M.positive
  obtain ⟨p,q,h₁,h₂,hn⟩ := side_pair (R := S) B (by rwa [hb]) (by rwa [hb]) ht
  exact realize_chart g ab hu ha ht hz hw ne h₁ h₂ hn

theorem dimer_unit_sides (h : M.Dimer) : M.UnitSides := by
  intro q hq aq
  apply le_antisymm _ (M.ring_side_ge hq.1 aq)
  by_contra! hl
  have hd := h
  obtain ⟨a,hs,_⟩ := h
  obtain ⟨R,r,g,hr,ar,ha,least⟩ := M.dimer_selected hd hs hq aq hl
  obtain ⟨x,hx⟩ := M.delone.nonempty
  obtain ⟨A,y,hy,ay,ht⟩ := marked_ring hr ar x hx R ha
  obtain ⟨sites,_,data⟩ := pentagon_sites A g hy ay ht
  have hex (i : Fin 5) : ∃ (v : View R) (C : Chart M v x (sites i)),
      C.rightPoint = sites (Cycle.next i) ∧ C.leftPoint = sites (Cycle.prev i) ∧
      v.V = longitude v.b := by
    obtain ⟨hu,hn,hh,hu₁,hu₂,he⟩ := data i
    exact M.dimer_vertex_chart hd hs hx g (by rw [← ha];exact least) hu hn hh hu₁ hu₂ he
  choose views C hc using hex
  apply dimer_chart_obstruction hd hx hr ar ha least C (fun i => (hc i).1)
    (fun i => (hc i).2.1) g.longitude_eq (fun i => (hc i).2.2) hs
  intro b hb
  exact M.dimer_active_bound hd hs hr (ha.trans_le (mul_le_mul_of_nonneg_left hb M.positive.le))

end Fivefold.Model
