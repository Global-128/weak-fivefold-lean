module

public import WeakFivefold.ChartLabels

@[expose] public section

/-! The cycle order comes from iterating the same physical rotation at the
base site. Both neighbors in the reverse ring are actual sites. -/
noncomputable section
namespace Fivefold.Coordinates
open Real Fivefold.Cycle
variable {M : Model} {R : Rim} {x y z : E}

private theorem cycle_turn (i : Fin 5) (p : E) :
    (turn^[(Cycle.next i).val]) p = turn ((turn^[i.val]) p) := by
  fin_cases i <;> first | rfl | exact (turn_iterate_five_apply p).symm

theorem turn_side (A : AxisFrame M x) (hp : M.UnitSite (A.F y))
    (hy : A.height y = R.a) (ht : A.F z = turn (A.F y)) :
    dist z y ^ 2 = M.d^2 * (1 + R.k) := by
  have hr := M.unit_radius_identity hp
  have hz : A.F y 2 ^ 2 = M.d ^ 2 * R.a ^ 2 := by
    rw [A.scaled,hy,mul_pow,mul_pow,A.sign_sq,one_mul]
  rw [hz] at hr
  rw [← A.F.dist_eq z y,ht,dist_turn_sq, ← ringRadius_sq,Rim.k,R.longitude_eq,longitude]
  linarith only [congrArg (fun t : ℝ => 2*(1-cos72)*t) hr]

theorem rim_sites (A : AxisFrame M x) (hp : M.UnitSite (A.F y))
    (ap : ¬ Axial (A.F y)) (ha : A.height y = R.a) :
    ∃ sites : Fin 5 → E, sites 0 = y ∧ ∀ i,
      M.UnitSite (A.F (sites i)) ∧ ¬ Axial (A.F (sites i)) ∧ A.height (sites i) = R.a ∧
      ReverseSide A R (sites i) (sites (Cycle.next i)) ∧ ReverseSide A R (sites i) (sites (Cycle.prev i)) ∧
      sites (Cycle.next i) ≠ sites (Cycle.prev i) := by
  let p := A.F y
  let sites := fun i : Fin 5 => A.F.symm ((turn^[i.val]) p)
  have eq (i : Fin 5) : A.F (sites i) = (turn^[i.val]) p := A.F.apply_symm_apply _
  have mem (i) : M.UnitSite (A.F (sites i)) := by rw [eq]; exact M.unit_rotate hp i.val
  have realSite (i) := (M.realizes_unit A.origin A.cluster_eq (sites i)).mp (mem i)
  have ht (i) : A.height (sites i) = R.a := by
    rw [← ha,AxisFrame.height,AxisFrame.height,eq,turn_iterate_third]
  have nx (i) : A.F (sites (Cycle.next i)) = turn (A.F (sites i)) := by
    rw [eq,eq,cycle_turn]
  have side (i) := turn_side (R := R) A (mem i) (ht i) (nx i)
  have inj : Function.Injective sites := by
    intro i j he
    apply turn_orbit_injective ap
    change (turn^[i.val]) p = (turn^[j.val]) p
    rw [← eq, ← eq, he]
  refine ⟨sites,A.F.symm_apply_apply y,fun i => ⟨mem i,?_,ht i,?_,?_,?_⟩⟩
  · intro ax
    have sq := A.axial_square ax
    rw [(realSite i).2,ht] at sq
    have u : R.a^2=1 := by
      apply mul_left_cancel₀ (sq_pos_of_pos M.positive).ne'
      rw [mul_one]; exact sq.symm
    linarith only [R.unit,u,sq_pos_of_pos (R.ha.trans R.har)]
  · exact ⟨(realSite _).1,(realSite _).2,side i,ht _⟩
  · have he : Cycle.next (Cycle.prev i) = i := by fin_cases i <;> rfl
    have hs := side (Cycle.prev i)
    rw [he,dist_comm] at hs
    exact ⟨(realSite _).1,(realSite _).2,hs,ht _⟩
  · apply inj.ne
    fin_cases i <;> decide

theorem side_pair (A : AxisFrame M x) (hp : M.UnitSite (A.F y))
    (ap : ¬ Axial (A.F y)) (ha : A.height y = R.a) :
    ∃ z w, ReverseSide A R y z ∧ ReverseSide A R y w ∧ z ≠ w := by
  obtain ⟨sites,he,hs⟩ := rim_sites (R := R) A hp ap ha
  obtain ⟨_,_,_,h₁,h₂,h₃⟩ := hs 0
  rw [he] at h₁ h₂
  exact ⟨_,_,h₁,h₂,h₃⟩

theorem pentagon_sites {R : Cycle.Ring} (A : AxisFrame M x) (h : Regular R) (hp : M.UnitSite (A.F y))
    (ap : ¬ Axial (A.F y)) (ha : A.height y = R.a) :
    ∃ sites : Fin 5 → E, sites 0 = y ∧ ∀ i,
      M.UnitSite (A.F (sites i)) ∧ ¬ Axial (A.F (sites i)) ∧ A.height (sites i) = R.a ∧
      Side A R (sites i) (sites (Cycle.next i)) ∧ Side A R (sites i) (sites (Cycle.prev i)) ∧
      sites (Cycle.next i) ≠ sites (Cycle.prev i) :=
  rim_sites (R := h.rim) A hp ap ha

theorem marked_ring {p : E} (hp : M.UnitSite p) (hn : ¬ Axial p) (x : E) (hx : x ∈ M.X)
    (R : Cycle.Ring) (ha : |p 2| = M.d * R.a) :
    ∃ (A : AxisFrame M x) (y : E), M.UnitSite (A.F y) ∧ ¬ Axial (A.F y) ∧ A.height y = R.a := by
  obtain ⟨F,hf,hk⟩ := M.frames x hx
  obtain ⟨A,he,ht⟩ := oriented_axis (y := F.symm p) hf hk (a := R.a)
    (by rwa [F.apply_symm_apply])
  refine ⟨A,F.symm p,?_,?_,ht⟩
  · rwa [he,F.apply_symm_apply]
  · rwa [he,F.apply_symm_apply]

end Fivefold.Coordinates
