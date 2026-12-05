module

public import WeakFivefold.Cone
public import WeakFivefold.Star

@[expose] public section

/-! A reversed axial unit contact would rotate a visible neighbor into five
points of the original unit shell. A hemisphere bit and a determinant bit
separate the nonaxial points of that orbit. -/
noncomputable section
namespace Fivefold.Model
variable (M : Model)

private theorem det_separates {p q r : E} (hrp : 0 < ringRadius p)
    (hz : q 2 = r 2) (hu : dist q 0 = dist r 0) (hd : dist q p = dist r p)
    (hs : (0 ≤ horizontalDet p q ↔ 0 ≤ horizontalDet p r)) : q = r := by
  have h₁ := congrArg (fun t : ℝ => t ^ 2) hu
  have h₂ := congrArg (fun t : ℝ => t ^ 2) hd
  simp only [dist_sq_xyz, PiLp.zero_apply, sub_zero, hz] at h₁ h₂
  have hh : horizontalDot p q = horizontalDot p r := by
    unfold horizontalDot
    linarith only [h₁,h₂]
  have hr : ringRadius q ^ 2 = ringRadius r ^ 2 := by
    rw [ringRadius_sq, ringRadius_sq]
    unfold ringRadiusSq
    linarith only [h₁]
  have h₃ := horizontal_lagrange p q
  have h₄ := horizontal_lagrange p r
  rw [mul_pow, hr, hh] at h₃
  rw [mul_pow] at h₄
  have hs' : horizontalDet p q ^ 2 = horizontalDet p r ^ 2 := by linarith only [h₃,h₄]
  have he : horizontalDet p q = horizontalDet p r := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs' with e|e
    · exact e
    · by_cases h : 0 ≤ horizontalDet p q
      · linarith only [h,hs.mp h,e]
      · linarith only [h,mt hs.mpr h,e]
  have hn : ringRadiusSq p ≠ 0 := by rw [← ringRadius_sq]; exact (sq_pos_of_pos hrp).ne'
  unfold horizontalDot at hh
  unfold horizontalDet at he
  ext i
  fin_cases i
  · apply mul_left_cancel₀ hn
    change (p 0 ^ 2 + p 1 ^ 2) * q 0 = (p 0 ^ 2 + p 1 ^ 2) * r 0
    linarith only [congrArg (fun t => p 0 * t) hh, congrArg (fun t => p 1 * t) he]
  · apply mul_left_cancel₀ hn
    change (p 0 ^ 2 + p 1 ^ 2) * q 1 = (p 0 ^ 2 + p 1 ^ 2) * r 1
    linarith only [congrArg (fun t => p 1 * t) hh, congrArg (fun t => p 0 * t) he]
  · exact hz

theorem dimer_latitude_unique (h : M.Dimer) {q r : E}
    (hq : M.UnitSite q) (hr : M.UnitSite r) (nq : ¬ Axial q) (nr : ¬ Axial r)
    (hs : (0 ≤ q 2 ↔ 0 ≤ r 2)) : q 2 = r 2 := by
  have hsign : 0 ≤ r 2 * q 2 := by
    by_cases u : 0 ≤ q 2
    · exact mul_nonneg (hs.mp u) u
    · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge (mt hs.mpr u)) (le_of_not_ge u)
  have hrq : r ∈ pentagon q := by
    by_contra hn
    exact (M.dimer_distinct_opposite h hq hr nq nr hn).not_ge hsign
  obtain ⟨i,rfl⟩ := hrq
  exact (turn_iterate_third q i.val).symm

theorem dimer_five_on_slice (h : M.Dimer) {p : E} (hp : p ∈ M.K) (np : ¬ Axial p)
    (v : Fin 5 → E) (hi : Function.Injective v) (hv : ∀ i, M.UnitSite (v i))
    (hs : ∀ i j, dist (v i) p = dist (v j) p) : ∃ i, Axial (v i) := by
  by_contra! ha
  have hrp := lt_of_lt_of_le (div_pos M.positive ringChord_pos) (M.ring_radius_ge hp np)
  let f : Fin 5 → Bool × Bool := fun i =>
    (decide (0 ≤ v i 2), decide (0 ≤ horizontalDet p (v i)))
  have inj : Function.Injective f := by
    intro i j hij
    simp only [f, Prod.mk.injEq, decide_eq_decide] at hij
    exact hi (det_separates hrp (M.dimer_latitude_unique h (hv i) (hv j) (ha i) (ha j) hij.1)
      ((hv i).2.trans (hv j).2.symm) (hs i j) hij.2)
  have hc := Fintype.card_le_of_injective f inj
  simp at hc

theorem axial_unit_unique (h : M.Dimer) {p q : E}
    (hp : M.UnitSite p) (hq : M.UnitSite q) (ap : Axial p) (aq : Axial q) : p = q := by
  obtain ⟨a,ha⟩ := h.exists
  have ep := M.axial_unit_opposite h ha hp ap
  have eq := M.axial_unit_opposite h ha hq aq
  have ep' := M.unit_partner_distance_sq ha hp
  have eq' := M.unit_partner_distance_sq ha hq
  rw [ep] at ep'
  rw [eq] at eq'
  have hn := dist_pos.mpr ha.2.1
  rw [axial_norm (M.short_axis _ ha.1 ha.2.2)] at hn
  have he : p 2 = q 2 := by
    apply mul_right_cancel₀ (abs_pos.mp hn)
    linarith only [ep',eq']
  apply dist_eq_zero.mp
  rw [axial_distance ap aq, he, sub_self, abs_zero]

theorem reverse_ring_off_axis {p : E} (hp : M.UnitSite p) (np : ¬ Axial p)
    {T : E ≃ᵢ E} (ht : T p = 0) (ha : Axial (T 0)) : ¬ Axial (T (turn p)) := by
  intro hn
  have e := three_on_line (T (turn p) 2) (T 0 2)
  rw [← axial_distance hn ha, ← axial_norm hn, ← axial_norm ha, T.dist_eq,
    ← ht, T.dist_eq, T.dist_eq] at e
  have et : dist (turn p) 0 = M.d := (M.unit_rotate hp 1).2
  have hu : dist (turn p) p < 2 * M.d := by
    rw [dist_turn_eq_chord_mul_radius]
    have hb := ringRadius_le_distance p
    rw [hp.2] at hb
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb ringChord_pos.le)
      (mul_lt_mul_of_pos_right (by linarith [ringChord_bounds.2]) M.positive)
  have el := M.ring_side_ge hp.1 np
  rw [ht,dist_comm 0 p, hp.2] at e
  rcases e with he|he|he <;> linarith only [he,hu,el,et,M.positive]

theorem reversed_ring_pole (h : M.Dimer) {p : E} (hp : M.UnitSite p) (np : ¬ Axial p)
    {T : E ≃ᵢ E} (ht : T p = 0) (ha : Axial (T 0)) (hu : M.UnitSite (T 0))
    (hrot : ∀ n : ℕ, M.UnitSite (T.symm ((turn^[n]) (T (turn p))))) :
    ∃ i : Fin 5, (turn^[i.val]) (T (turn p)) = T (T 0) := by
  let v : Fin 5 → E := fun i => T.symm ((turn^[i.val]) (T (turn p)))
  have hi : Function.Injective v :=
    T.symm.injective.comp (turn_orbit_injective (M.reverse_ring_off_axis hp np ht ha))
  have he (i : Fin 5) : dist (v i) p = dist (turn p) p := by
    rw [← T.dist_eq (v i) p, ht]
    unfold v
    rw [T.apply_symm_apply]
    conv => lhs; rhs; rw [← Function.iterate_fixed turn_zero i.val]
    rw [(turn_iterate_isometry i.val).dist_eq]
    exact (by rw [← ht,T.dist_eq])
  obtain ⟨i,hai⟩ := M.dimer_five_on_slice h hp.1 np v hi (fun i => hrot i.val)
    (fun i j => (he i).trans (he j).symm)
  have hc := M.axial_unit_unique h (hrot i.val) hu hai ha
  exact ⟨i, (T.apply_symm_apply _).symm.trans (congrArg T hc)⟩

/-- A true reverse frame maps the whole pentagon back to the original unit
shell. Only the adjacent edge needs the visibility bound proved in D2. -/
theorem reversed_ring_transport (h : M.Dimer) {x y : E} (_hx : x ∈ M.X) (hy : y ∈ M.X)
    {F G : E ≃ᵢ E} (hf : F x = 0) (hk : F '' cluster M.X (coveringRadius M.X) x = M.K)
    (_hg : G y = 0) (hl : G '' cluster M.X (coveringRadius M.X) y = M.K)
    (hd : dist y x = M.d) (ha : Axial (G x)) :
    let T := F.symm.trans G
    T (turn (F y)) ∈ M.K ∧ ∀ n : ℕ, M.UnitSite (T.symm ((turn^[n]) (T (turn (F y))))) := by
  have hp := (M.realizes_unit hf hk y).mpr ⟨hy,hd⟩
  have hz := M.unit_rotate hp 1
  let z := F.symm (turn (F y))
  have fz : F z = turn (F y) := F.apply_symm_apply _
  have hu := (M.realizes_unit hf hk z).mp (by rw [fz]; exact hz)
  have hv : G z ∈ M.K := by
    rw [← hl]
    refine ⟨z,⟨hu.1,?_⟩,rfl⟩
    rw [← F.dist_eq z y, fz]
    exact M.dimer_ring_visible h hp.1 hp.2
  refine ⟨hv,fun n => ?_⟩
  let w := G.symm ((turn^[n]) (G z))
  have gw : G w = (turn^[n]) (G z) := G.apply_symm_apply _
  have hw : w ∈ M.X := by
    have hm := M.iterate_turn_mem hv n
    rw [← hl] at hm
    obtain ⟨r,hr,he⟩ := hm
    exact (G.injective (gw.trans he.symm)).symm ▸ hr.1
  change M.UnitSite (F w)
  apply (M.realizes_unit hf hk w).mpr
  refine ⟨hw,?_⟩
  have eq : (turn^[n]) (G x) = G x := by rw [← spin_apply, spin_fixed ha]
  rw [← G.dist_eq w x,gw]
  conv => lhs; rhs; rw [← eq]
  rw [(turn_iterate_isometry n).dist_eq, G.dist_eq,hu.2]

end Fivefold.Model
