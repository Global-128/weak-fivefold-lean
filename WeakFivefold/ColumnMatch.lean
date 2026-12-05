module

public import WeakFivefold.ColumnShell

@[expose] public section

/-! Rigidity of a possible matched shell on two-sided columns. -/
noncomputable section
namespace Fivefold.Model
variable (M : Model)

theorem shell_link_orbit {p q : E} (hp : M.UnitSite p) (hq : M.UnitSite q)
    (e : M.Linked p q) : q ∉ pentagon p := by
  rintro ⟨i, hi⟩
  change (turn^[i.val]) p = q at hi
  have hr := M.linked_rotate e i.val
  rw [hi] at hr
  have he := M.shell_link_unique hq (M.unit_rotate hq i.val) hp hr (M.linked_symm e)
  have h5 : (turn^[i.val])^[5] p = p := by
    rw [← Function.iterate_mul, Nat.mul_comm, Function.iterate_mul, turn_iterate_five]
    exact Function.iterate_fixed (rfl : id p = p) i.val
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hi, he] at h5
  exact e.2.2.1 h5.symm

private theorem orbit_union {p q a b z : E} (hd : q ∉ pentagon p)
    (hp : p ∈ pentagon a ∪ pentagon b) (hq : q ∈ pentagon a ∪ pentagon b)
    (hz : z ∈ pentagon a ∪ pentagon b) : z ∈ pentagon p ∪ pentagon q := by
  rcases hp with hp|hp <;> rcases hq with hq|hq
  · exact (hd (pentagon_transitive hq (pentagon_symm hp))).elim
  · exact hz.elim (fun h => Or.inl (pentagon_transitive h (pentagon_symm hp)))
      (fun h => Or.inr (pentagon_transitive h (pentagon_symm hq)))
  · exact hz.elim (fun h => Or.inr (pentagon_transitive h (pentagon_symm hq)))
      (fun h => Or.inl (pentagon_transitive h (pentagon_symm hp)))
  · exact (hd (pentagon_transitive hq (pentagon_symm hp))).elim

theorem shell_matched_all (h : M.BothRays) {p q : E}
    (hp : M.UnitSite p) (hq : M.UnitSite q) (ap : ¬ Axial p) (aq : ¬ Axial q)
    (e : M.Linked p q) {z : E} (hz : M.UnitSite z) (az : ¬ Axial z) :
    ∃ w, M.UnitSite w ∧ dist w z = dist p q := by
  obtain ⟨a,b,_,_,_,_,cover⟩ := M.column_two_orbits h
  have he := orbit_union (M.shell_link_orbit hp hq e)
    (cover p hp ap) (cover q hq aq) (cover z hz az)
  rcases he with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact ⟨_,M.unit_rotate hq i.val,by rw [(turn_iterate_isometry i.val).dist_eq, dist_comm]⟩
  · exact ⟨_,M.unit_rotate hp i.val,(turn_iterate_isometry i.val).dist_eq _ _⟩

theorem shell_matched_height (h : M.BothRays) {p q : E}
    (hp : M.UnitSite p) (hq : M.UnitSite q) (ap : ¬ Axial p) (aq : ¬ Axial q)
    (e : M.Linked p q) {z : E} (hz : M.UnitSite z) (az : ¬ Axial z) :
    dist p q = 2 * |z 2| := by
  obtain ⟨x,hx⟩ := M.delone.nonempty
  obtain ⟨F,hf,hk⟩ := M.frames x hx
  let y := F.symm z
  have fy : F y = z := F.apply_symm_apply z
  have hy := (M.realizes_unit hf hk y).mp (by rwa [fy])
  obtain ⟨G,hg,hl⟩ := M.frames y hy.1
  have gu := (M.realizes_unit hg hl x).mpr ⟨hx,by rw [dist_comm,hy.2]⟩
  have ga := M.column_reciprocal h (M.column_start hx hf hk)
    (M.column_start hy.1 hg hl) (by rwa [fy])
  obtain ⟨w,hw,he⟩ := M.shell_matched_all h hp hq ap aq e gu ga
  let r := G.symm w
  have gr : G r = w := G.apply_symm_apply w
  have hr := (M.realizes_unit hg hl r).mp (by rwa [gr])
  have hd : dist r x = dist p q := by rw [← G.dist_eq r x, gr, he]
  have ha := (M.realizes_short hx hf hk r).mpr
    ⟨hr.1,dist_pos.mp (by rw [hd]; exact dist_pos.mpr e.2.2.1),hd.trans_lt e.2.2.2⟩
  have aa := M.short_axis _ ha.1 ha.2.2
  have eq := M.unit_partner_distance_sq ha hz
  have d₁ : dist z (F r) = M.d := by rw [← fy, F.dist_eq, dist_comm, hr.2]
  rw [d₁, axial_norm aa, sq_abs] at eq
  have hn := dist_pos.mpr ha.2.1
  rw [axial_norm aa] at hn
  have coord : F r 2 = 2 * z 2 := by
    apply mul_right_cancel₀ (abs_pos.mp hn)
    linarith
  have d₂ : dist (F r) 0 = dist p q := by rw [← hf, F.dist_eq, hd]
  rw [← d₂, axial_norm aa, coord, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]

end Fivefold.Model
