module

public import WeakFivefold.NearestFace
public import WeakFivefold.RingEnd

@[expose] public section

/-! Distances between the five closest exterior contacts and the possible
additional axial contact. -/
noncomputable section
namespace Fivefold.Model
namespace Exterior
variable {M : Model} (A : M.Exterior)

theorem near_chain {u v w : E} (hu : A.Near u) (hv : A.Near v) (hw : A.Near w)
    (du : dist u w < A.b) (dv : dist v w < A.b) (hne : u ≠ v) : dist u v = M.d := by
  obtain ⟨x,hx⟩ := M.delone.nonempty
  obtain ⟨c,hc⟩ := A.site hx
  obtain ⟨F,hf,hk⟩ := M.frames x hx
  obtain ⟨y,d,hy,ey,ny,dy⟩ := A.lift_near hc hf hk hu
  obtain ⟨z,e,hz,ez,_,dz⟩ := A.lift_near hc hf hk hv
  obtain ⟨a,g,ha,ea,_,_⟩ := A.lift_near hc hf hk hw
  have hd : d = g := by
    by_contra ne
    have hh := A.separated hy ha ne
    rw [← F.dist_eq y a,ey,ea] at hh
    exact du.not_ge hh
  have he : e = g := by
    by_contra ne
    have hh := A.separated hz ha ne
    rw [← F.dist_eq z a,ez,ea] at hh
    exact dv.not_ge hh
  subst d e
  rw [← ey,← ez,F.dist_eq]
  exact A.shared_nearest hc hy hz ny dy dz (fun e => hne (ey.symm.trans ((congrArg F e).trans ez)))

theorem ext_side {q : E} (hq : A.Near q) (aq : ¬ Axial q) : A.b ≤ dist (turn q) q := by
  by_contra! lt
  have ht : A.Near (turn q) := A.near_rotate hq 1
  have hu : A.Near (turn (turn q)) := A.near_rotate hq 2
  have h₁ := A.near_chain ht hq hq lt
    (by rw [dist_self];exact A.positive) (fun e => aq (axial_of_turn_fixed e))
  have h₂ := A.near_chain hu hq ht (by rw [turn_isometry.dist_eq];exact lt)
    (by rw [dist_comm];exact lt) (fun e => aq (axial_of_turn_twice_fixed e))
  have hd := pentagon_diagonal q
  rw [h₁,h₂] at hd
  have he := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ringChord_pos.le ringChord_bounds.2.le 2) (sq_nonneg M.d)
  linarith only [he,hd,sq_pos_of_pos M.positive]

private theorem axis_edge {q u v : E} (hq : A.Near q) (aq : ¬ Axial q)
    (hu : u ∈ pentagon q) (hv : A.Near v) (av : Axial v) : A.b ≤ dist u v := by
  by_contra! lt
  obtain ⟨i,rfl⟩ := hu
  let a := (turn^[i.val]) q
  have ha : A.Near a := A.near_rotate hq _
  have ht : A.Near (turn a) := A.near_rotate ha 1
  have fv : turn v = v := by
    ext j
    fin_cases j
    · simp [turn_apply_zero,av.1,av.2]
    · simp [turn_apply_one,av.1,av.2]
    · rfl
  have e : dist (turn a) v = dist a v := by simpa only [fv] using turn_isometry.dist_eq a v
  have ds : dist (turn a) a = dist (turn q) q := by
    unfold a
    rw [dist_turn_eq_chord_mul_radius,ringRadius_iterate_turn,dist_turn_eq_chord_mul_radius]
  have hi := A.strict.trans_le (A.ext_side hq aq)
  have ne : turn a ≠ a := dist_pos.mp (ds.trans_gt (M.positive.trans hi))
  have hd := A.near_chain ht ha hv (e.trans_lt lt) lt ne
  exact hi.ne (hd.symm.trans ds)

theorem ext_far {q : E} (hq : A.Near q) (aq : ¬ Axial q) {u v : E}
    (hu : u ∈ pentagon q ∨ (A.Near u ∧ Axial u))
    (hv : v ∈ pentagon q ∨ (A.Near v ∧ Axial v)) (hne : u ≠ v) : A.b ≤ dist u v := by
  rcases hu with hu|⟨hu,au⟩ <;> rcases hv with hv|⟨hv,av⟩
  · have he := pentagon_transitive hu (pentagon_symm hv)
    have hs : A.b ≤ dist (turn v) v := by
      obtain ⟨i,rfl⟩ := hv
      change A.b ≤ dist (turn ((turn^[i.val]) q)) ((turn^[i.val]) q)
      rw [dist_turn_eq_chord_mul_radius,ringRadius_iterate_turn,← dist_turn_eq_chord_mul_radius]
      exact A.ext_side hq aq
    rcases pentagon_chords he with e|e|e
    · exact (hne e).elim
    · rwa [e]
    · rw [e]
      apply (sq_le_sq₀ A.positive.le dist_nonneg).mp
      rw [pentagon_diagonal]
      have hc := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ ringChord_pos.le ringChord_bounds.2.le 2) (sq_nonneg (dist (turn v) v))
      linarith only [hc,pow_le_pow_left₀ A.positive.le hs 2,sq_nonneg (dist (turn v) v)]
  · exact A.axis_edge hq aq hu hv av
  · rw [dist_comm]; exact A.axis_edge hq aq hv hu au
  · exact (hne (A.unique_axis hu hv au av)).elim

end Exterior

end Fivefold.Model
