module

public import WeakFivefold.Branches

@[expose] public section

/-! Propagation and covering of the supporting lines in the two-ray case. -/
noncomputable section
namespace Fivefold

private theorem area_formula {a b : E} (ha : Axial a) (hb : Axial b) (z : E) :
    4 * dist a b ^ 2 * (z 0 ^ 2 + z 1 ^ 2) =
    4 * dist a b ^ 2 * dist z b ^ 2 -
    (dist a b ^ 2 + dist z b ^ 2 - dist z a ^ 2) ^ 2 := by
  rw [dist_sq_xyz, dist_sq_xyz, dist_sq_xyz, ha.1, ha.2, hb.1, hb.2]
  ring

theorem axis_transport {F G : E ≃ᵢ E} {x y : E} (hne : x ≠ y)
    (fx : Axial (F x)) (fy : Axial (F y)) (gx : Axial (G x)) (gy : Axial (G y))
    {z : E} (fz : Axial (F z)) : Axial (G z) := by
  have a := area_formula fx fy (F z)
  have b := area_formula gx gy (G z)
  simp only [F.dist_eq, fz.1, fz.2, zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero] at a
  rw [G.dist_eq, G.dist_eq, G.dist_eq, ← a] at b
  have hp : 0 < 4 * dist x y ^ 2 := by have := dist_pos.mpr hne; positivity
  have h := (mul_eq_zero.mp b).resolve_left hp.ne'
  exact ⟨by nlinarith [sq_nonneg (G z 1)], by nlinarith [sq_nonneg (G z 0)]⟩

namespace Model
variable (M : Model)

def ColumnPoint (F : E ≃ᵢ E) (p : E) : Prop :=
  p ∈ M.X ∧ ∃ G : E ≃ᵢ E, G p = 0 ∧ G '' cluster M.X (coveringRadius M.X) p = M.K ∧
    ∀ z, Axial (F z) ↔ Axial (G z)

theorem column_start {x : E} (hx : x ∈ M.X) {F : E ≃ᵢ E} (hf : F x = 0)
    (hk : F '' cluster M.X (coveringRadius M.X) x = M.K) : M.ColumnPoint F x :=
  ⟨hx, F, hf, hk, fun _ => Iff.rfl⟩

theorem column_axis {F : E ≃ᵢ E} {p : E} (hp : M.ColumnPoint F p) : Axial (F p) := by
  obtain ⟨_, G, hg, _, he⟩ := hp
  exact (he p).mpr (hg.symm ▸ (show Axial (0 : E) from ⟨rfl,rfl⟩))

theorem column_step {F : E ≃ᵢ E} {p q : E} (hp : M.ColumnPoint F p)
    (hq : q ∈ M.X) (hd : dist q p < M.d) : M.ColumnPoint F q := by
  by_cases e : p = q
  · rwa [← e]
  obtain ⟨hx,G,hg,hk,he⟩ := hp
  obtain ⟨H,hh,hl⟩ := M.frames q hq
  have gq := (M.realizes_short hx hg hk q).mpr ⟨hq,Ne.symm e,hd⟩
  have hp' := (M.realizes_short hq hh hl p).mpr ⟨hx,e,by rwa [dist_comm]⟩
  have a : Axial (G p) := by rw [hg]; exact ⟨rfl,rfl⟩
  have b := M.short_axis _ gq.1 gq.2.2
  have c := M.short_axis _ hp'.1 hp'.2.2
  have d : Axial (H q) := by rw [hh]; exact ⟨rfl,rfl⟩
  refine ⟨hq,H,hh,hl, fun z => (he z).trans ?_⟩
  exact ⟨axis_transport e a b c d, axis_transport e c d a b⟩

private theorem close_middle {a b c t d : ℝ} (hab : 0 < |b-a|) (hac : 0 < |c-a|)
    (hb : |b-a| < d) (hc : |c-a| < d)
    (hop : |b-c| = |b-a| + |c-a|)
    (h1 : |a-t| ≤ |b-t|) (h2 : |a-t| ≤ |c-t|) : |a-t| < d / 2 := by
  have hor : (b < a ∧ a < c) ∨ (c < a ∧ a < b) := by
    simp only [abs_eq_max_neg, max_def] at hab hac hop
    split_ifs at hab hac hop <;> first | left; constructor <;> linarith | right; constructor <;> linarith
  rw [abs_lt] at hb hc ⊢
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  rw [abs_eq_max_neg, max_def] at h1' h2'
  rcases hor with h|h <;> split_ifs at h1' h2' <;> constructor <;> linarith

theorem column_near (h : M.BothRays) {F : E ≃ᵢ E} {x : E}
    (start : M.ColumnPoint F x) (t : ℝ) :
    ∃ p, M.ColumnPoint F p ∧ |F p 2 - t| < M.d / 2 := by
  let S := {p | M.ColumnPoint F p ∧ |F p 2 - t| ≤ |F x 2 - t|}
  have hf : S.Finite := by
    apply (M.delone.1.bounded_finite x (2 * |F x 2 - t|)).subset
    rintro p ⟨hp,hb⟩
    refine ⟨hp.1, ?_⟩
    rw [← F.dist_eq, axial_distance (M.column_axis hp) (M.column_axis start)]
    linarith [abs_sub_le (F p 2) t (F x 2), abs_sub_comm t (F x 2)]
  obtain ⟨p,⟨hp,hpt⟩,hm⟩ := Set.exists_min_image S (fun p => |F p 2 - t|) hf ⟨x,start,le_rfl⟩
  have least (q : E) (hq : M.ColumnPoint F q) : |F p 2 - t| ≤ |F q 2 - t| := by
    rcases le_total |F q 2 - t| |F x 2 - t| with hq'|hq'
    · exact hm q ⟨hq,hq'⟩
    · exact hpt.trans hq'
  obtain ⟨b,c,hb,hc,hop⟩ := M.both_rays_at_all_centers h p hp.1
  have bp := M.column_step hp hb.1 hb.2.2
  have cp := M.column_step hp hc.1 hc.2.2
  have aux (u v : E) (hu : M.ColumnPoint F u) (hv : M.ColumnPoint F v) :
      |F u 2 - F v 2| = dist u v := by
    rw [← axial_distance (M.column_axis hu) (M.column_axis hv), F.dist_eq]
  refine ⟨p,hp,close_middle (b := F b 2) (c := F c 2) ?_ ?_ ?_ ?_ ?_ (least b bp) (least c cp)⟩
  · rw [aux b p bp hp]; exact dist_pos.mpr hb.2.1
  · rw [aux c p cp hp]; exact dist_pos.mpr hc.2.1
  · rw [aux b p bp hp]; exact hb.2.2
  · rw [aux c p cp hp]; exact hc.2.2
  · rwa [aux b c bp cp, aux b p bp hp, aux c p cp hp]

theorem column_cover (h : M.BothRays) {x : E} (hx : x ∈ M.X) {F : E ≃ᵢ E} (hf : F x = 0)
    (hk : F '' cluster M.X (coveringRadius M.X) x = M.K) (t : ℝ) :
    ∃ p ∈ M.X, Axial (F p) ∧ |F p 2 - t| < M.d / 2 := by
  obtain ⟨p,hp,hd⟩ := M.column_near h (M.column_start hx hf hk) t
  exact ⟨p,hp.1,M.column_axis hp,hd⟩

theorem column_complete (h : M.BothRays) {F : E ≃ᵢ E} {x : E} (start : M.ColumnPoint F x)
    {p : E} (hp : p ∈ M.X) (ha : Axial (F p)) : M.ColumnPoint F p := by
  obtain ⟨q,hq,hd⟩ := M.column_near h start (F p 2)
  apply M.column_step hq hp
  rw [dist_comm, ← F.dist_eq, axial_distance (M.column_axis hq) ha]
  linarith [M.positive]

theorem column_separation (h : M.BothRays) {x : E} (hx : x ∈ M.X) {F : E ≃ᵢ E} (hf : F x = 0)
    (hk : F '' cluster M.X (coveringRadius M.X) x = M.K) {p z : E} (hp : p ∈ M.X)
    (ha : Axial (F p)) (hz : z ∈ M.X) (hn : ¬ Axial (F z)) : M.d ≤ dist z p := by
  by_contra! hlt
  exact hn (M.column_axis (M.column_step (M.column_complete h (M.column_start hx hf hk) hp ha) hz hlt))

theorem columns_intersect (h : M.BothRays) {F G : E ≃ᵢ E} {x y z : E}
    (hx : M.ColumnPoint F x) (hy : M.ColumnPoint G y)
    (hf : Axial (F z)) (hg : Axial (G z)) : ∀ w, Axial (F w) ↔ Axial (G w) := by
  obtain ⟨p,hp,dp⟩ := M.column_near h hx (F z 2)
  obtain ⟨q,hq,dq⟩ := M.column_near h hy (G z 2)
  rw [← axial_distance (M.column_axis hp) hf, F.dist_eq] at dp
  rw [← axial_distance (M.column_axis hq) hg, G.dist_eq] at dq
  have hqp : dist q p < M.d := by linarith [dist_triangle_right q p z]
  have hq' := M.column_step hp hq.1 hqp
  obtain ⟨r,_,hr,_,_⟩ := M.both_rays_at_all_centers h q hq.1
  have hr₁ := M.column_step hq' hr.1 hr.2.2
  have hr₂ := M.column_step hq hr.1 hr.2.2
  intro w
  exact ⟨axis_transport hr.2.1 (M.column_axis hr₁) (M.column_axis hq')
      (M.column_axis hr₂) (M.column_axis hq),
    axis_transport hr.2.1 (M.column_axis hr₂) (M.column_axis hq)
      (M.column_axis hr₁) (M.column_axis hq')⟩

theorem column_reciprocal (h : M.BothRays) {F G : E ≃ᵢ E} {x y : E}
    (hx : M.ColumnPoint F x) (hy : M.ColumnPoint G y)
    (hn : ¬ Axial (F y)) : ¬ Axial (G x) := by
  intro ha
  exact hn ((M.columns_intersect h hx hy (M.column_axis hx) ha y).mpr (M.column_axis hy))

private theorem signed_bound {s t d : ℝ} (hp : 0 < s) (hs : s < d)
    (hh : 0 ≤ s^2 - 2*t*s) : t < d / 2 := by
  have : 0 ≤ (s - 2*t)*s := by linarith
  have h := nonneg_of_mul_nonneg_left this hp
  linarith

theorem column_height (h : M.BothRays) {x y : E} (hx : x ∈ M.X)
    {F : E ≃ᵢ E} (hf : F x = 0) (hk : F '' cluster M.X (coveringRadius M.X) x = M.K)
    (hy : y ∈ M.X) (hn : ¬ Axial (F y)) (hu : dist y x = M.d) :
    |F y 2| < M.d / 2 := by
  obtain ⟨p,q,hp,hq,he⟩ := M.both_rays_at_all_centers h x hx
  have start := M.column_start hx hf hk
  have ap := M.column_axis (M.column_step start hp.1 hp.2.2)
  have aq := M.column_axis (M.column_step start hq.1 hq.2.2)
  have dd (z : E) (az : Axial (F z)) : dist z x = |F z 2| := by
    rw [← F.dist_eq z x, hf, axial_norm az]
  have bound (z : E) (hz : z ∈ M.X) (az : Axial (F z)) :
      0 ≤ F z 2 ^ 2 - 2 * F y 2 * F z 2 := by
    have hsq := pow_le_pow_left₀ M.positive.le (M.column_separation h hx hf hk hz az hy hn) 2
    rw [← hu, ← F.dist_eq y x, ← F.dist_eq y z, hf, dist_sq_xyz, dist_sq_xyz, az.1, az.2] at hsq
    simp only [PiLp.zero_apply] at hsq
    linarith
  have bp := bound p hp.1 ap
  have bq := bound q hq.1 aq
  have pd := hp.2.2
  have qd := hq.2.2
  have pp := dist_pos.mpr hp.2.1
  have qp := dist_pos.mpr hq.2.1
  rw [dd p ap] at pd pp
  rw [dd q aq] at qd qp
  rw [dd p ap, dd q aq, ← F.dist_eq p q, axial_distance ap aq] at he
  have hor : (0 < F p 2 ∧ F q 2 < 0) ∨ (0 < F q 2 ∧ F p 2 < 0) := by
    simp only [abs_eq_max_neg, max_def] at pp qp he
    split_ifs at pp qp he <;> first | left; constructor <;> linarith | right; constructor <;> linarith
  rw [abs_lt] at pd qd ⊢
  rcases hor with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨neg_lt.mp (signed_bound (neg_pos.mpr b) (by linarith : -F q 2 < M.d)
      (t := -F y 2) (by linarith)), signed_bound a pd.2 bp⟩
  · exact ⟨neg_lt.mp (signed_bound (neg_pos.mpr b) (by linarith : -F p 2 < M.d)
      (t := -F y 2) (by linarith)), signed_bound a qd.2 bq⟩

end Model
end Fivefold
