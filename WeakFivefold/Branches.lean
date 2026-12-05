module

public import WeakFivefold.Model

@[expose] public section

/-! Exhaustion of the short-edge cases, without changing the target. -/
noncomputable section
namespace Fivefold

theorem axial_distance {a b : E} (ha : Axial a) (hb : Axial b) :
    dist a b = |a 2 - b 2| := by
  apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
  rw [dist_sq_xyz, sq_abs, ha.1, ha.2, hb.1, hb.2]
  ring

theorem axial_norm {a : E} (ha : Axial a) : dist a 0 = |a 2| := by
  simpa only [PiLp.zero_apply, sub_zero] using axial_distance ha (show Axial 0 from ⟨rfl,rfl⟩)

theorem three_on_line (a b : ℝ) :
    |a-b| = |a| + |b| ∨ |a| = |a-b| + |b| ∨ |b| = |a-b| + |a| := by
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;>
    first | left; linarith | right; left; linarith | right; right; linarith

namespace Model

variable (M : Model)

def Short (p : E) : Prop := p ∈ M.K ∧ p ≠ 0 ∧ dist p 0 < M.d
def NoShort : Prop := ∀ p, ¬ M.Short p
def Dimer : Prop := ∃! p, M.Short p
def BothRays : Prop :=
  ∃ p q, M.Short p ∧ M.Short q ∧ dist p q = dist p 0 + dist q 0

theorem shift_middle {p q : E} (hp : M.Short p) (hq : M.Short q)
    (hne : p ≠ q) (hadd : dist p 0 = dist p q + dist q 0) : M.BothRays := by
  obtain ⟨T, ht, hm⟩ := M.short_at hq.1
  have ht0 (u : E) : dist (T u) 0 = dist u q := by simpa only [ht] using T.dist_eq u q
  have hpq : dist p q < M.d := by linarith [hp.2.2, dist_nonneg (x := q) (y := (0:E))]
  have hoq : dist (0:E) q < M.d := by rw [dist_comm]; exact hq.2.2
  refine ⟨T p, T 0, ⟨(hm p hp.1 hpq).1, ?_, ?_⟩,
    ⟨(hm 0 M.origin hoq).1, ?_, ?_⟩, ?_⟩
  · exact fun e => hne (T.injective (e.trans ht.symm))
  · rw [← ht, T.dist_eq]; exact hpq
  · exact fun e => hq.2.1 (T.injective (ht.trans e.symm))
  · rw [ht0]; exact hoq
  · rw [T.dist_eq, ht0, ht0, dist_comm (0:E) q]
    exact hadd

theorem two_short_force_both {p q : E} (hp : M.Short p) (hq : M.Short q)
    (hne : p ≠ q) : M.BothRays := by
  have ha := M.short_axis p hp.1 hp.2.2
  have hb := M.short_axis q hq.1 hq.2.2
  have hor := three_on_line (p 2) (q 2)
  rw [← axial_norm ha, ← axial_norm hb, ← axial_distance ha hb] at hor
  rcases hor with h | h | h
  · exact ⟨p, q, hp, hq, h⟩
  · exact M.shift_middle hp hq hne h
  · exact M.shift_middle hq hp (Ne.symm hne) (by rw [dist_comm q p]; exact h)

theorem trichotomy : M.NoShort ∨ M.BothRays ∨ M.Dimer := by
  by_cases he : ∃ p, M.Short p
  · obtain ⟨p,hp⟩ := he
    by_cases hu : ∀ q, M.Short q → q = p
    · exact Or.inr (Or.inr ⟨p, hp, hu⟩)
    · push Not at hu
      obtain ⟨q,hq,hne⟩ := hu
      exact Or.inr (Or.inl (M.two_short_force_both hq hp hne))
  · exact Or.inl (fun p hp => he ⟨p,hp⟩)

theorem noShort_separation (h : M.NoShort) {x y : E} (hx : x ∈ M.X) (hy : y ∈ M.X)
    (hne : y ≠ x) : M.d ≤ dist y x := by
  by_contra! hlt
  obtain ⟨F,hf,hk⟩ := M.frames x hx
  apply h (F y)
  refine ⟨?_, ?_, ?_⟩
  · rw [← hk]
    exact ⟨y, ⟨hy, hlt.le.trans M.visible⟩, rfl⟩
  · exact fun he => hne (F.injective (he.trans hf.symm))
  · rw [← hf, F.dist_eq]; exact hlt

theorem realizes_short {x : E} (_hx : x ∈ M.X) {F : E ≃ᵢ E} (hf : F x = 0)
    (hk : F '' cluster M.X (coveringRadius M.X) x = M.K) (p : E) :
    M.Short (F p) ↔ p ∈ M.X ∧ p ≠ x ∧ dist p x < M.d := by
  constructor
  · rintro ⟨hm,hn,hd⟩
    rw [← hk] at hm
    obtain ⟨q,hq,e⟩ := hm
    have he := F.injective e
    subst q
    rw [← hf, F.dist_eq] at hd
    exact ⟨hq.1, fun e => hn (e ▸ hf), hd⟩
  · rintro ⟨hp, hn, hd⟩
    refine ⟨?_, fun e => hn (F.injective (e.trans hf.symm)), ?_⟩
    · rw [← hk]
      exact ⟨p, ⟨hp, hd.le.trans M.visible⟩, rfl⟩
    · rw [← hf, F.dist_eq]; exact hd

theorem dimer_length (h : M.Dimer) :
    ∃ b : ℝ, 0 < b ∧ b < M.d ∧ ∀ x ∈ M.X,
      ∃ y ∈ M.X, y ≠ x ∧ dist y x = b ∧
        ∀ z ∈ M.X, z ≠ x → dist z x < M.d → z = y := by
  obtain ⟨p,hp,hu⟩ := h
  refine ⟨dist p 0, dist_pos.mpr hp.2.1, hp.2.2, ?_⟩
  intro x hx
  obtain ⟨F,hf,hk⟩ := M.frames x hx
  have hr := (M.realizes_short hx hf hk (F.symm p)).mp (by rw [F.apply_symm_apply]; exact hp)
  refine ⟨F.symm p, hr.1, hr.2.1, ?_, ?_⟩
  · rw [← F.dist_eq, hf, F.apply_symm_apply]
  · intro z hz hn hd
    exact F.injective ((hu (F z) ((M.realizes_short hx hf hk z).mpr ⟨hz,hn,hd⟩)).trans
      (F.apply_symm_apply p).symm)

theorem both_rays_at_all_centers (h : M.BothRays) (x : E) (hx : x ∈ M.X) :
    ∃ y z, (y ∈ M.X ∧ y ≠ x ∧ dist y x < M.d) ∧
      (z ∈ M.X ∧ z ≠ x ∧ dist z x < M.d) ∧ dist y z = dist y x + dist z x := by
  obtain ⟨p,q,hp,hq,he⟩ := h
  obtain ⟨F,hf,hk⟩ := M.frames x hx
  refine ⟨F.symm p, F.symm q, (M.realizes_short hx hf hk _).mp ?_,
    (M.realizes_short hx hf hk _).mp ?_, ?_⟩
  · rwa [F.apply_symm_apply]
  · rwa [F.apply_symm_apply]
  · rw [F.symm.dist_eq, ← F.dist_eq (F.symm p) x, ← F.dist_eq (F.symm q) x,
        hf, F.apply_symm_apply, F.apply_symm_apply]
    exact he

end Model

end Fivefold
