module

public import WeakFivefold.Dimer

@[expose] public section

/-! B7. An out-degree-one map of uniformly bounded step cannot have at
least two preimages at every vertex. The counting balls have maximal
population among translates of the same radius. -/
noncomputable section
namespace Fivefold.Model
variable (M : Model)

theorem sites_growth_step {b : ℝ} (hb : 0 < b) {m p : ℕ}
    (step : ∀ c r, (M.sites c r).ncard * m ≤ (M.sites c (r + b)).ncard * p) :
    m ≤ p := by
  by_contra! h
  obtain ⟨C, hC⟩ := M.sites_cover_bound (R := 2) (r := 1) (by norm_num)
  let n := C * p + 1
  let R : ℝ := n * b
  have hn : 0 < n := Nat.succ_pos _
  have hR : 0 < R := mul_pos (by exact_mod_cast hn) hb
  obtain ⟨c, hc⟩ := M.sites_max R
  let k := (M.sites c R).ncard
  obtain ⟨x, hx⟩ := M.delone.nonempty
  have hk : 0 < k := lt_of_lt_of_le ((Set.ncard_pos (M.sites_finite x R)).mpr
    ⟨x, hx, by rw [dist_self]; exact hR.le⟩) (hc x)
  have hg : ∀ i : ℕ, i * k ≤ (M.sites c (R + i * b)).ncard * p := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hs : k ≤ (M.sites c (R + i * b)).ncard := by
        refine Set.ncard_le_ncard ?_ (M.sites_finite _ _)
        intro z hz
        exact ⟨hz.1, hz.2.trans (le_add_of_nonneg_right
          (mul_nonneg (Nat.cast_nonneg _) hb.le))⟩
      have hm := Nat.mul_le_mul_left (M.sites c (R + i * b)).ncard (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at hm
      rw [Nat.succ_mul, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact (Nat.add_le_add ih hs).trans (hm.trans (step _ _))
  have hub := hC R hR k (by rw [mul_one]; exact hc) c
  have he : R + (n : ℝ) * b = R * 2 := by change R + R = R * 2; ring
  have hlow := hg n
  rw [he] at hlow
  have hbad := hlow.trans (Nat.mul_le_mul_right p hub)
  have hlt : C * k * p < n * k := by
    unfold n
    rw [add_mul, one_mul, mul_right_comm C p k]
    exact Nat.lt_add_of_pos_right hk
  exact hlt.not_ge hbad


theorem sparse_preimage {b : ℝ} (hb : 0 < b) (f : E → E)
    (hf : ∀ x ∈ M.X, f x ∈ M.X ∧ dist (f x) x = b) :
    ∃ x ∈ M.X, ∀ y ∈ M.X, ∀ z ∈ M.X, f y = x → f z = x → y = z := by
  classical
  by_contra! h
  have hex : ∀ x : E, ∃ u v, x ∈ M.X →
      u ∈ M.X ∧ v ∈ M.X ∧ f u = x ∧ f v = x ∧ u ≠ v := by
    intro x
    by_cases hx : x ∈ M.X
    · obtain ⟨u,hu,v,hv,fu,fv,ne⟩ := h x hx
      exact ⟨u,v,fun _ => ⟨hu,hv,fu,fv,ne⟩⟩
    · exact ⟨x,x,fun e => (hx e).elim⟩
  choose u v H using hex
  let g : E × Bool → E := fun a => if a.2 then u a.1 else v a.1
  have hg (x : E) (hx : x ∈ M.X) (i : Bool) : g (x,i) ∈ M.X ∧ f (g (x,i)) = x := by
    obtain ⟨hu,hv,fu,fv,_⟩ := H x hx
    cases i
    · exact ⟨hv,fv⟩
    · exact ⟨hu,fu⟩
  have hstep : ∀ c r, (M.sites c r).ncard * 2 ≤ (M.sites c (r + b)).ncard * 1 := by
    intro c r
    have htwo : (Set.univ : Set Bool).ncard = 2 := by simp
    rw [mul_one,← htwo,← Set.ncard_prod]
    apply Set.ncard_le_ncard_of_injOn g _ _ (M.sites_finite _ _)
    · rintro ⟨x,i⟩ ⟨hx,_⟩
      obtain ⟨hm,he⟩ := hg x hx.1 i
      have hd := (hf _ hm).2
      rw [he,dist_comm] at hd
      exact ⟨hm,by linarith only [hd,hx.2,dist_triangle (g (x,i)) x c]⟩
    · rintro ⟨x,i⟩ ⟨hx,_⟩ ⟨y,j⟩ ⟨hy,_⟩ he
      have e := (hg x hx.1 i).2.symm.trans ((congrArg f he).trans (hg y hy.1 j).2)
      subst y
      have hn := (H x hx.1).2.2.2.2
      cases i <;> cases j
      · rfl
      · exact (hn he.symm).elim
      · exact (hn he).elim
      · rfl
  exact (by decide : ¬ (2 : ℕ) ≤ 1) (M.sites_growth_step hb hstep)

end Fivefold.Model
