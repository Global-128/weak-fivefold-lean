module

public import WeakFivefold.Radial
public import WeakFivefold.IcoSupport

@[expose] public section

/-! B5. Exclusion of reciprocal radial contacts, double rings and dimers. -/
noncomputable section
namespace Fivefold.Model
variable (M : Model)

theorem hub_separation (hs : M.UnitSides) {x y c e : E} (hc : M.Hub x c) (he : M.Hub y e)
    {b : ℝ} (h : M.d ≤ b)
    (sep : ∀ z w, M.Hub z c → M.Hub w e → b ≤ dist z w) :
    b + 1217/1000*M.d < dist c e := by
  obtain ⟨F,hf,hk⟩ := M.frames x hc.1
  obtain ⟨p,hp,ap,ep⟩ := M.hub_frame hs hc hf hk
  obtain ⟨G,hg,hl⟩ := M.frames y he.1
  obtain ⟨q,hq,aq,eq⟩ := M.hub_frame hs he hg hl
  have fc : icoCenter F p = c := by rw [icoCenter,← ep,F.symm_apply_apply]
  have ge : icoCenter G q = e := by rw [icoCenter,← eq,G.symm_apply_apply]
  have h₁ : 1 ≤ b/M.d := (one_le_div M.positive).mpr h
  have aux (z : E) (hz : z ∈ icoSet F p) (w : E) (hw : w ∈ icoSet G q) :
      b/M.d*M.d ≤ dist z w := by
    rw [div_mul_cancel₀ _ M.positive.ne']
    exact sep z w (fc ▸ M.hub_all hs hk hp ap z hz) (ge ▸ M.hub_all hs hl hq aq w hw)
  have bound := M.ico_separation_general hs hp ap hq aq h₁ aux
  rw [fc,ge] at bound
  have hh := mul_lt_mul_of_pos_right (Icosa.centerSeparation_gt h₁) M.positive
  rw [add_mul,div_mul_cancel₀ _ M.positive.ne'] at hh
  exact hh.trans_le bound

theorem hub_radial_steps (hs : M.UnitSides) {b : ℝ} (hb : 0 < b)
    (step : ∀ x c, M.Hub x c → ∃ y e, M.Hub y e ∧ dist x y = b ∧
      dist c y = Icosa.circumradius * M.d + b ∧ dist x e = Icosa.circumradius * M.d + b) :
    M.RadialSteps (2*(Icosa.circumradius*M.d)+b) := by
  intro x c hc
  obtain ⟨y,e,he,xy,cy,xe⟩ := step x c hc
  refine ⟨y,e,he,reciprocal_radial_distance hb (mul_pos Icosa.circumradius_pos M.positive)
    (M.hub_radius hs hc) (M.hub_radius hs he) xy cy xe,?_,?_⟩
  · rw [dist_comm,xe]; ring
  · rw [cy]; ring

theorem radial_exclusion (hs : M.UnitSides) {b : ℝ} (h : M.d ≤ b)
    (hsep : ∀ x y c d, M.Hub x c → M.Hub y d → c ≠ d → b ≤ dist x y)
    (step : ∀ x c, M.Hub x c → ∃ y e, M.Hub y e ∧ dist x y = b ∧
      dist c y = Icosa.circumradius * M.d + b ∧ dist x e = Icosa.circumradius * M.d + b) :
    False := by
  have hb := M.positive.trans_le h
  have hr := mul_pos Icosa.circumradius_pos M.positive
  obtain ⟨x,y,c,e,hc,he,hne,hlt⟩ :=
    M.radial_near hs (by linarith : 0 < 2*(Icosa.circumradius*M.d)+b)
      (M.hub_radial_steps hs hb step)
  have lo := M.hub_separation hs hc he h (fun z w hz hw => hsep z w c e hz hw hne)
  linarith only [lo,hlt,hb,mul_lt_mul_of_pos_right Icosa.circumradius_upper M.positive,M.positive]

theorem hub_axial (hs : M.UnitSides) {x c : E} (hc : M.Hub x c)
    {F : E ≃ᵢ E} (hf : F x = 0) (hk : F '' cluster M.X (coveringRadius M.X) x = M.K) :
    Axial (F c) := by
  obtain ⟨p,_,_,he⟩ := M.hub_frame hs hc hf hk
  rw [he]
  simp [Axial,pairCenter,icoPole]

theorem hub_double_distance (hs : M.UnitSides) {x c e : E} (hc : M.Hub x c) (he : M.Hub x e)
    (hne : c ≠ e) : dist e c = 2*(Icosa.circumradius*M.d) := by
  obtain ⟨F,hf,hk⟩ := M.frames x hc.1
  have ac := M.hub_axial hs hc hf hk
  have ae := M.hub_axial hs he hf hk
  have hl := three_on_line (F e 2) (F c 2)
  rw [← axial_distance ae ac,← axial_norm ae,← axial_norm ac,← hf,F.dist_eq,F.dist_eq,F.dist_eq,
    dist_comm e x,dist_comm c x,M.hub_radius hs he,M.hub_radius hs hc] at hl
  rcases hl with hh|hh|hh <;> linarith only [hh,dist_pos.mpr hne.symm]

theorem noShort_hub_unique (hs : M.UnitSides) (h : M.NoShort)
    {x c e : E} (hc : M.Hub x c) (he : M.Hub x e) : c = e := by
  by_contra hn
  obtain ⟨F,hf,hk⟩ := M.frames x hc.1
  obtain ⟨p,hp,ap,ep⟩ := M.hub_frame hs hc hf hk
  obtain ⟨q,hq,aq,eq⟩ := M.hub_frame hs he hf hk
  have step : M.RadialSteps (2*(Icosa.circumradius*M.d)) := by
    intro z u hu
    obtain ⟨G,hg,hl⟩ := M.frames z hu.1
    have a : icoCenter G p ≠ icoCenter G q :=
      fun w => hn (F.injective (ep.trans ((G.symm.injective w).trans eq.symm)))
    have aux (v : E) (hv : M.Hub z v) (ne : u ≠ v) :
        ∃ w b, M.Hub w b ∧ dist b u = 2*(Icosa.circumradius*M.d) ∧
          dist b z = 2*(Icosa.circumradius*M.d) - Icosa.circumradius*M.d ∧
          dist u w = 2*(Icosa.circumradius*M.d) - Icosa.circumradius*M.d := by
      refine ⟨z,v,hv,M.hub_double_distance hs hu hv ne,?_,?_⟩
      · rw [dist_comm,M.hub_radius hs hv];ring
      · rw [dist_comm,M.hub_radius hs hu];ring
    by_cases e : u = icoCenter G p
    · exact aux _ (M.hub_at hs hg hl hq aq) (e ▸ a)
    · exact aux _ (M.hub_at hs hg hl hp ap) e
  have hr := mul_pos Icosa.circumradius_pos M.positive
  obtain ⟨z,w,u,v,hu,hv,ne,lt⟩ := M.radial_near hs (by linarith : 0 < 2*(Icosa.circumradius*M.d)) step
  have sep (a b : E) (ha : M.Hub a u) (hb : M.Hub b v) : M.d ≤ dist a b := by
    by_cases ab : a = b
    · subst b
      have hh := M.hub_double_distance hs ha hb ne
      rw [dist_comm] at hh
      linarith only [hr,lt,hh]
    · exact M.noShort_separation h hb.1 ha.1 ab
  have lo := M.hub_separation hs hu hv le_rfl sep
  linarith only [lo,lt,mul_lt_mul_of_pos_right Icosa.circumradius_upper M.positive,M.positive]

theorem dimer_hub_unique (hs : M.UnitSides) (h : M.Dimer)
    {x c e : E} (hc : M.Hub x c) (he : M.Hub x e) : c = e := by
  obtain ⟨F,hf,hk⟩ := M.frames x hc.1
  obtain ⟨p,hp,ap,ep⟩ := M.hub_frame hs hc hf hk
  obtain ⟨q,hq,aq,eq⟩ := M.hub_frame hs he hf hk
  obtain ⟨i,hi⟩ := M.dimer_single_ring hs h hp hq ap aq
  change (turn^[i.val]) p = q at hi
  apply F.injective
  rw [ep,eq,← hi,icoPole_iterate]

theorem outward_distance (hs : M.UnitSides) {x c y : E} (hc : M.Hub x c)
    {F : E ≃ᵢ E} (hf : F x = 0) (hk : F '' cluster M.X (coveringRadius M.X) x = M.K)
    (ha : Axial (F y)) (ho : ∀ p, M.UnitSite p → ¬ Axial p → F y 2*p 2 < 0) :
    dist c y = Icosa.circumradius * M.d + dist x y := by
  obtain ⟨p,hp,ap,ep⟩ := M.hub_frame hs hc hf hk
  have aa := M.hub_axial hs hc hf hk
  have hm := ho p hp ap
  have hn : F y 2 * F c 2 < 0 := by
    have he : F c 2 = (2:ℝ)⁻¹ * ((3+2*cos72)*p 2) := by
      rw [ep]
      simp [pairCenter,icoPole]
    rw [he]
    linarith only [hm,mul_neg_of_pos_of_neg cos72_pos hm]
  rw [← M.hub_radius hs hc, ← F.dist_eq c y, ← F.dist_eq x c,← F.dist_eq x y,
    hf,dist_comm (0:E) (F c),dist_comm (0:E) (F y),axial_distance aa ha,axial_norm aa,axial_norm ha]
  rcases mul_neg_iff.mp hn with ⟨a,b⟩|⟨a,b⟩
  · rw [abs_of_neg (by linarith : F c 2-F y 2 < 0),abs_of_neg b,abs_of_pos a];ring
  · rw [abs_of_pos (by linarith : 0 < F c 2-F y 2),abs_of_pos b,abs_of_neg a];ring

theorem dimer_outward_distance (hs : M.UnitSides) (h : M.Dimer)
    {x c y : E} (hc : M.Hub x c) (hy : M.Partners x y) :
    dist c y = Icosa.circumradius*M.d + dist x y := by
  obtain ⟨F,hf,hk⟩ := M.frames x hc.1
  have ha := (M.realizes_short hc.1 hf hk y).mpr
    ⟨hy.2.1,hy.2.2.1.symm,by rw [dist_comm];exact hy.2.2.2⟩
  have ax := M.short_axis _ ha.1 ha.2.2
  apply M.outward_distance hs hc hf hk ax
  intro p hp _
  by_contra! hn
  have ht := (M.unit_partner_height h ha hp).1
  have hz := M.contact_height hs hp
  have hd := dist_pos.mpr ha.2.1
  rw [div_le_iff₀ hd,mul_comm (p 2),← abs_of_nonneg hn,abs_mul,← axial_norm ax] at ht
  have he : |p 2| ≤ dist (F y) 0 / 2 := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [ht]
  linarith only [hz,he,ha.2.2]

theorem hub_exists (hs : M.UnitSides) {x : E} (hx : x ∈ M.X) : ∃ c, M.Hub x c := by
  obtain ⟨F,hf,hk⟩ := M.frames x hx
  obtain ⟨p,hp,ap,dp⟩ := M.witness
  exact ⟨_,M.hub_at hs hf hk (p := p) ⟨hp,dp⟩ ap⟩

theorem dimer_unit_sides_impossible (hs : M.UnitSides) (h : M.Dimer) : False := by
  obtain ⟨a,ha,_⟩ := (show ∃! a, M.Short a from h)
  have hd := M.positive
  have hb := dist_pos.mpr ha.2.1
  have hr := mul_pos Icosa.circumradius_pos hd
  have step (x c : E) (hc : M.Hub x c) :
      ∃ y e, M.Hub y e ∧ dist x y = dist a 0 ∧
        dist c y = Icosa.circumradius*M.d + dist a 0 ∧ dist x e = Icosa.circumradius*M.d + dist a 0 := by
    obtain ⟨F,hf,hk⟩ := M.frames x hc.1
    have hy := (M.realizes_short hc.1 hf hk (F.symm a)).mp (by rw [F.apply_symm_apply];exact ha)
    have hx : M.Partners x (F.symm a) :=
      ⟨hc.1,hy.1,hy.2.1.symm,by rw [dist_comm];exact hy.2.2⟩
    obtain ⟨e,he⟩ := M.hub_exists hs hy.1
    have hh : dist x (F.symm a) = dist a 0 := by rw [← F.dist_eq,hf,F.apply_symm_apply,dist_comm]
    exact ⟨_,_,he,hh,by rw [M.dimer_outward_distance hs h hc hx,hh],
      by rw [dist_comm x e,M.dimer_outward_distance hs h he (M.partners_symm hx),
        dist_comm (F.symm a) x,hh]⟩
  obtain ⟨x,y,c,e,hc,he,ne,lt⟩ := M.radial_near hs (by linarith :
      0 < 2*(Icosa.circumradius*M.d)+dist a 0) (M.hub_radial_steps hs hb step)
  have sep (z w : E) (hz : M.Hub z c) (hw : M.Hub w e) : M.d ≤ dist z w := by
    by_contra! sh
    have nz : z ≠ w := by rintro rfl; exact ne (M.dimer_hub_unique hs h hz hw)
    have link : M.Partners z w := ⟨hz.1,hw.1,nz,sh⟩
    have ll := M.partners_length h ha link
    have la := M.dimer_outward_distance hs h hz link
    have lb := M.dimer_outward_distance hs h hw (M.partners_symm link)
    rw [ll] at la
    rw [dist_comm e z,dist_comm w z,ll] at lb
    have eq := reciprocal_radial_distance hb hr (M.hub_radius hs hz) (M.hub_radius hs hw)
      ll la lb
    rw [dist_comm e c] at eq
    linarith only [lt,eq,hb,hr]
  have low := M.hub_separation hs hc he le_rfl sep
  linarith only [low,lt,ha.2.2,hd,mul_lt_mul_of_pos_right Icosa.circumradius_upper hd]

end Fivefold.Model
