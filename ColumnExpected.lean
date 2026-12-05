module

public import WeakFivefold.ColumnCharts

@[expose] public section

/-! Independent statements and proof assembly for C1 and the resulting
two-case equivalence. This file does not import the candidate or Reduction. -/
namespace Fivefold
open Fivefold.Coordinates Fivefold.Cycle

theorem Model.no_both_rays (M : Model) : ¬ M.BothRays := by
  intro both
  obtain ⟨R,u,reg,hu,nu,scale,minimal⟩ := selected_ring both
  obtain ⟨x,hx⟩ := M.delone.nonempty
  obtain ⟨A,y,unit,off,height⟩ := marked_ring hu nu x hx R scale
  obtain ⟨p,_,H⟩ := pentagon_sites A reg unit off height
  have links (i : Fin 5) := column_vertex_chart both hx reg minimal
    (H i).1 (H i).2.1 (H i).2.2.1 (H i).2.2.2.1 (H i).2.2.2.2.1 (H i).2.2.2.2.2
  let v := fun i => Classical.choose (links i)
  let c : ∀ i, Chart M (v i) x (p i) :=
    fun i => Classical.choose (Classical.choose_spec (links i))
  have data (i : Fin 5) := Classical.choose_spec (Classical.choose_spec (links i))
  exact column_chart_obstruction both hx hu nu scale c (fun i => (data i).1)
    (fun i => (data i).2.1) reg.longitude_eq (fun i => (data i).2.2)

theorem two_case_equivalence : WeakFivefold ↔
    (∀ M : Model, ¬ M.NoShort) ∧ (∀ M : Model, ¬ M.Dimer) := by
  constructor
  · intro h
    have impossible (M : Model) : False := by
      obtain ⟨x,hx⟩ := M.delone.nonempty
      exact h M.X M.delone M.congruent x hx (M.bad_point hx)
    exact ⟨fun M _ => impossible M, fun M _ => impossible M⟩
  · rintro ⟨hn,hd⟩ X del con x hx rot
    obtain ⟨M⟩ := model_of_bad_point del con hx rot
    rcases M.trichotomy with a|b|c
    · exact hn M a
    · exact M.no_both_rays b
    · exact hd M c

end Fivefold
