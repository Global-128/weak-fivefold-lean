module

public import WeakFivefold.ColumnCharts
public import WeakFivefold.Reduction

@[expose] public section

noncomputable section
namespace Fivefold.Model
open Fivefold.Coordinates Fivefold.Cycle

/-- C1. A common marked cluster in a counterexample cannot have short sites
on both open rays of the chosen axis. -/
theorem no_both_rays (M : Model) : ¬ M.BothRays := by
  intro h
  obtain ⟨R,p,g,hp,ap,ha,least⟩ := selected_ring h
  obtain ⟨x,hx⟩ := M.delone.nonempty
  obtain ⟨A,y,hy,ay,ht⟩ := marked_ring hp ap x hx R ha
  obtain ⟨sites,_,data⟩ := pentagon_sites A g hy ay ht
  have hex (i : Fin 5) : ∃ (v : View R) (C : Chart M v x (sites i)),
      C.rightPoint = sites (Cycle.next i) ∧ C.leftPoint = sites (Cycle.prev i) ∧
      v.V = longitude v.b := by
    obtain ⟨hu,hn,hh,hr,hl,he⟩ := data i
    exact column_vertex_chart h hx g least hu hn hh hr hl he
  choose views C hc using hex
  exact column_chart_obstruction h hx hp ap ha C (fun i => (hc i).1)
    (fun i => (hc i).2.1) g.longitude_eq (fun i => (hc i).2.2)

end Fivefold.Model

namespace Fivefold

/-- Only the zero-neighbor and the unique-neighbor exclusions remain. -/
theorem two_case_equivalence : WeakFivefold ↔
    (∀ M : Model, ¬ M.NoShort) ∧ (∀ M : Model, ¬ M.Dimer) := by
  rw [branch_equivalence]
  exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,Model.no_both_rays,h.2⟩⟩

end Fivefold
