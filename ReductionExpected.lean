module

public import WeakFivefold.Branches

@[expose] public section

/-! Independently stated and proved reference for the reduction only.
No import of WeakFivefold.Reduction or the umbrella module. -/
namespace Fivefold

theorem branch_equivalence : WeakFivefold ↔
    (∀ M : Model, ¬ M.NoShort) ∧ (∀ M : Model, ¬ M.BothRays) ∧ (∀ M : Model, ¬ M.Dimer) := by
  constructor
  · intro h
    have impossible (M : Model) : False := by
      obtain ⟨x, hx⟩ := M.delone.nonempty
      exact h M.X M.delone M.congruent x hx (M.bad_point hx)
    exact ⟨fun M _ => impossible M, fun M _ => impossible M, fun M _ => impossible M⟩
  · rintro ⟨hn, hb, hd⟩ X d c x hx rot
    obtain ⟨M⟩ := model_of_bad_point d c hx rot
    rcases M.trichotomy with h | h | h
    · exact hn M h
    · exact hb M h
    · exact hd M h

end Fivefold
