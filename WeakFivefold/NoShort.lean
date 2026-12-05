module

public import WeakFivefold.RingEnd
public import WeakFivefold.ExternalBound
public import WeakFivefold.ExternalFive
public import WeakFivefold.HubExclusion

@[expose] public section

namespace Fivefold.Model

/-- Exclude the last case by constructing five incompatible exterior centers. -/
theorem no_short (M : Model) : ¬ M.NoShort := by
  intro hn
  have hs : M.UnitSides := fun {_} hp ap => M.noShort_unit_side hn hp ap
  obtain ⟨s,h1,h2,x,c,hc,D,hd,he,hf⟩ := M.external_five hs hn (M.noShort_hub_unique hs hn)
  exact M.external_five_impossible hs h1 h2 hc D hd he hf

end Fivefold.Model
