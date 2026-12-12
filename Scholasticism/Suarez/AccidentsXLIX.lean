import Batteries.Tactic.Classical
import Aesop

namespace Suarez.Accidents

/-- DM XLIX.1 §§3–10. One change can be described from the side of the agent that brings it about and
    from the side of the subject that undergoes it. These are the categories traditionally called action
    and passion. Where the dependence is one, the two descriptions pick out the same event. -/
theorem dm_49_1_one_change_two_respects {Dependence : Type u} {Change : Type v}
    (fromAgent underActiveAccount receivedBySubject underPassiveAccount : Change → Prop)
    (dependenceFor : Dependence → Change → Prop)
    (action : Dependence)
    (change : Change)
    (passion : Dependence)
    (same_change : dependenceFor action change ∧ dependenceFor passion change)
    (unique_dependence : ∀ u v, dependenceFor u change ∧ dependenceFor v change → (u = v))
    (active_description : fromAgent change → underActiveAccount change)
    (passive_description : receivedBySubject change → underPassiveAccount change)
    (produced_and_received : fromAgent change ∧ receivedBySubject change)
    : (action = passion) ∧ underActiveAccount change ∧ underPassiveAccount change := by
  classical
  aesop

/-- DM XLIX.2 §§9–15, 19–21. Change understood as the realization of a capacity in a subject has the
    same positive basis as that subject’s undergoing the change. Descriptions can still differ in
    whether they mention the agent or emphasize succession. -/
theorem dm_49_2_motion_as_received_change {Change : Type u}
    (changeFullyConsidered realizationOfCapacityForChange changeAsUndergone motionConsideredAbstractly
        canOmitAgentInConcept undergoingFullyConsidered involvesReceptionFromAgent : Change → Prop)
    (m : Change)
    (change_in_subject : changeFullyConsidered m ↔ realizationOfCapacityForChange m)
    (reception_in_subject : changeAsUndergone m ↔ realizationOfCapacityForChange m)
    (abstract_description : motionConsideredAbstractly m → canOmitAgentInConcept m)
    (full_description : undergoingFullyConsidered m → involvesReceptionFromAgent m)
    : (changeFullyConsidered m ↔ changeAsUndergone m) ∧ ((motionConsideredAbstractly m →
        canOmitAgentInConcept m) ∧ (undergoingFullyConsidered m → involvesReceptionFromAgent m)) := by
  classical
  aesop

/-- DM XLIX.3 §§4–12. Undergoing a productive change requires that production actually be received in a
    subject. A resulting feature can sometimes persist apart from its former bearer. The original event
    of undergoing change ends when actual reception ends. -/
theorem dm_49_3_passion_requires_actual_inherence {Candidate : Type u}
    (passion receivedProduction actuallyInheres mereAptitude : Candidate → Prop)
    (p : Candidate)
    (undergone_production : passion p → receivedProduction p)
    (actual_reception : receivedProduction p → actuallyInheres p)
    (unexercised_capacity : mereAptitude p → ¬ actuallyInheres p)
    : mereAptitude p → ¬ passion p := by
  classical
  aesop

/-- DM XLIX.4 §§2–12. Both instantaneous and extended changes can be undergone. A difference in speed
    due solely to the agent leaves the kind of change open. When the outcomes themselves require
    different modes of production, that intrinsic difference can distinguish kinds. -/
theorem dm_49_4_succession_and_species {Change : Type u}
    (onlyAgentDeterminesRate sameKindOfOutcome differentKindDueToRate intrinsicallyDifferentOutcomes
        differentKinds : Change → Change → Prop)
    (a b : Change)
    (variation_due_to_agent : onlyAgentDeterminesRate a b → sameKindOfOutcome a b)
    (common_outcome : sameKindOfOutcome a b → ¬ differentKindDueToRate a b)
    (intrinsic_difference : intrinsicallyDifferentOutcomes a b → differentKinds a b)
    : (onlyAgentDeterminesRate a b → ¬ differentKindDueToRate a b) ∧ (intrinsicallyDifferentOutcomes a b →
        differentKinds a b) := by
  classical
  aesop

end Suarez.Accidents
