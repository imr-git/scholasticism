import Batteries.Tactic.Classical
import Aesop

namespace Suarez.Accidents

/-- DM XLVIII.1 §§14–20. An action is the producing of an effect by a particular agent. Dependence on
    that agent is essential to the production. A resulting quality can continue to exist when the agent
    stops acting, which distinguishes the quality from its production. -/
theorem dm_48_1_action_as_dependence {Entity : Type u}
    (actionOf flowsFrom intrinsicallyRefers independentOfSource : Entity → Entity → Prop)
    (a c q : Entity)
    (production_has_source : actionOf a c → flowsFrom a c)
    (source_is_essential : flowsFrom a c → intrinsicallyRefers a c)
    (independent_existence_test : independentOfSource q c → ¬ intrinsicallyRefers q c)
    : actionOf a c ∧ independentOfSource q c → (a ≠ q) := by
  classical
  aesop

/-- DM XLVIII.2 §§8–19, 21–25. An agent can produce a state that remains in the agent, as in thinking.
    The resulting state and the agent’s producing it play different roles. The dependence involved in
    producing it counts as action even though nothing passes to an external recipient. -/
theorem dm_48_2_immanent_action_has_term {Process : Type u} {Outcome : Type v}
    (remainsInAgent : Outcome → Prop)
    (categoricalAction : Process → Prop)
    (productionWithinAgent produces hasOutcome : Process → Outcome → Prop)
    (a : Process)
    (q : Outcome)
    (internal_outcome : productionWithinAgent a q → produces a q ∧ remainsInAgent q)
    (production_and_result : produces a q → hasOutcome a q ∧ categoricalAction a)
    : productionWithinAgent a q → hasOutcome a q ∧ categoricalAction a ∧ remainsInAgent q := by
  classical
  aesop

/-- DM XLVIII.3 §§10–11, 15–22. The identity of an individual action depends on both its source and its
    particular outcome. Its kind depends principally on the kind of outcome. Suárez thinks a difference
    of agent alone probably makes no difference in kind where the complete outcomes and their natural
    modes of production agree. -/
theorem dm_48_3_specification_by_terminus {Action : Type u}
    (sameKindOfOutcome sameNaturalModeOfProduction sameSpecificationOfOutcome differentActionKinds
        distinctSources sameIndividualAction sameSource sameParticularOutcome : Action → Action → Prop)
    (a b : Action)
    (sameness_of_outcome : sameKindOfOutcome a b ∧ sameNaturalModeOfProduction a b →
        sameSpecificationOfOutcome a b)
    (kind_depends_on_outcome : differentActionKinds a b → ¬ sameSpecificationOfOutcome a b)
    (sources_differ : distinctSources a b)
    (identity_requires_source : sameIndividualAction a b → sameSource a b ∧ sameParticularOutcome a b)
    (distinct_sources : distinctSources a b → ¬ sameSource a b)
    : (sameKindOfOutcome a b ∧ sameNaturalModeOfProduction a b → distinctSources a b ∧ ¬ differentActionKinds
        a b) ∧ (¬ sameIndividualAction a b) := by
  classical
  aesop

/-- DM XLVIII.4 §§10–16. In creation, a cause can produce a subsisting thing without working on a prior
    recipient. A prior bearer is therefore no general condition on action. Where the outcome is a
    feature of an existing subject, the productive change occurs in that subject. -/
theorem dm_48_4_creation_without_recipient {Entity : Type u}
    (creation realAction requiresPriorRecipient everyActionNeedsRecipient : Entity → Prop)
    (producesFeatureInBearer dependsOnOutcome inheresIn receivedIn : Entity → Entity → Prop)
    (a q t s : Entity)
    (creation_without_subject : creation a → realAction a ∧ ¬ requiresPriorRecipient a)
    (universal_recipient_test : everyActionNeedsRecipient a → (realAction a → requiresPriorRecipient a))
    (particular_production : producesFeatureInBearer q t → dependsOnOutcome q t)
    (subject_of_result : dependsOnOutcome q t ∧ inheresIn t s → receivedIn q s)
    : (creation a → realAction a ∧ ¬ everyActionNeedsRecipient a) ∧ (producesFeatureInBearer q t ∧ inheresIn
        t s → receivedIn q s) := by
  classical
  aesop

/-- DM XLVIII.5 §§1–4. An individual counts as acting because it exercises an active capacity. An effect
    produced in a recipient also grounds a description of that recipient as undergoing a change.
    Creation supplies a case in which agency requires neither a pre-existing recipient nor motion in
    matter. -/
theorem dm_48_5_denominating_the_agent {Process : Type u} {Bearer : Type v}
    (individualAgent : Bearer → Prop)
    (derivedFromAgent creation action presupposesMatter allActionNeedsMatter : Process → Prop)
    (producesThrough : Process → Bearer → Prop)
    (exercisesPower : Bearer → Process → Prop)
    (beingProducedIn receivedInBearer bearerUndergoesChange : Process → Bearer → Prop)
    (a : Process)
    (s p : Bearer)
    (productive_role : producesThrough a s → exercisesPower s a)
    (agent_of_exercise : exercisesPower s a → individualAgent s)
    (received_production : beingProducedIn a p → derivedFromAgent a ∧ receivedInBearer a p)
    (passive_description : derivedFromAgent a ∧ receivedInBearer a p → bearerUndergoesChange a p)
    (creation_without_matter : creation a → action a ∧ ¬ presupposesMatter a)
    (matter_requirement : allActionNeedsMatter a → (action a → presupposesMatter a))
    : (producesThrough a s → individualAgent s) ∧ (beingProducedIn a p → bearerUndergoesChange a p) ∧
        (creation a → ¬ allActionNeedsMatter a) := by
  classical
  aesop

/-- DM XLVIII.6 §§2–10. Bringing a substance into existence from a prior subject counts as generation.
    Bringing one into existence without such a subject counts as creation. Producing a feature can take
    place within the agent or in another subject. Suárez thinks the common description of all these
    cases as action is plausibly analogical. -/
theorem dm_48_6_classes_of_production {Production : Type u}
    (production productionOfSubstance productionOfFeature creation generation withinAgent inAnotherBearer :
        Production → Prop)
    (a : Production)
    (two_sorts_of_outcome : production a → productionOfSubstance a ∨ productionOfFeature a)
    (production_of_substance : productionOfSubstance a → creation a ∨ generation a)
    (production_of_feature : productionOfFeature a → withinAgent a ∨ inAnotherBearer a)
    : production a → (creation a ∨ generation a) ∨ withinAgent a ∨ inAnotherBearer a := by
  classical
  aesop

end Suarez.Accidents
