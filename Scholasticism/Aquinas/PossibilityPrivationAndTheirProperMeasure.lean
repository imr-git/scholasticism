import Scholasticism.Aquinas.SimultaneityAndTheCausalityOfKnowledge

namespace Aquinas.Prima

/-- ST I. 14.9, arg. 1 Truth and present existence. -/
theorem the_objection_from_truth_and_being_requires_truth_to_entail_present_actuality
    (Kind : Type)
    (absent : Kind)
    (known trueOfObject actualNow : Kind → Prop)
    (veracity : ∀ x, known x → trueOfObject x)
    (restriction : ∀ x, trueOfObject x → actualNow x)
    (absence : ¬ actualNow absent)
    : ¬ known absent := fun h => absence (restriction _ (veracity _ h))

/-- ST I. 14.9, arg. 2 The ground of likeness. -/
theorem excluding_all_likeness_in_a_nonactual_case_would_exclude_its_knowledge
    (Kind : Type)
    (candidate : Kind)
    (known bearsLikeness actualNow : Kind → Prop)
    (similarity : ∀ x, known x → bearsLikeness x)
    (restriction : ∀ x, ¬ actualNow x → ¬ bearsLikeness x)
    (absence : ¬ actualNow candidate)
    : ¬ known candidate := fun h => restriction _ absence (similarity _ h)

/-- ST I. 14.9, arg. 3 The scope of productive knowledge. -/
theorem making_every_object_of_knowledge_a_product_would_exclude_the_never_actual
    (Kind : Type)
    (possibleCase : Kind)
    (known produced everActual : Kind → Prop)
    (extension : ∀ x, known x → produced x)
    (effect : ∀ x, produced x → everActual x)
    (unrealized : ¬ everActual possibleCase)
    : ¬ known possibleCase := fun h => unrealized (effect _ (extension _ h))

/-- ST I. 14.9, s. c. The God in whom Abraham believed. -/
theorem the_call_that_gives_life_supplies_a_case_known_before_its_present_realization
    (Kind : Type)
    (promised : Kind)
    (called known actualNow : Kind → Prop)
    (promise : called promised ∧ ¬ actualNow promised)
    (knowledge : ∀ x, called x → known x)
    : ∃ x, known x ∧ ¬ actualNow x := ⟨promised,knowledge _ promise.1,promise.2⟩

/-- ST I. 14.9, co. Vision and simple intelligence. -/
theorem a_past_or_future_actuality_and_a_never_realized_possibility_belong_to_distinct_modes_of_knowledge
    (Person Kind : Type)
    (event alternative : Person)
    (anotherTime now : Kind)
    (actualAt : Person → Kind → Prop)
    (possible seen conceived : Person → Prop)
    (scope : ∀ x t, actualAt x t → seen x)
    (intelligence : ∀ x, possible x → conceived x)
    (visionPresence : ∀ x, seen x → (∃ t, actualAt x t))
    (timeCase : actualAt event anotherTime ∧ ¬ actualAt event now)
    (never : possible alternative ∧ (∀ t, ¬ actualAt alternative t))
    : (seen event ∧ ¬ actualAt event now) ∧ conceived alternative ∧ ¬ seen alternative := by
  have partition := vision_and_simple_intelligence Person Kind actualAt possible seen conceived scope intelligence visionPresence
  exact ⟨⟨partition.1 _ _ timeCase.1,timeCase.2⟩,partition.2 _ never.1 never.2⟩

/-- ST I. 14.9, ad 1 The truth of a modal predication. -/
theorem a_true_attribution_of_potency_need_not_be_a_true_attribution_of_current_actuality
    (Kind : Type)
    (possibleCase : Kind)
    (potential actualNow trueAsPossible trueAsActual : Kind → Prop)
    (caseModal : potential possibleCase ∧ ¬ actualNow possibleCase)
    (possibility : ∀ x, trueAsPossible x ↔ potential x)
    (actuality : ∀ x, trueAsActual x ↔ actualNow x)
    : trueAsPossible possibleCase ∧ ¬ trueAsActual possibleCase := ⟨(possibility _).2 caseModal.1,fun h => caseModal.2 ((actuality _).1 h)⟩

/-- ST I. 14.9, ad 2 A likeness appropriate to potency. -/
theorem the_likeness_present_in_a_real_capacity_can_ground_knowledge_of_its_unactualized_effect
    (Kind : Type)
    (candidate : Kind)
    (presentInPower bearsLikeness knownInPower actuallyExists : Kind → Prop)
    (capacity : presentInPower candidate ∧ ¬ actuallyExists candidate)
    (likeness : ∀ x, presentInPower x → bearsLikeness x)
    (knowledge : ∀ x, bearsLikeness x → knownInPower x)
    : knownInPower candidate ∧ ¬ actuallyExists candidate := ⟨knowledge _ (likeness _ capacity.1),capacity.2⟩

/-- ST I. 14.9, ad 3 Possibility, willing and permission. -/
theorem knowledge_of_an_unwilled_and_unpermitted_possible_need_not_issue_in_an_actual_event
    (Kind : Type)
    (candidate : Kind)
    (knownPossible willed permitted happens : Kind → Prop)
    (alternative : knownPossible candidate ∧ ¬ willed candidate ∧ ¬ permitted candidate)
    (governance : ∀ x, happens x → willed x ∨ permitted x)
    : knownPossible candidate ∧ ¬ happens candidate := ⟨alternative.1,fun h => (governance _ h).elim alternative.2.1 alternative.2.2⟩

/-- ST I. 14.10, arg. 1 Aristotle on apprehending privations. -/
theorem the_objection_applies_the_need_for_receptive_potency_to_every_knowledge_of_a_privation
    (Kind : Type)
    (god : Kind)
    (knowsEvil knowsPrivation potentiallyReceives : Kind → Prop)
    (privation : ∀ x, knowsEvil x → knowsPrivation x)
    (allModes : ∀ x, knowsPrivation x → potentiallyReceives x)
    (pure : ¬ potentiallyReceives god)
    : ¬ knowsEvil god := fun h => pure (allModes _ (privation _ h))

/-- ST I. 14.10, arg. 2 Two proposed directions of causality. -/
theorem a_dichotomy_of_causal_directions_would_exclude_knowledge_of_an_evil_caused_by_neither_route
    (Kind : Type)
    (evil : Kind)
    (known causedByKnowledge causesKnowledge : Kind → Prop)
    (dichotomy : ∀ x, known x → causedByKnowledge x ∨ causesKnowledge x)
    (exclusions : ¬ causedByKnowledge evil ∧ ¬ causesKnowledge evil)
    : ¬ known evil := fun h => (dichotomy _ h).elim exclusions.1 exclusions.2

/-- ST I. 14.10, arg. 3 What it means to be contrary to God. -/
theorem the_objection_requires_a_direct_likeness_or_corruptive_contrary_in_the_divine_essence
    (Kind : Type)
    (evil : Kind)
    (knownByEssence resemblesEssence corruptivelyOpposesEssence : Kind → Prop)
    (direct : ∀ x, knownByEssence x → resemblesEssence x ∨ corruptivelyOpposesEssence x)
    (exclusions : ¬ resemblesEssence evil ∧ ¬ corruptivelyOpposesEssence evil)
    : ¬ knownByEssence evil := fun h => (direct _ h).elim exclusions.1 exclusions.2

/-- ST I. 14.10, arg. 4 Knowledge through another. -/
theorem the_rule_that_every_indirect_knowledge_is_imperfect_would_exclude_perfect_knowledge_of_evil
    (Kind : Type)
    (evil : Kind)
    (divinelyKnown knownThroughAnother imperfectlyKnown : Kind → Prop)
    (indirect : ∀ x, divinelyKnown x → knownThroughAnother x)
    (blanket : ∀ x, knownThroughAnother x → imperfectlyKnown x)
    (perfection : ∀ x, divinelyKnown x → ¬ imperfectlyKnown x)
    : ¬ divinelyKnown evil := fun h => perfection _ h (blanket _ (indirect _ h))

/-- ST I. 14.10, s. c. Sheol and destruction before the Lord. -/
theorem the_exposure_of_sheol_and_destruction_yields_an_instance_of_divine_access_to_what_is_feared
    (Kind : Type)
    (destruction : Kind)
    (exposed known : Kind → Prop)
    (scripture : exposed destruction)
    (disclosure : ∀ x, exposed x → known x)
    : ∃ x, exposed x ∧ known x := ⟨destruction,scripture,disclosure _ scripture⟩

/-- ST I. 14.10, co. Knowing darkness through light. -/
theorem perfect_knowledge_of_a_corruptible_good_reaches_its_possible_loss_through_that_good
    (Person Kind : Type)
    (fault : Person)
    (privationOf knownThrough : Person → Kind → Prop)
    (goodKnown : Kind → Prop)
    (evil : Person → Prop)
    (lack : ∀ x, evil x → (∃ g, goodKnown g ∧ privationOf x g))
    (contrast : ∀ x g, goodKnown g → privationOf x g → knownThrough x g)
    (faultCase : evil fault)
    : ∃ g, goodKnown g ∧ knownThrough fault g := evil_known_as_a_privation Person Kind privationOf knownThrough goodKnown evil lack contrast fault faultCase

/-- ST I. 14.10, ad 1 A point and the removal of division. -/
theorem knowledge_of_a_divisionless_point_by_removal_is_conditioned_on_the_human_mode_of_grasp
    (Kind : Type)
    (divineMind : Kind)
    (possessesGood knowsLoss deficient learnsByOwnDeficiency : Kind → Prop)
    (actual : possessesGood divineMind ∧ ¬ deficient divineMind)
    (access : ∀ x, possessesGood x → knowsLoss x)
    (passiveMode : ∀ x, learnsByOwnDeficiency x → deficient x)
    : knowsLoss divineMind ∧ ¬ learnsByOwnDeficiency divineMind := ⟨access _ actual.1,fun h => actual.2 (passiveMode _ h)⟩

/-- ST I. 14.10, ad 2 A third relation through the good. -/
theorem causing_the_good_through_which_an_evil_is_known_does_not_make_knowledge_cause_the_evil
    (Kind : Type)
    (good evil : Kind)
    (causesGood known : Kind → Prop)
    (privationOf : Kind → Kind → Prop)
    (positive : causesGood good ∧ ¬ causesGood evil)
    (loss : privationOf evil good)
    (route : ∀ x y, causesGood y → privationOf x y → known x)
    : known evil ∧ ¬ causesGood evil := ⟨route _ _ positive.1 loss,positive.2⟩

/-- ST I. 14.10, ad 3 Evil in the good it damages. -/
theorem opposition_to_a_created_effect_suffices_without_injury_to_the_divine_essence
    (Kind : Type)
    (essence effect evil : Kind)
    (known : Kind → Prop)
    (corrupts : Kind → Kind → Prop)
    (effectKnown : known effect)
    (location : corrupts evil effect ∧ ¬ corrupts evil essence)
    (opposed : ∀ x y, known y → corrupts x y → known x)
    : known evil ∧ ¬ corrupts evil essence := ⟨opposed _ _ effectKnown location.1,location.2⟩

/-- ST I. 14.10, ad 4 The proper account of a privation. -/
theorem having_a_good_in_the_definition_of_a_privation_excludes_an_independent_positive_account
    (Kind : Type)
    (evil : Kind)
    (isPrivation hasIndependentAccount knowableByItself : Kind → Prop)
    (caseEvil : isPrivation evil)
    (definition : ∀ x, isPrivation x → ¬ hasIndependentAccount x)
    (direct : ∀ x, knowableByItself x → hasIndependentAccount x)
    : ¬ knowableByItself evil := fun h => definition _ caseEvil (direct _ h)

end Aquinas.Prima
