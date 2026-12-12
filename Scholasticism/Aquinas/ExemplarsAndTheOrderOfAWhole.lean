import Scholasticism.Aquinas.StatementsTensesAndPracticalKnowledge

namespace Aquinas.Prima

/-- ST I. 15.1, arg. 1 Does the knower consult an idea?. -/
theorem the_objection_from_dionysius_excludes_ideas_only_if_their_role_and_location_are_restricted
    (Kind : Type)
    (divineIdea : Kind)
    (servesAsMedium relevantIdea : Kind → Prop)
    (restriction : ∀ x, relevantIdea x → servesAsMedium x)
    (denial : ¬ servesAsMedium divineIdea)
    : ¬ relevantIdea divineIdea := fun h => denial (restriction _ h)

/-- ST I. 15.1, arg. 2 Self-knowledge and knowing another. -/
theorem the_objection_transfers_the_absence_of_a_divine_self_exemplar_to_every_creature_known_in_god
    (Kind : Type)
    (god creature : Kind)
    (knownIn : Kind → Kind → Prop)
    (hasIdea : Kind → Prop)
    (reference : knownIn creature god)
    (self : ¬ hasIdea god)
    (transfer : ∀ x, knownIn x god → (hasIdea x → hasIdea god))
    : ¬ hasIdea creature := fun h => self (transfer _ reference h)

/-- ST I. 15.1, arg. 3 Is another principle needed?. -/
theorem sufficiency_of_the_essence_excludes_an_additional_principle_only_under_a_distinctness_assumption
    (Kind : Type)
    (essence : Kind)
    (neededIdea operative : Kind → Prop)
    (sufficiency : ∀ x, operative x → x = essence)
    (alleged : ∀ x, neededIdea x → operative x ∧ x ≠ essence)
    : ¬ (∃ x, neededIdea x) := fun ⟨x,h⟩ => (alleged _ h).2 (sufficiency _ (alleged _ h).1)

/-- ST I. 15.1, s. c. Augustine on wisdom and ideas. -/
theorem augustines_condition_on_wisdom_requires_an_intelligible_exemplar_for_a_wise_knower
    (Person Kind : Type)
    (sage : Person)
    (wise : Person → Prop)
    (idea : Kind → Prop)
    (grasps : Person → Kind → Prop)
    (wisdom : wise sage)
    (necessity : ∀ p, wise p → (∃ f, idea f ∧ grasps p f))
    : ∃ f, idea f ∧ grasps sage f := necessity _ wisdom

/-- ST I. 15.1, co. The builder’s plan and the world. -/
theorem an_intentionally_produced_world_has_a_model_in_the_intelligent_agent
    (Person Kind : Type)
    (world : Person)
    (intentional : Person → Prop)
    (inMind resembles : Person → Kind → Prop)
    (creation : intentional world)
    (design : ∀ x, intentional x → (∃ f, inMind x f))
    (endRule : ∀ x f, intentional x → inMind x f → resembles x f)
    : ∃ f, inMind world f ∧ resembles world f := an_intentional_work_has_an_exemplar Person Kind world intentional inMind resembles creation design endRule

/-- ST I. 15.1, co. Two relations of a form outside the object. -/
theorem an_exemplar_and_a_form_known_in_an_intellect_have_distinguishable_relations_to_the_work
    (Kind : Type)
    (built unbuilt : Kind)
    (conceived intendedForMaking executed : Kind → Prop)
    (cases : conceived built ∧ intendedForMaking built ∧ executed built)
    (alternative : conceived unbuilt ∧ ¬ executed unbuilt)
    : (∃ x, conceived x ∧ intendedForMaking x ∧ executed x) ∧ ¬ (∀ x, conceived x → executed x) := ⟨⟨built,cases⟩,fun h => alternative.2 (h _ alternative.1)⟩

/-- ST I. 15.1, ad 1 The denial concerns an external model. -/
theorem rejecting_a_separately_subsistent_model_leaves_an_intelligible_model_in_the_divine_mind
    (Kind : Type)
    (model : Kind)
    (conceivedInGod externalStandard subsistsSeparately : Kind → Prop)
    (internal : conceivedInGod model ∧ ¬ subsistsSeparately model)
    (condition : ∀ x, externalStandard x → subsistsSeparately x)
    : conceivedInGod model ∧ ¬ externalStandard model := ⟨internal.1,fun h => internal.2 (condition _ h)⟩

/-- ST I. 15.1, ad 2 A productive idea is relative to another. -/
theorem being_known_through_the_essence_does_not_make_god_his_own_work
    (Kind : Type)
    (god creature : Kind)
    (knownThroughEssence producedByEssence hasProductiveIdea : Kind → Prop)
    (knowledge : knownThroughEssence god ∧ knownThroughEssence creature)
    (asymmetry : ¬ producedByEssence god ∧ producedByEssence creature)
    (sense : ∀ x, hasProductiveIdea x ↔ producedByEssence x)
    : (knownThroughEssence god ∧ ¬ hasProductiveIdea god) ∧ knownThroughEssence creature ∧ hasProductiveIdea creature := ⟨⟨knowledge.1,fun h => asymmetry.1 ((sense _).1 h)⟩,knowledge.2,(sense _).2 asymmetry.2⟩

/-- ST I. 15.1, ad 3 What is added by calling the essence an idea?. -/
theorem the_divine_essence_itself_serves_as_the_likeness_of_its_effects
    (Person Kind : Type)
    (essence : Kind)
    (exemplarOf : Person → Kind)
    (represents : Kind → Person → Prop)
    (identity : ∀ x, exemplarOf x = essence)
    (likeness : ∀ x, represents essence x)
    : ∀ x, represents (exemplarOf x) x ∧ ¬ (exemplarOf x ≠ essence) := fun x => ⟨(identity x) ▸ likeness x,fun h => h (identity _)⟩

/-- ST I. 15.2, arg. 1 How can many be one?. -/
theorem distinct_ideas_would_split_the_essence_if_each_were_identical_to_it_in_the_same_respect
    (Kind : Type)
    (first second essence : Kind)
    (identity : first = essence ∧ second = essence)
    : first = second := identity.1.trans identity.2.symm

/-- ST I. 15.2, arg. 2 One art and many plans. -/
theorem a_comparison_with_one_art_or_one_wisdom_assumes_an_individuating_rule_common_to_means_and_contents
    (Kind : Type)
    (first second : Kind)
    (artFor : Kind → Kind)
    (singleArt : artFor first = artFor second)
    (transfer : ∀ x y, artFor x = artFor y → x = y)
    : first = second := transfer _ _ singleArt

/-- ST I. 15.2, arg. 3 Can time cause the eternal?. -/
theorem the_appeal_to_temporal_creatures_requires_them_to_cause_the_eternal_distinctions
    (Kind : Type)
    (creature comparison : Kind)
    (temporal eternal : Kind → Prop)
    (causes : Kind → Kind → Prop)
    (created : temporal creature)
    (eternalIdea : eternal comparison)
    (exclusion : ∀ x y, temporal x → eternal y → ¬ causes x y)
    : ¬ causes creature comparison := exclusion _ _ created eternalIdea

/-- ST I. 15.2, arg. 4 Created relations or additional real relations in God?. -/
theorem the_proposed_dilemma_excludes_eternal_ideal_relations_only_if_it_exhausts_the_kinds_of_relation
    (Kind : Type)
    (comparison : Kind)
    (explainsIdealPlurality temporalOnly additionalReal : Kind → Prop)
    (dilemma : ∀ r, explainsIdealPlurality r → temporalOnly r ∨ additionalReal r)
    (constraints : ¬ temporalOnly comparison ∧ ¬ additionalReal comparison)
    : ¬ explainsIdealPlurality comparison := fun h => (dilemma _ h).elim constraints.1 constraints.2

/-- ST I. 15.2, s. c. Augustine’s unformed forms. -/
theorem augustines_unchanging_reasons_explain_changeable_effects_without_originating_with_them
    (Person Kind : Type)
    (creature : Person)
    (reasonFor : Person → Kind)
    (beginsAndEnds : Person → Prop)
    (eternal unformed : Kind → Prop)
    (created : beginsAndEnds creature)
    (reasons : ∀ x, beginsAndEnds x → eternal (reasonFor x))
    (stability : ∀ f, eternal f → unformed f)
    : eternal (reasonFor creature) ∧ unformed (reasonFor creature) := ⟨reasons _ created,stability _ (reasons _ created)⟩

/-- ST I. 15.2, co. Army, general and arranged whole. -/
theorem an_intended_order_of_a_whole_requires_accounts_of_its_different_parts
    (Person Kind : Type)
    (first second whole : Person)
    (plan : Person → Kind)
    (partOf : Person → Person → Prop)
    (knowsPlan : Kind → Prop)
    (parts : partOf first whole ∧ partOf second whole)
    (differentRoles : plan first ≠ plan second)
    (wholeKnown : knowsPlan (plan whole))
    (analysis : ∀ x w, partOf x w → knowsPlan (plan w) → knowsPlan (plan x))
    : knowsPlan (plan first) ∧ knowsPlan (plan second) ∧ plan first ≠ plan second := ⟨analysis _ _ parts.1 wholeKnown,analysis _ _ parts.2 wholeKnown,differentRoles⟩

/-- ST I. 15.2, co. The one form by which, and the many accounts which, God understands. -/
theorem one_essence_can_be_considered_under_several_creaturely_modes_of_imitation
    (Person Kind : Type)
    (first second : Person)
    (mode : Person → Kind)
    (ideaOf : Kind → Person → Prop)
    (means : Person → Kind)
    (difference : mode first ≠ mode second)
    (exemplar : ∀ x, ideaOf (mode x) x)
    (oneEssence : means first = means second)
    : means first = means second ∧ (∃ f g, f ≠ g ∧ ideaOf f first ∧ ideaOf g second) := ⟨oneEssence,plural_exemplars_from_distinct_modes_of_imitation Person Kind first second mode ideaOf difference exemplar⟩

/-- ST I. 15.2, ad 1 How each idea is the essence. -/
theorem different_accounts_under_one_essence_invalidate_a_transfer_of_identity_from_means_to_content
    (Person Kind : Type)
    (first second : Person)
    (principle account : Person → Kind)
    (same : principle first = principle second)
    (different : account first ≠ account second)
    : ¬ (∀ x y, principle x = principle y → account x = account y) := fun h => different (h _ _ same)

/-- ST I. 15.2, ad 2 The house and the builder’s account of it. -/
theorem reflection_on_what_is_known_allows_the_artisan_to_know_its_conceived_form_as_a_form
    (Person Kind : Type)
    (house : Person)
    (conceivedPlan : Person → Kind)
    (knowsWork reflectsOnKnowing : Person → Prop)
    (knowsAsPlan : Kind → Prop)
    (act : knowsWork house ∧ reflectsOnKnowing house)
    (reflection : ∀ w, knowsWork w → reflectsOnKnowing w → knowsAsPlan (conceivedPlan w))
    : ∃ f, f = conceivedPlan house ∧ knowsAsPlan f := ⟨conceivedPlan _,rfl,reflection _ act.1 act.2⟩

/-- ST I. 15.2, ad 3 Who makes the comparison?. -/
theorem comparing_an_essence_with_a_temporal_effect_does_not_make_the_effect_the_cause_of_the_comparison
    (Kind : Type)
    (creature intellect comparison : Kind)
    (comparedWith causedBy : Kind → Kind → Prop)
    (reference : comparedWith comparison creature)
    (source : causedBy comparison intellect ∧ ¬ causedBy comparison creature)
    : causedBy comparison intellect ∧ ¬ (∀ x, comparedWith comparison x → causedBy comparison x) := ⟨source.1,fun h => source.2 (h _ reference)⟩

/-- ST I. 15.2, ad 4 Relations of reason and personal relations. -/
theorem an_understood_relation_in_god_supplies_the_case_omitted_from_the_dilemma
    (Kind : Type)
    (comparison : Kind)
    (understoodInGod solelyInCreature realPersonal : Kind → Prop)
    (caseRelation : understoodInGod comparison ∧ ¬ solelyInCreature comparison ∧ ¬ realPersonal comparison)
    : ¬ (∀ x, understoodInGod x → solelyInCreature x ∨ realPersonal x) := fun h => (h _ caseRelation.1).elim caseRelation.2.1 caseRelation.2.2

end Aquinas.Prima
