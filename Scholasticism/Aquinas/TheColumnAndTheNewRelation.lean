import Scholasticism.Aquinas.AnalogicalNamingAndThePriorityOfItsTerms

namespace Aquinas.Prima

/-- ST I. 13.7, arg. 1 Lordship, power and the act of creating. -/
theorem the_eternity_of_divine_power_and_action_does_not_date_a_title_without_a_transfer_rule
    (Kind : Type)
    (lord creator : Kind)
    (groundedInEssence eternalTitle : Kind → Prop)
    (grounds : groundedInEssence lord ∧ groundedInEssence creator)
    (transfer : ∀ n, groundedInEssence n → eternalTitle n)
    : eternalTitle lord ∧ eternalTitle creator := ⟨transfer _ grounds.1,transfer _ grounds.2⟩

/-- ST I. 13.7, arg. 2 The analogy with becoming white. -/
theorem the_objection_interprets_every_new_description_as_an_intrinsic_becoming
    (Kind : Type)
    (newlyTrue : Kind → Prop)
    (divineChange : Prop)
    (changeRule : ∀ n, newlyTrue n → divineChange)
    (stable : ¬ divineChange)
    : ¬ (∃ n, newlyTrue n) := fun ⟨n,h⟩ => stable (changeRule _ h)

/-- ST I. 13.7, arg. 3 Everlasting love and temporal creation. -/
theorem jeremiahs_eternal_love_yields_eternal_lordship_only_if_all_relative_names_have_the_same_temporal_behavior
    (Kind : Type)
    (loves lord : Kind)
    (relative eternal : Kind → Prop)
    (jeremiah : relative loves ∧ eternal loves)
    (creation : relative lord)
    (uniform : ∀ x y, relative x → relative y → eternal x → eternal y)
    : eternal lord := uniform _ _ jeremiah.1 creation jeremiah.2

/-- ST I. 13.7, arg. 4 Where can the relation be?. -/
theorem the_dilemma_about_the_location_of_the_relation_needs_a_rule_against_denomination_from_a_correlative
    (inGod intrinsicToCreatureOnly denomByOpposite eternal : Prop)
    (alternatives : inGod ∨ intrinsicToCreatureOnly)
    (objection : intrinsicToCreatureOnly → denomByOpposite)
    (exclusion : ¬ denomByOpposite)
    (immutable : inGod → eternal)
    : eternal := alternatives.elim immutable (fun h => False.elim (exclusion (objection h)))

/-- ST I. 13.7, arg. 5 Is Lord a merely verbal title?. -/
theorem the_whiteness_analogy_assumes_real_lordship_needs_an_intrinsic_relation_of_dominion
    (realLord intrinsicDominion : Prop)
    (confession : realLord)
    (analogy : realLord → intrinsicDominion)
    : ¬ (realLord ∧ ¬ intrinsicDominion) := fun h => h.2 (analogy confession)

/-- ST I. 13.7, arg. 6 Can a correlative precede the other?. -/
theorem the_priority_of_a_knowable_object_yields_eternal_lordship_only_if_the_titles_share_its_asymmetry
    (subjectsPrior knowledgeCanBeAbsent lordCanLackSubject lordBeforeCreation : Prop)
    (priority : subjectsPrior)
    (aristotle : knowledgeCanBeAbsent)
    (transfer : subjectsPrior → knowledgeCanBeAbsent → lordCanLackSubject)
    (application : lordCanLackSubject → lordBeforeCreation)
    : lordBeforeCreation := application (transfer priority aristotle)

/-- ST I. 13.7, s. c. Augustine’s relative Lord. -/
theorem augustines_new_relative_lordship_can_be_instantiated_by_one_created_subject_beginning_to_exist
    (Kind Person : Type)
    (earlier later : Kind)
    (creature : Person)
    (existsAt lordOf : Person → Kind → Prop)
    (absent : ¬ existsAt creature earlier)
    (existsLater : existsAt creature later)
    (required : ∀ p t, lordOf p t → existsAt p t)
    (dominion : ∀ p t, existsAt p t → lordOf p t)
    : (¬ lordOf creature earlier ∧ lordOf creature later) ∧ earlier ≠ later := Lombard.a_later_created_subject_suffices_for_a_temporally_new_lordship_even_if_time_itself_did_not_begin_in_time earlier later creature existsAt lordOf absent existsLater required dominion

/-- ST I. 13.7, co. The three cases for a relation. -/
theorem three_pairings_of_real_and_conceptual_relations_are_distinguished_by_their_two_ends
    (Kind : Type)
    (identityCase doubleCase knowledgeCase : Kind)
    (realFirst realSecond : Kind → Prop)
    (identity : ¬ realFirst identityCase ∧ ¬ realSecond identityCase)
    (quantity : realFirst doubleCase ∧ realSecond doubleCase)
    (knowing : realFirst knowledgeCase ∧ ¬ realSecond knowledgeCase)
    : identityCase ≠ knowledgeCase ∧ knowledgeCase ≠ doubleCase ∧ identityCase ≠ doubleCase := ⟨fun e => identity.1 (e.symm ▸ knowing.1),fun e => knowing.2 (e.symm ▸ quantity.2),fun e => identity.1 (e.symm ▸ quantity.1)⟩

/-- ST I. 13.7, co. The column on the animal’s right. -/
theorem the_animal_changes_the_columns_right_hand_designation_without_a_change_in_the_column
    (Kind : Type)
    (earlier later : Kind)
    (subjectExists titleApplies : Kind → Prop)
    (divineState : Kind → Kind)
    (before : ¬ subjectExists earlier)
    (after : subjectExists later)
    (correlation : ∀ t, titleApplies t ↔ subjectExists t)
    (immutability : divineState earlier = divineState later)
    : (¬ titleApplies earlier ∧ titleApplies later ∧ divineState earlier = divineState later) ∧ earlier ≠ later := ⟨temporal_predication_from_a_changed_correlative Kind earlier later subjectExists titleApplies divineState before after correlation immutability,fun e => before (e.symm ▸ after)⟩

/-- ST I. 13.7, ad 1 Lord, Creator and Savior. -/
theorem the_two_orders_of_signification_share_a_temporal_correlative_while_presupposing_eternal_action_or_power
    (Kind : Type)
    (lord creator : Kind)
    (directlyRelational directlyEssential temporalReference eternalGround : Kind → Prop)
    (meanings : directlyRelational lord ∧ directlyEssential creator)
    (relation : temporalReference lord ∧ temporalReference creator)
    (ground : eternalGround lord ∧ eternalGround creator)
    : (directlyRelational lord ∧ temporalReference lord ∧ eternalGround lord) ∧ (directlyEssential creator ∧ temporalReference creator ∧ eternalGround creator) := ⟨⟨meanings.1,relation.1,ground.1⟩,⟨meanings.2,relation.2,ground.2⟩⟩

/-- ST I. 13.7, ad 2 You have become our refuge. -/
theorem the_psalms_new_refuge_title_need_not_change_the_subject_in_which_the_faithful_find_refuge
    (Kind : Type)
    (before after : Kind)
    (refugeForUs : Kind → Prop)
    (subjectState : Kind → Nat)
    (psalm : ¬ refugeForUs before ∧ refugeForUs after)
    (stable : subjectState before = subjectState after)
    : before ≠ after ∧ subjectState before = subjectState after := ⟨fun e => psalm.1 (e.symm ▸ psalm.2),stable⟩

/-- ST I. 13.7, ad 3 Knowing, loving and outward effects. -/
theorem eternal_intention_and_the_beginning_of_its_outward_effect_have_different_dates_of_attribution
    (Kind : Type)
    (earlier later : Kind)
    (loved effectExists : Kind → Prop)
    (love : loved earlier ∧ loved later)
    (effect : ¬ effectExists earlier ∧ effectExists later)
    : (∃ t, loved t ∧ ¬ effectExists t) ∧ (∃ t, loved t ∧ effectExists t) := ⟨⟨earlier,love.1,effect.1⟩,⟨later,love.2,effect.2⟩⟩

/-- ST I. 13.7, ad 4 The knowledge and the knowable. -/
theorem a_real_relation_in_the_creature_can_ground_the_converse_description_of_god
    (Person : Type)
    (creature god : Person)
    (depends : Person → Person → Prop)
    (namedRelativeTo : Person → Person → Prop)
    (acquiredAccident : Person → Prop)
    (ground : depends creature god)
    (conversion : ∀ x y, depends x y → namedRelativeTo y x)
    (fixed : ¬ acquiredAccident god)
    : namedRelativeTo god creature ∧ ¬ acquiredAccident god := ⟨conversion _ _ ground,fixed⟩

/-- ST I. 13.7, ad 5 A real ground for lordship. -/
theorem a_subjects_real_subjection_makes_the_correlative_lordship_true
    (Person : Type)
    (creature god : Person)
    (subjectTo lordOver : Person → Person → Prop)
    (subjection : subjectTo creature god)
    (condition : ∀ x y, lordOver y x ↔ subjectTo x y)
    : lordOver god creature ∧ subjectTo creature god := ⟨(condition _ _).2 subjection,subjection⟩

/-- ST I. 13.7, ad 6 The priority of things and the simultaneity of meanings. -/
theorem a_potentially_knowable_thing_and_an_actually_known_thing_have_different_correlative_conditions
    (Kind : Type)
    (before : Kind)
    (knowable actuallyKnown actOfKnowledge lord subject : Kind → Prop)
    (potential : knowable before ∧ ¬ actOfKnowledge before)
    (knowledge : ∀ t, actuallyKnown t → actOfKnowledge t)
    (noSubjectYet : ¬ subject before)
    (relatives : ∀ t, lord t → subject t)
    : knowable before ∧ ¬ actuallyKnown before ∧ ¬ lord before := ⟨potential.1,fun h => potential.2 (knowledge _ h),fun h => noSubjectYet (relatives _ h)⟩

/-- ST I. 13.7, ad 1 Why the Creator can signify essence directly. -/
theorem a_temporal_reference_to_the_creature_is_compatible_with_the_direct_signification_of_essence_through_the_divine_act
    (Kind Person : Type)
    (creator foreknower : Kind)
    (operation relation : Person)
    (relative relationNamesEssence : Kind → Prop)
    (essenceUnder : Kind → Person → Prop)
    (appliesAt : Kind → Nat → Prop)
    (earlier later : Nat)
    (maker : relative creator ∧ ¬ relationNamesEssence creator)
    (knower : relative foreknower ∧ relationNamesEssence foreknower)
    (interpretation : ∀ t, essenceUnder t relation ↔ relationNamesEssence t)
    (action : essenceUnder creator operation)
    (newRecipient : ¬ appliesAt creator earlier ∧ appliesAt creator later)
    : (essenceUnder creator operation ∧ ¬ essenceUnder creator relation ∧ operation ≠ relation) ∧ (¬ appliesAt creator earlier ∧ appliesAt creator later) ∧ ¬ (∀ n, relative n → relationNamesEssence n) := by
  have senses := Lombard.the_operation_and_the_relation_supply_distinct_considerations_of_the_name_creator_in_aquinass_explanation_of_the_master creator foreknower operation relation relative relationNamesEssence essenceUnder maker knower interpretation action
  exact ⟨senses.1,newRecipient,senses.2.2.2⟩

end Aquinas.Prima
