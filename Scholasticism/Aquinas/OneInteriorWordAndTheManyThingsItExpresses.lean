import Scholasticism.Aquinas.OneNativityUnderSeveralNames

namespace Aquinas.Prima

/-- ST I. 34.3, arg. 1 An effect connoted by a name. -/
theorem a_rule_classifying_every_name_with_a_created_effect_as_essential_would_exclude_that_connotation_from_word
    (Kind : Type)
    (word : Kind)
    (effect essential personal : Kind → Prop)
    (classification : ∀ n, effect n → essential n)
    (exclusive : ∀ n, personal n → ¬ essential n)
    (prior : personal word)
    : ¬ effect word := fun e => exclusive _ prior (classification _ e)

/-- ST I. 34.3, arg. 2 An eternal name and a temporal effect. -/
theorem the_word_would_be_temporal_if_every_reference_to_creatures_required_a_created_effect_already_to_exist
    (Kind : Type)
    (before : Kind)
    (named creatureExists : Kind → Prop)
    (connotes : Prop)
    (eternity : named before)
    (earlier : ¬ creatureExists before)
    (demand : ∀ t, connotes → named t → creatureExists t)
    : ¬ connotes := fun h => earlier (demand _ h eternity)

/-- ST I. 34.3, arg. 3 The direction of origin. -/
theorem if_the_object_expressed_were_always_the_source_then_the_word_would_proceed_from_a_creature
    (Kind : Type)
    (word creature : Kind)
    (expresses comesFrom : Kind → Kind → Prop)
    (proposed : ∀ x y, expresses x y → comesFrom x y)
    (original : ¬ comesFrom word creature)
    : ¬ expresses word creature := fun e => original (proposed _ _ e)

/-- ST I. 34.3, arg. 4 The comparison with many ideas. -/
theorem assigning_distinct_words_to_every_pair_of_distinct_objects_would_multiply_words_as_it_multiplies_ideas
    (Person Kind : Type)
    (first second : Person)
    (wordFor : Person → Kind)
    (two : first ≠ second)
    (inject : ∀ x y, wordFor x = wordFor y → x = y)
    : wordFor first ≠ wordFor second := fun h => two (inject _ _ h)

/-- ST I. 34.3, arg. 5 Does a nonbeing enter the Word. -/
theorem a_known_possibility_without_existence_forces_a_choice_about_the_scope_of_expression
    (Kind : Type)
    (possible : Kind)
    (known expressed actual : Kind → Prop)
    (knowledge : known possible)
    (absent : ¬ actual possible)
    (rangeRule : ∀ x, known x → expressed x)
    : expressed possible ∧ ¬ (∀ x, expressed x → actual x) := ⟨rangeRule _ knowledge,fun all => absent (all _ (rangeRule _ knowledge))⟩

/-- ST I. 34.3, s. c. Why Augustine translates logos as Word. -/
theorem augustines_reason_for_translating_logos_as_word_requires_the_creative_power_in_addition_to_relation_to_the_father
    (Kind : Type)
    (merelyConsidered made : Kind)
    (reason effective : Kind → Prop)
    (exampleReason : reason merelyConsidered ∧ ¬ effective merelyConsidered)
    (work : effective made)
    : (∃ x, effective x) ∧ ¬ (∀ x, reason x → effective x) := ⟨⟨made,work⟩,fun all => exampleReason.2 (all _ exampleReason.1)⟩

/-- ST I. 34.3, co. One act and the number of concepts. -/
theorem one_intellectual_act_can_represent_the_father_and_two_distinct_creatures_in_the_same_concept
    (Person Kind : Type)
    (father first second : Person)
    (divineAct : Kind)
    (actFor : Person → Kind)
    (conceptOf : Kind → Kind)
    (unity : ∀ p, actFor p = divineAct)
    (things : first ≠ second)
    : (conceptOf (actFor father) = conceptOf (actFor first) ∧ conceptOf (actFor first) = conceptOf (actFor second)) ∧ ¬ (∀ p q, conceptOf (actFor p) = conceptOf (actFor q) → p = q) := by
  have e : conceptOf (actFor first) = conceptOf (actFor second) := congrArg conceptOf ((unity _).trans (unity _).symm)
  exact ⟨⟨congrArg conceptOf ((unity _).trans (unity _).symm),e⟩,fun all => things (all _ _ e)⟩

/-- ST I. 34.3, co. The asymmetry between God and creatures. -/
theorem the_one_word_expresses_the_unmade_father_and_is_both_expressive_and_productive_of_the_creatures_god_makes
    (Person Kind : Type)
    (word : Kind)
    (father : Person)
    (creature known : Person → Prop)
    (expresses produces : Kind → Person → Prop)
    (knowledge : ∀ p, creature p → known p)
    (representation : ∀ p, known p → expresses word p)
    (making : ∀ p, creature p → expresses word p → produces word p)
    (selfKnowledge : expresses word father)
    (unmade : ¬ produces word father)
    : (∀ p, creature p → expresses word p ∧ produces word p) ∧ ¬ (∀ p, expresses word p → produces word p) := by
  have h := the_one_word_expresses_creatures Person Kind word father creature known expresses produces knowledge representation making selfKnowledge
  exact ⟨h.2,fun all => unmade (all _ h.1)⟩

/-- ST I. 34.3, ad 1 What begotten Creator signifies. -/
theorem a_personal_term_can_select_the_begotten_creator_while_its_creative_predicate_belongs_to_another_person_too
    (Person : Type)
    (father son : Person)
    (begotten creator : Person → Prop)
    (birth : ∀ p, begotten p ↔ p = son)
    (creative : creator father ∧ creator son)
    (distinct : father ≠ son)
    : (∀ p, (begotten p ∧ creator p) ↔ p = son) ∧ ¬ (∀ p, creator p → begotten p) := by
  refine ⟨?_,fun all => distinct ((birth _).mp (all _ creative.1))⟩
  intro p
  exact ⟨fun h => (birth _).mp h.1,fun h => ⟨(birth _).mpr h,h.symm ▸ creative.2⟩⟩

/-- ST I. 34.3, ad 2 Knowing, willing, creating and governing. -/
theorem an_immanent_act_can_refer_to_the_creature_before_a_transitive_effect_supports_a_temporal_title
    (Kind : Type)
    (prior later : Kind)
    (known existsAt external : Kind → Prop)
    (knowledge : known prior ∧ known later)
    (times : ¬ existsAt prior ∧ existsAt later)
    (ground : ∀ t, external t ↔ existsAt t)
    : (known prior ∧ ¬ external prior) ∧ external later ∧ ¬ (∀ t, known t → external t) := by
  have n : ¬ external prior := fun h => times.1 ((ground _).mp h)
  exact ⟨⟨knowledge.1,n⟩,(ground _).mpr times.2,fun all => n (all _ knowledge.1)⟩

/-- ST I. 34.3, ad 3 The source of the knowledge. -/
theorem knowing_the_creature_in_its_divine_cause_yields_expression_without_reception_from_the_creature
    (Kind : Type)
    (god creature word : Kind)
    (selfKnown powerKnown : Kind → Prop)
    (effectOf knownIn expresses fromSource : Kind → Kind → Prop)
    (perfection : selfKnown god)
    (power : ∀ p, selfKnown p → powerKnown p)
    (scopeRule : ∀ a x, powerKnown a → effectOf x a → knownIn x a)
    (creation : effectOf creature god)
    (expression : ∀ x, knownIn x god → expresses word x)
    (source : ¬ fromSource word creature)
    : (knownIn creature god ∧ expresses word creature) ∧ ¬ (∀ x, expresses word x → fromSource word x) := by
  have h := knowledge_of_power_includes_its_effects Kind god selfKnown powerKnown effectOf knownIn perfection power scopeRule creature creation
  exact ⟨⟨h,expression _ h⟩,fun all => source (all _ (expression _ h))⟩

/-- ST I. 34.3, ad 4 The primary relations of idea and Word. -/
theorem two_different_ideal_respects_can_terminate_in_one_word_as_divine_art
    (Person Kind : Type)
    (first second : Person)
    (word : Kind)
    (through knownIn : Person → Kind → Prop)
    (exemplar respect : Person → Kind)
    (things : first ≠ second)
    (works : through first word ∧ through second word)
    (art : ∀ x, through x word → exemplar x = word)
    (knowledge : ∀ x, through x word → knownIn x (exemplar x))
    (respects : respect first ≠ respect second)
    : (respect first ≠ respect second ∧ exemplar first = exemplar second) ∧ knownIn first word ∧ knownIn second word := by
  have h := Lombard.the_unvarying_exemplars_in_the_one_living_word_do_not_multiply_the_divine_art_by_the_number_of_works first second word through knownIn exemplar things works art knowledge
  exact ⟨⟨respects,h.1.1⟩,h.1.2⟩

/-- ST I. 34.3, ad 5 What is expressed but never made. -/
theorem equal_reach_of_knowledge_and_expression_includes_unmade_possibles_without_producing_them
    (Kind : Type)
    (possible : Kind)
    (known expressed made actual : Kind → Prop)
    (perfect : Prop)
    (perfection : perfect)
    (omission : ∀ x, known x → ¬ expressed x → ¬ perfect)
    (excess : ∀ x, expressed x → ¬ known x → ¬ perfect)
    (possibility : known possible ∧ ¬ actual possible)
    (madeActual : ∀ x, made x → actual x)
    : (∀ x, known x ↔ expressed x) ∧ (expressed possible ∧ ¬ made possible) ∧ ¬ (∀ x, expressed x → made x) := by
  have h := Lombard.the_words_perfect_expression_excludes_both_omission_and_excess_in_knowledge known expressed perfect perfection omission excess
  have e := (h possible).mp possibility.1
  have n : ¬ made possible := fun m => possibility.2 (madeActual _ m)
  exact ⟨h,⟨e,n⟩,fun all => n (all _ e)⟩

end Aquinas.Prima
