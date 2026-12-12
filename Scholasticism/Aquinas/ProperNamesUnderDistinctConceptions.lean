import Scholasticism.Aquinas.AffirmationNegationAndTheDivineSubstance

namespace Aquinas.Prima

/-- ST I. 13.3, arg. 1 Two examples from creatures. -/
theorem the_stone_and_lion_examples_do_not_make_every_borrowed_name_metaphorical_without_a_universal_rule
    (Kind : Type)
    (stone lion goodness : Kind)
    (fromCreatures metaphorical : Kind → Prop)
    (cases : (fromCreatures stone ∧ metaphorical stone) ∧ (fromCreatures lion ∧ metaphorical lion))
    (origin : fromCreatures goodness)
    (generalization : ∀ k, fromCreatures k → metaphorical k)
    : metaphorical stone ∧ metaphorical lion ∧ metaphorical goodness := ⟨cases.1.2,cases.2.2,generalization _ origin⟩

/-- ST I. 13.3, arg. 2 Is the name more truly denied?. -/
theorem the_dionysian_negation_would_exclude_proper_predication_if_it_concerned_the_entire_perfection
    (Kind : Type)
    (wisdom : Kind)
    (betterDenied proper : Kind → Prop)
    (reading : betterDenied wisdom)
    (exclusion : ∀ k, betterDenied k → ¬ proper k)
    : ¬ proper wisdom := exclusion _ reading

/-- ST I. 13.3, arg. 3 Time and composition in our speech. -/
theorem created_grammar_implies_universal_metaphor_only_if_it_enters_every_names_meaning
    (Kind : Type)
    (word : Kind)
    (bodilyGrammar bodilyContent proper : Kind → Prop)
    (grammar : bodilyGrammar word)
    (identification : ∀ k, bodilyGrammar k → bodilyContent k)
    (immaterial : ∀ k, bodilyContent k → ¬ proper k)
    : ¬ proper word := immaterial _ (identification _ grammar)

/-- ST I. 13.3, s. c. Ambrose in the Sentences and the Summa. -/
theorem the_received_ambrosian_division_provides_a_counterexample_to_universal_metaphor
    (Kind : Type)
    (wisdom brightness : Kind)
    (divineTitle expressesMajesty transferred : Kind → Prop)
    (received : (divineTitle wisdom ∧ expressesMajesty wisdom) ∧ (divineTitle brightness ∧ transferred brightness))
    (distinction : ∀ n, expressesMajesty n → ¬ transferred n)
    : (∃ n, divineTitle n ∧ transferred n) ∧ ¬ (∀ n, divineTitle n → transferred n) := ⟨⟨brightness,received.2⟩,fun all => distinction _ received.1.2 (all _ received.1.1)⟩

/-- ST I. 13.3, s. c. The three sets of names in Ambrose’s prologue. -/
theorem the_likeness_and_unity_titles_in_ambroses_argument_both_bear_on_the_sons_divinity
    (Kind : Type)
    (mirror wisdom : Kind)
    (indicatesLikeness indicatesUnity supportsDivineConfession : Kind → Prop)
    (sourceExamples : indicatesLikeness mirror ∧ indicatesUnity wisdom)
    (likenessArgument : ∀ n, indicatesLikeness n → supportsDivineConfession n)
    (unityArgument : ∀ n, indicatesUnity n → supportsDivineConfession n)
    : supportsDivineConfession mirror ∧ supportsDivineConfession wisdom := ⟨likenessArgument _ sourceExamples.1,unityArgument _ sourceExamples.2⟩

/-- ST I. 13.3, co. The perfection and the manner in which it is signified. -/
theorem affirming_a_perfection_and_removing_its_created_manner_give_two_distinct_predications
    (Kind Person : Type)
    (god : Person)
    (life : Kind)
    (pure fromCreature : Kind → Prop)
    (thingFits mannerFits : Kind → Person → Prop)
    (exampleName : pure life)
    (perfection : ∀ n, pure n → thingFits n god)
    (origin : ∀ n, pure n → fromCreature n)
    (limit : ∀ n, fromCreature n → ¬ mannerFits n god)
    : thingFits life god ∧ ¬ (∀ n, thingFits n god → mannerFits n god) := by obtain ⟨t,m⟩ := perfection_and_mode_of_signifying Person Kind god pure fromCreature thingFits mannerFits perfection origin limit _ exampleName; exact ⟨t,fun all => m (all _ t)⟩

/-- ST I. 13.3, ad 1 The difference between stone and life. -/
theorem only_some_names_include_the_specific_way_a_creature_participates_in_the_perfection
    (Kind : Type)
    (stone life : Kind)
    (includesMatter pureContent proper : Kind → Prop)
    (meanings : includesMatter stone ∧ pureContent life)
    (transferOnly : ∀ k, includesMatter k → ¬ proper k)
    (literal : ∀ k, pureContent k → proper k)
    : ¬ proper stone ∧ proper life := ⟨transferOnly _ meanings.1,literal _ meanings.2⟩

/-- ST I. 13.3, ad 2 Above substance and life. -/
theorem a_transcendent_mode_can_warrant_denying_a_created_measure_while_affirming_its_perfection
    (Kind : Type)
    (life : Kind)
    (eminent finiteMode trulyPredicated : Kind → Prop)
    (dionysius : eminent life)
    (above : ∀ k, eminent k → ¬ finiteMode k)
    (perfection : ∀ k, eminent k → trulyPredicated k)
    : ¬ finiteMode life ∧ trulyPredicated life := ⟨above _ dionysius,perfection _ dionysius⟩

/-- ST I. 13.3, ad 3 A test for the two sorts of name. -/
theorem a_corporeal_condition_can_belong_to_the_word_form_without_belonging_to_what_the_word_means
    (Kind : Type)
    (goodness : Kind)
    (corporealMode corporealContent : Kind → Prop)
    (mode : corporealMode goodness)
    (meaning : ¬ corporealContent goodness)
    : ¬ (∀ k, corporealMode k → corporealContent k) := fun all => meaning (all _ mode)

/-- ST I. 13.4, arg. 1 Wisdom and goodness signify the same God. -/
theorem equating_the_divine_referents_yields_synonymy_only_under_a_reference_only_criterion
    (Kind Person : Type)
    (wisdom goodness : Kind)
    (god : Person)
    (reference : Kind → Person)
    (synonymous : Kind → Kind → Prop)
    (essence : reference wisdom = god ∧ reference goodness = god)
    (criterion : ∀ x y, reference x = reference y → synonymous x y)
    : synonymous wisdom goodness := criterion _ _ (essence.1.trans essence.2.symm)

/-- ST I. 13.4, arg. 2 Must distinct concepts be empty?. -/
theorem the_vanity_objection_needs_different_grounded_concepts_to_have_different_real_subjects
    (Kind Person : Type)
    (first second : Kind)
    (referent : Kind → Person)
    (grounded : Kind → Prop)
    (distinct : first ≠ second)
    (one : referent first = referent second)
    (injectiveOnGrounds : ∀ x y, grounded x → grounded y → referent x = referent y → x = y)
    : ¬ (grounded first ∧ grounded second) := fun h => distinct (injectiveOnGrounds _ _ h.1 h.2 one)

/-- ST I. 13.4, arg. 3 The greatest unity. -/
theorem the_objection_transfers_the_order_of_unity_in_reality_to_every_conception_of_that_reality
    (maximallyOne severalConcepts weakerUnity oneMeaning synonyms : Prop)
    (ranking : severalConcepts → weakerUnity)
    (maximal : maximallyOne)
    (exclusion : maximallyOne → ¬ weakerUnity)
    (senses : ¬ severalConcepts → oneMeaning)
    (semanticRule : oneMeaning → synonyms)
    : synonyms := semanticRule (senses (fun h => exclusion maximal (ranking h)))

/-- ST I. 13.4, s. c. The accumulation of titles in Jeremiah. -/
theorem jeremiahs_sequence_is_a_counterexample_to_the_claim_that_all_divine_titles_repeat_a_single_meaning
    (Kind : Type)
    (mighty great : Kind)
    (divineTitle : Kind → Prop)
    (synonyms redundant : Kind → Kind → Prop)
    (titles : divineTitle mighty ∧ divineTitle great)
    (jeremiah : ¬ redundant mighty great)
    (rhetorical : ∀ x y, synonyms x y → redundant x y)
    : ¬ (∀ x y, divineTitle x → divineTitle y → synonyms x y) := fun all => jeremiah (rhetorical _ _ (all _ _ titles.1 titles.2))

/-- ST I. 13.4, co. One referent under different conceptions. -/
theorem one_simple_cause_can_ground_two_non_synonymous_names_through_distinct_created_perfections
    (Kind Person : Type)
    (wise good wisdom goodness : Kind)
    (god : Person)
    (referent : Kind → Person)
    (sense : Kind → Kind)
    (synonymous : Kind → Kind → Prop)
    (one : referent wise = god ∧ referent good = god)
    (concepts : sense wise = wisdom ∧ sense good = goodness)
    (difference : wisdom ≠ goodness)
    (criterion : ∀ n m, synonymous n m → sense n = sense m)
    : referent wise = referent good ∧ ¬ synonymous wise good := by have diff : sense wise ≠ sense good := fun e => difference (concepts.1.symm.trans (e.trans concepts.2)); exact one_referent_diverse_conceptions Person Kind Kind god wise good referent sense synonymous one.1 one.2 diff criterion

/-- ST I. 13.4, ad 1 The common thing and the common account. -/
theorem the_concept_between_name_and_thing_explains_why_equal_reference_is_insufficient_for_synonymy
    (Kind : Type)
    (first second : Kind)
    (conceptOf : Kind → Kind)
    (synonyms : Kind → Kind → Prop)
    (different : conceptOf first ≠ conceptOf second)
    (jointCriterion : ∀ x y, synonyms x y → conceptOf x = conceptOf y)
    : ¬ synonyms first second := fun h => different (jointCriterion _ _ h)

/-- ST I. 13.4, ad 2 Many true accounts of one subject. -/
theorem several_concepts_can_each_have_a_ground_in_one_simple_reality
    (Kind Person : Type)
    (first second : Kind)
    (god : Person)
    (represents : Kind → Person → Prop)
    (grounded : Kind → Prop)
    (grounds : represents first god ∧ represents second god)
    (correspondence : ∀ n p, represents n p → grounded n)
    : (∃ p, represents first p ∧ represents second p) ∧ grounded first ∧ grounded second := ⟨⟨god,grounds⟩,correspondence _ _ grounds.1,correspondence _ _ grounds.2⟩

/-- ST I. 13.4, ad 3 Perfections divided below and united in the source. -/
theorem many_created_representations_are_consistent_with_the_unity_of_their_cause
    (Kind Person : Type)
    (first second : Kind)
    (god : Person)
    (issuedFrom : Kind → Person → Prop)
    (distinct : first ≠ second)
    (source : issuedFrom first god ∧ issuedFrom second god)
    : (∃ p, issuedFrom first p ∧ issuedFrom second p) ∧ ¬ (∀ x y p, issuedFrom x p → issuedFrom y p → x = y) := ⟨⟨god,source⟩,fun all => distinct (all _ _ _ source.1 source.2)⟩

end Aquinas.Prima
