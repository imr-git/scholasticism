import Scholasticism.Aquinas.DisagreementOverTheDivineName

namespace Aquinas.Prima

/-- ST I. 13.11, arg. 1 Two measures of a name’s propriety. -/
theorem communicability_disqualifies_he_who_is_only_on_a_uniqueness_criterion
    (Kind : Type)
    (beingName natureName : Kind)
    (communicable mostProper : Kind → Prop)
    (contrast : communicable beingName ∧ ¬ communicable natureName)
    (test : ∀ n, mostProper n → ¬ communicable n)
    : ¬ mostProper beingName ∧ ¬ communicable natureName := ⟨fun h => test _ h contrast.1,contrast.2⟩

/-- ST I. 13.11, arg. 2 Goodness as universal source. -/
theorem the_dionysian_priority_of_goodness_extends_to_an_unqualified_ranking_only_with_a_further_premise
    (Kind : Type)
    (good beingName : Kind)
    (signifiesEveryProcession highestAsCause highestWithoutQualification : Kind → Prop)
    (dionysius : signifiesEveryProcession good)
    (causal : ∀ n, signifiesEveryProcession n → highestAsCause n)
    (extension : ∀ n, highestAsCause n → highestWithoutQualification n)
    (exclusivity : highestWithoutQualification good → ¬ highestWithoutQualification beingName)
    : highestAsCause good ∧ ¬ highestWithoutQualification beingName := ⟨causal _ dionysius,exclusivity (extension _ (causal _ dionysius))⟩

/-- ST I. 13.11, arg. 3 From the route of discovery to a rule of meaning. -/
theorem the_objection_from_created_effects_requires_the_meaning_to_include_a_relation_to_them
    (Kind : Type)
    (beingName : Kind)
    (proper fromEffects meansRelation : Kind → Prop)
    (discovery : ∀ n, proper n → fromEffects n)
    (bridge : ∀ n, fromEffects n → meansRelation n)
    (absoluteTerm : ¬ meansRelation beingName)
    : ¬ proper beingName := fun h => absoluteTerm (bridge _ (discovery _ h))

/-- ST I. 13.11, s. c. A name in the commission to Moses. -/
theorem the_commission_to_moses_supplies_an_authorized_answer_to_the_request_for_a_name
    (Kind : Type)
    (givenName : Kind)
    (sentAsName authorizedAnswer : Kind → Prop)
    (commission : sentAsName givenName)
    (authority : ∀ n, sentAsName n → authorizedAnswer n)
    : ∃ n, sentAsName n ∧ authorizedAnswer n := ⟨givenName,commission,authority _ commission⟩

/-- ST I. 13.11, co. Three grounds for He Who Is. -/
theorem the_three_grounds_for_the_name_are_essence_unrestricted_scope_and_present_signification
    (Person Kind : Type)
    (god : Person)
    (expressionName : Kind)
    (signifies : Kind → Person)
    (essence existence : Person → Person)
    (restricts presentTense : Kind → Prop)
    (hasPast hasFuture : Person → Prop)
    (meaning : signifies expressionName = existence god)
    (identity : existence god = essence god)
    (scope : ¬ restricts expressionName)
    (tense : presentTense expressionName)
    (eternity : ¬ hasPast god ∧ ¬ hasFuture god)
    : signifies expressionName = essence god ∧ ¬ restricts expressionName ∧ presentTense expressionName ∧ ¬ hasPast god ∧ ¬ hasFuture god := by
  obtain ⟨ref, breadth, present⟩ := he_who_is_names_essence_under_existence Person Kind god expressionName signifies essence existence restricts presentTense meaning identity scope tense
  exact ⟨ref,breadth,present,eternity⟩

/-- ST I. 13.11, ad 1 Which question does each name answer?. -/
theorem ranking_the_names_by_mode_and_by_designation_gives_different_orders
    (Kind : Type)
    (beingName natureName fourLetters : Kind)
    (betterMode narrowerDesignation : Kind → Kind → Prop)
    (mode : betterMode beingName natureName)
    (names : narrowerDesignation fourLetters natureName ∧ narrowerDesignation natureName beingName)
    (transitive : ∀ x y z, narrowerDesignation x y → narrowerDesignation y z → narrowerDesignation x z)
    (asymmetric : ∀ x y, narrowerDesignation x y → ¬ narrowerDesignation y x)
    : betterMode beingName natureName ∧ narrowerDesignation fourLetters beingName ∧ ¬ narrowerDesignation beingName natureName := ⟨mode,transitive _ _ _ names.1 names.2,asymmetric _ _ names.2⟩

/-- ST I. 13.11, ad 2 Existence presupposed by causal goodness. -/
theorem causal_goodness_presupposes_being_and_qualifies_the_priority_of_the_good
    (Kind : Type)
    (agent : Kind)
    (goodAsCause isCause existsInReality : Kind → Prop)
    (caseGood : goodAsCause agent)
    (causalSense : ∀ x, goodAsCause x → isCause x)
    (prerequisite : ∀ x, isCause x → existsInReality x)
    : existsInReality agent ∧ (∀ x, ¬ existsInReality x → ¬ goodAsCause x) := ⟨prerequisite _ (causalSense _ caseGood),fun x absent h => absent (prerequisite _ (causalSense _ h))⟩

/-- ST I. 13.11, ad 3 Learning an absolute name from effects. -/
theorem a_name_drawn_from_a_perfection_of_effects_can_have_an_absolute_signification
    (Kind : Type)
    (beingName createdExistence : Kind)
    (learnedFrom : Kind → Kind → Prop)
    (isEffect expressesRelation : Kind → Prop)
    (origin : learnedFrom beingName createdExistence)
    (created : isEffect createdExistence)
    (meaning : ¬ expressesRelation beingName)
    : ¬ (∀ n e, learnedFrom n e → isEffect e → expressesRelation n) := fun rule => meaning (rule _ _ origin created)

/-- ST I. 13.11, co. John of Damascus on being and goodness. -/
theorem john_of_damascus_juxtaposes_goodness_and_being_without_a_temporal_sequence_in_god
    (Kind : Type)
    (earlier : Kind → Kind → Prop)
    (hasBeing hasGoodness : Kind → Prop)
    (coeternal : ∀ t, hasBeing t ∧ hasGoodness t)
    : ¬ (∃ s t, earlier s t ∧ hasBeing s ∧ ¬ hasGoodness s ∧ hasGoodness t) := fun ⟨s,_,_,_,absent,_⟩ => absent (coeternal s).2

/-- ST I. 13.12, arg. 1 The force of an ill-fitting affirmation. -/
theorem the_dionysian_objection_reads_unfitness_of_expression_as_untruth_of_affirmation
    (Kind : Type)
    (affirmativeAboutGod illFitting trueJudgment : Kind → Prop)
    (witness : ∀ p, affirmativeAboutGod p → illFitting p)
    (inference : ∀ p, illFitting p → ¬ trueJudgment p)
    : ¬ (∃ p, affirmativeAboutGod p ∧ trueJudgment p) := fun ⟨p,h,t⟩ => inference _ (witness _ h) t

/-- ST I. 13.12, arg. 2 Two uses of subject. -/
theorem the_boethian_objection_moves_from_a_subject_of_inherence_to_a_subject_of_predication
    (Kind : Type)
    (god : Kind)
    (simpleForm subjectOfInherence subjectOfAffirmation : Kind → Prop)
    (simple : simpleForm god)
    (boethius : ∀ x, simpleForm x → ¬ subjectOfInherence x)
    (transfer : ∀ x, subjectOfAffirmation x → subjectOfInherence x)
    : ¬ subjectOfAffirmation god := fun h => boethius _ simple (transfer _ h)

/-- ST I. 13.12, arg. 3 Composition in the act of judging. -/
theorem the_third_objection_projects_the_composition_of_an_affirmative_judgment_into_its_object
    (Kind : Type)
    (god : Kind)
    (affirmative composedJudgment trueJudgment : Kind → Prop)
    (about : Kind → Kind → Prop)
    (composedObject : Kind → Prop)
    (simple : ¬ composedObject god)
    (intellect : ∀ p, affirmative p → composedJudgment p)
    (transfer : ∀ p x, about p x → composedJudgment p → trueJudgment p → composedObject x)
    : ∀ p, about p god → affirmative p → ¬ trueJudgment p := fun p obj aff t => simple (transfer _ _ obj (intellect _ aff) t)

/-- ST I. 13.12, s. c. Faith as a source of affirmative premises. -/
theorem the_affirmative_articles_of_faith_give_witnesses_to_true_judgments_about_god
    (Kind : Type)
    (triune omnipotent : Kind)
    (belongsToFaith affirmative trueJudgment : Kind → Prop)
    (faith : belongsToFaith triune ∧ belongsToFaith omnipotent)
    (form : affirmative triune ∧ affirmative omnipotent)
    (truth : ∀ p, belongsToFaith p → trueJudgment p)
    : (trueJudgment triune ∧ trueJudgment omnipotent) ∧ (∃ p, affirmative p ∧ trueJudgment p) := ⟨⟨truth _ faith.1,truth _ faith.2⟩,⟨triune,form.1,truth _ faith.1⟩⟩

/-- ST I. 13.12, co. The two places in an affirmative proposition. -/
theorem distinct_intellectual_roles_in_a_true_affirmation_do_not_multiply_the_referent
    (Person Kind : Type)
    (god : Person)
    (subject predicate : Kind)
    (reference : Kind → Person)
    (aspect : Kind → Kind)
    (trueOf : Kind → Kind → Prop)
    (simple : Person → Prop)
    (first : reference subject = god)
    (second : reference predicate = god)
    (distinction : aspect subject ≠ aspect predicate)
    (semanticRule : ∀ s p, reference s = reference p → aspect s ≠ aspect p → trueOf p s)
    (simplicity : simple god)
    : trueOf predicate subject ∧ simple (reference subject) ∧ reference subject = reference predicate ∧ aspect subject ≠ aspect predicate := by
  obtain ⟨judgment, difference⟩ := true_affirmation_of_one_simple_reality Person Kind Kind god subject predicate reference aspect trueOf first second distinction semanticRule
  exact ⟨judgment, first ▸ simplicity, first.trans second.symm,difference⟩

/-- ST I. 13.12, co. The white human and the animal. -/
theorem different_groundings_of_accidental_and_substantial_predication_can_share_one_individual
    (Person Kind : Type)
    (individual : Person)
    (white human animal : Kind)
    (holds : Kind → Person → Prop)
    (whiteColour rational sensitive : Person → Prop)
    (caseIndividual : whiteColour individual ∧ rational individual)
    (colourRule : ∀ x, whiteColour x → holds white x)
    (humanRule : ∀ x, rational x → holds human x)
    (embodied : ∀ x, rational x → sensitive x)
    (animalRule : ∀ x, sensitive x → holds animal x)
    : ∃ x, holds white x ∧ holds human x ∧ holds animal x := ⟨individual,colourRule _ caseIndividual.1,humanRule _ caseIndividual.2,animalRule _ (embodied _ caseIndividual.2)⟩

/-- ST I. 13.12, ad 1 Two Latin renderings of Dionysius. -/
theorem a_properly_signified_perfection_is_compatible_with_an_unfitting_creaturely_mode
    (Person Kind : Type)
    (god : Person)
    (expressionName : Kind)
    (pureName creatureDerived : Kind → Prop)
    (perfectionFits modeFits : Kind → Person → Prop)
    (perfection : ∀ n, pureName n → perfectionFits n god)
    (source : ∀ n, pureName n → creatureDerived n)
    (limit : ∀ n, creatureDerived n → ¬ modeFits n god)
    (instanceName : pureName expressionName)
    : perfectionFits expressionName god ∧ ¬ modeFits expressionName god := perfection_and_mode_of_signifying Person Kind god pureName creatureDerived perfectionFits modeFits perfection source limit expressionName instanceName

/-- ST I. 13.12, ad 2 A subject in the intellect’s proposition. -/
theorem a_subsistent_simple_form_can_be_a_grammatical_subject_without_receiving_an_inherent_form
    (Kind : Type)
    (god : Kind)
    (apprehendedAsSubject grammaticalSubject simpleForm receivesForm : Kind → Prop)
    (ourMode : apprehendedAsSubject god)
    (attribution : ∀ x, apprehendedAsSubject x → grammaticalSubject x)
    (simplicity : simpleForm god)
    (boethius : ∀ x, simpleForm x → ¬ receivesForm x)
    : grammaticalSubject god ∧ ¬ (∀ x, grammaticalSubject x → receivesForm x) := ⟨attribution _ ourMode,fun h => boethius _ simplicity (h _ (attribution _ ourMode))⟩

/-- ST I. 13.12, ad 3 What does differently modify?. -/
theorem immaterial_understanding_of_matter_refutes_projection_of_the_knowers_mode
    (Kind : Type)
    (materialObject god : Kind)
    (understoodImmaterially immaterial judgedByComposition composed : Kind → Prop)
    (materialCase : understoodImmaterially materialObject ∧ ¬ immaterial materialObject)
    (divineCase : judgedByComposition god ∧ ¬ composed god)
    : ¬ (∀ x, understoodImmaterially x → immaterial x) ∧ ¬ (∀ x, judgedByComposition x → composed x) := ⟨fun h => materialCase.2 (h _ materialCase.1),fun h => divineCase.2 (h _ divineCase.1)⟩

end Aquinas.Prima
