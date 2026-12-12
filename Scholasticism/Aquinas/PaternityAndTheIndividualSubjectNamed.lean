import Scholasticism.Aquinas.APrincipleOfOriginWithoutTemporalPriority

namespace Aquinas.Prima

/-- ST I. 33.2, arg. 1 The objection from the categories. -/
theorem a_relational_name_would_fail_to_name_a_person_only_if_relational_signification_excluded_reference_to_a_subject
    (Kind : Type)
    (fatherName : Kind)
    (relative namesSubject proper : Kind → Prop)
    (relation : relative fatherName)
    (exclusion : ∀ n, relative n → ¬ namesSubject n)
    (naming : ∀ n, proper n → namesSubject n)
    : ¬ namesSubject fatherName ∧ ¬ proper fatherName := by
  have h := exclusion _ relation
  exact ⟨h,fun t => h (naming _ t)⟩

/-- ST I. 33.2, arg. 2 The extension of generator. -/
theorem being_more_general_would_favor_generator_if_generality_were_always_the_measure_of_a_proper_name
    (Kind : Type)
    (generator father : Kind)
    (applies : Kind → Kind → Prop)
    (moreApt : Kind → Kind → Prop)
    (inclusion : ∀ p, applies father p → applies generator p)
    (witness : ∃ p, applies generator p ∧ ¬ applies father p)
    (ruleOfChoice : ∀ n m, (∀ p, applies m p → applies n p) → (∃ p, applies n p ∧ ¬ applies m p) → moreApt n m)
    : moreApt generator father ∧ ¬ (∀ p, applies generator p → applies father p) := by
  obtain ⟨p,g,n⟩ := witness
  exact ⟨ruleOfChoice _ _ inclusion ⟨p,g,n⟩,fun t => n (t _ g)⟩

/-- ST I. 33.2, arg. 3 The mental word in a human subject. -/
theorem a_uniform_transfer_from_the_human_word_would_make_the_filiation_of_the_divine_word_merely_figurative
    (Kind : Type)
    (human divine : Kind)
    (intellectual properlyBegotten : Kind → Prop)
    (words : intellectual human ∧ intellectual divine)
    (humanCase : ¬ properlyBegotten human)
    (uniform : ∀ p q, intellectual p → intellectual q → (properlyBegotten p ↔ properlyBegotten q))
    : ¬ properlyBegotten divine ∧ ¬ (∀ w, intellectual w → properlyBegotten w) := ⟨the_analogy_with_a_human_word_carries_over_its_nonfiliation_only_under_a_uniformity_assumption Kind human divine intellectual properlyBegotten words humanCase uniform,fun t => humanCase (t _ words.1)⟩

/-- ST I. 33.2, arg. 4 A proposed measure of genuine generation. -/
theorem requiring_a_distinct_essence_as_well_as_a_distinct_subject_would_make_created_generation_the_paradigm
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (perfectGeneration : Person → Person → Prop)
    (subjects : son ≠ father)
    (divine : nature son = nature father)
    (criterion : ∀ p q, perfectGeneration p q → nature p ≠ nature q)
    : (son ≠ father ∧ nature son = nature father) ∧ ¬ perfectGeneration father son := ⟨⟨subjects,divine⟩,fun h => criterion _ _ h divine.symm⟩

/-- ST I. 33.2, s. c. The Davidic promise. -/
theorem the_psalms_vocative_my_father_has_a_speaker_and_a_personal_addressee
    (Kind : Type)
    (speaker addressee son father : Kind)
    (invokesAsFather : Kind → Kind → Prop)
    (psalm : invokesAsFather speaker addressee)
    (reading : speaker = son ∧ addressee = father)
    (correlative : ∀ p, ¬ invokesAsFather p p)
    : invokesAsFather son father ∧ son ≠ father := by
  have h : invokesAsFather son father := by simpa only [reading.1,reading.2] using psalm
  exact ⟨h,fun e => correlative father (e ▸ h)⟩

/-- ST I. 33.2, co. A proper name under a distinguishing property. -/
theorem paternity_identifies_one_and_only_one_divine_subject_given_the_unique_source_of_filial_generation
    (Kind : Type)
    (father son : Kind)
    (begets : Kind → Kind → Prop)
    (paternal : Kind → Prop)
    (origin : begets father son)
    (source : ∀ p, begets p son → p = father)
    (nameUse : ∀ p, paternal p ↔ begets p son)
    : (∀ p, paternal p ↔ p = father) ∧ paternal father ∧ ¬ (∃ p, paternal p ∧ p ≠ father) := by
  have h := paternity_is_distinctive_of_the_father Kind father son begets paternal origin source nameUse
  have one := Lombard.one_father_excludes_an_additional_bearer_of_paternity father paternal ((h _).mpr rfl) (fun p d => (h p).mp d)
  exact ⟨h,one⟩

/-- ST I. 33.2, ad 1 When a relation is a personal subject. -/
theorem the_name_father_can_designate_its_bearer_because_the_divine_relation_subsists
    (Kind : Type)
    (fatherName : Kind)
    (denotesBearer namesOnlyProperty signifiesRelation : Kind → Prop)
    (reference : denotesBearer fatherName)
    (restriction : ∀ n, namesOnlyProperty n → ¬ denotesBearer n)
    (origin : signifiesRelation fatherName)
    : (signifiesRelation fatherName ∧ denotesBearer fatherName) ∧ ¬ namesOnlyProperty fatherName := ⟨⟨origin,reference⟩,Lombard.a_name_designating_a_bearer_cannot_be_a_property_only_sign fatherName namesOnlyProperty denotesBearer reference restriction⟩

/-- ST I. 33.2, ad 2 The completion signified by fatherhood. -/
theorem the_term_for_generation_as_completed_can_be_better_as_a_personal_name_than_a_more_extensive_term_for_the_act
    (Kind : Type)
    (father generator : Kind)
    (marksCompletion marksAct preferredAsName : Kind → Prop)
    (contrast : marksCompletion father ∧ marksAct generator ∧ ¬ marksCompletion generator)
    (criterion : ∀ n, preferredAsName n ↔ marksCompletion n)
    : preferredAsName father ∧ ¬ preferredAsName generator ∧ father ≠ generator := by
  exact ⟨(criterion _).mpr contrast.1,fun h => contrast.2.2 ((criterion _).mp h),fun e => contrast.2.2 (e ▸ contrast.1)⟩

/-- ST I. 33.2, ad 3 Why divine filiation is proper. -/
theorem subsistence_in_the_same_living_nature_supplies_the_difference_between_the_human_and_divine_words
    (Kind : Type)
    (human word : Kind)
    (livingFrom expresses sharesNature generated changes subsists : Kind → Prop)
    (life : livingFrom word)
    (likeness : expresses word)
    (same : sharesNature word)
    (generation : ∀ p, livingFrom p → expresses p → sharesNature p → generated p)
    (pureAct : ¬ changes word)
    (difference : subsists word ∧ ¬ subsists human)
    : (generated word ∧ ¬ changes word ∧ subsists word) ∧ human ≠ word := by
  have h := intelligible_proceeding_qualifies_as_living_generation_when_the_word_lives_by_the_same_nature Kind word livingFrom expresses sharesNature generated changes life likeness same generation pureAct
  exact ⟨⟨h.1,h.2.1,difference.1⟩,fun e => difference.2 (e ▸ difference.1)⟩

/-- ST I. 33.2, ad 4 Ephesians and the ground of priority. -/
theorem the_same_numerical_form_satisfies_the_likeness_of_generation_more_fully_than_specific_agreement_alone
    (Kind : Type)
    (father son parent child : Kind)
    (individualForm species : Kind → Kind)
    (divinity : individualForm father = individualForm son)
    (created : species parent = species child ∧ individualForm parent ≠ individualForm child)
    (implication : ∀ p q, individualForm p = individualForm q → species p = species q)
    : (individualForm father = individualForm son ∧ species father = species son) ∧ (∃ p q, species p = species q ∧ individualForm p ≠ individualForm q) ∧ ¬ (∀ p q, species p = species q → individualForm p = individualForm q) := ⟨⟨divinity,implication _ _ divinity⟩,⟨parent,child,created⟩,fun t => created.2 (t _ _ created.1)⟩

/-- ST I. 33.2, ad 4 Two different orders of priority. -/
theorem the_explanatory_priority_of_divine_fatherhood_is_compatible_with_our_learning_the_word_first_from_human_fathers
    (Kind : Type)
    (father human : Kind)
    (participates : Kind → Prop)
    (namedFrom prior learnedBefore : Kind → Kind → Prop)
    (paul : ∀ p, participates p → namedFrom p father)
    (order : ∀ p q, namedFrom p q → prior q p)
    (humanFather : participates human)
    (learning : learnedBefore human father)
    (asymmetry : ∀ p q, prior p q → ¬ prior q p)
    : (prior father human ∧ learnedBefore human father) ∧ ¬ (∀ p q, learnedBefore p q → prior p q) := by
  have h := ephesians_orders_every_participated_fatherhood_to_the_father_on_the_reading_of_the_contrary Kind father participates namedFrom prior paul order human humanFather
  exact ⟨⟨h,learning⟩,fun r => asymmetry _ _ h (r _ _ learning)⟩

end Aquinas.Prima
