import Scholasticism.Aquinas.TheOrderOfPersonalActsAndConstitutiveRelations

namespace Aquinas.Prima

/-- ST I. 41.1, arg. 1 Applying the table of categories. -/
theorem classifying_every_action_as_nonrelative_would_put_begetting_on_the_side_of_the_common_substance
    (Kind : Type)
    (begetting : Kind)
    (action relative essential : Kind → Prop)
    (entry : action begetting)
    (separate : ∀ k, action k → ¬ relative k)
    (rule : ∀ k, ¬ relative k → essential k)
    : essential begetting ∧ ¬ relative begetting := ⟨rule _ (separate _ entry),separate _ entry⟩

/-- ST I. 41.1, arg. 2 Two kinds of predication. -/
theorem a_complete_classification_of_things_signified_excludes_an_extra_thing_but_the_objection_also_assumes_no_further_mode_of_signification
    (Kind : Type)
    (substantial relative essentialTerm personalOrProperty : Kind → Prop)
    (division : ∀ k, substantial k ∨ relative k)
    (essentialNames : ∀ k, substantial k → essentialTerm k)
    (relativeNames : ∀ k, relative k → personalOrProperty k)
    : (∀ k, essentialTerm k ∨ personalOrProperty k) ∧ ¬ (∃ k, ¬ essentialTerm k ∧ ¬ personalOrProperty k) := by
  have covered : ∀ k, essentialTerm k ∨ personalOrProperty k := by
    intro k
    rcases division k with h | h
    · exact Or.inl (essentialNames _ h)
    · exact Or.inr (relativeNames _ h)
  exact ⟨covered,fun ⟨k,h,j⟩ => (covered k).elim h j⟩

/-- ST I. 41.1, arg. 3 The objection from undergoing. -/
theorem action_necessarily_involving_a_patient_undergoing_change_would_be_excluded_by_divine_impassibility
    (Person : Type)
    (divine acts undergoes : Person → Prop)
    (changes : Person → Person → Prop)
    (agentCase : ∀ p, divine p → acts p → (∃ q, divine q ∧ changes p q))
    (recipient : ∀ p q, changes p q → undergoes q)
    (impassible : ∀ q, divine q → ¬ undergoes q)
    : ¬ (∃ p, divine p ∧ acts p) := by
  rintro ⟨p,d,h⟩
  obtain ⟨q,e,m⟩ := agentCase p d h
  exact impassible q e (recipient p q m)

/-- ST I. 41.1, s. c. One identifying action. -/
theorem the_fathers_exclusive_begetting_gives_a_witness_to_an_action_predicated_personally
    (Person : Type)
    (father son : Person)
    (divine : Person → Prop)
    (begets : Person → Person → Prop)
    (persons : divine father ∧ divine son ∧ father ≠ son)
    (personal : begets father son)
    (exclusive : ∀ p q, begets p q → p = father)
    : (∃ p q, divine p ∧ divine q ∧ begets p q) ∧ ¬ (∀ p, divine p → (∃ q, begets p q)) := by
  refine ⟨⟨father,son,persons.1,persons.2.1,personal⟩,?_⟩
  intro common
  obtain ⟨q,h⟩ := common son persons.2.1
  exact persons.2.2 (exclusive _ _ h).symm

/-- ST I. 41.1, co. Why the language needs verbs of origin. -/
theorem adequate_expression_of_distinct_personal_origins_requires_an_act_term_for_each_origin_to_be_expressed
    (Person Kind : Type)
    (father son : Person)
    (fromPerson : Person → Person → Prop)
    (designates : Kind → Person → Person → Prop)
    (actionWord : Kind → Prop)
    (origin : fromPerson son father)
    (express : ∀ p q, fromPerson p q → (∃ n, designates n p q))
    (grammar : ∀ n p q, designates n p q → fromPerson p q → actionWord n)
    : (∃ n, actionWord n ∧ designates n son father) ∧ ¬ (∀ n, designates n son father → ¬ actionWord n) := by
  obtain ⟨n,h⟩ := express _ _ origin
  have a := grammar _ _ _ h origin
  exact ⟨⟨n,a,h⟩,fun no => no n h a⟩

/-- ST I. 41.1, ad 1 Two orders of origin. -/
theorem being_a_principle_of_a_creature_does_not_distribute_the_act_of_giving_origin_to_a_divine_person
    (Person : Type)
    (father son spirit creature : Person)
    (divine : Person → Prop)
    (originates : Person → Person → Prop)
    (shared : originates father creature ∧ originates son creature ∧ originates spirit creature)
    (limitation : ∀ x, divine x → ¬ originates spirit x)
    (personal : divine son ∧ originates father son)
    : (∃ x, divine x ∧ originates father x) ∧ (∃ x, originates spirit x) ∧ ¬ (∃ x, divine x ∧ originates spirit x) := by
  have contrast := Lombard.principle_of_a_creature_need_not_be_principle_of_a_divine_person spirit creature divine originates shared.2.2 limitation
  exact ⟨⟨son,personal⟩,contrast⟩

/-- ST I. 41.1, ad 2 The Master’s two pairs of names. -/
theorem the_pairs_generation_and_paternity_and_birth_and_filiation_preserve_one_directed_origin_under_opposite_grammatical_descriptions
    (Person : Type)
    (father son : Person)
    (begets fatherOf sonOf begottenOf : Person → Person → Prop)
    (generation : begets father son)
    (origin : ∀ p c, fatherOf p c ↔ begets p c)
    (sonship : ∀ c p, sonOf c p ↔ fatherOf p c)
    (passiveTitle : ∀ c p, begottenOf c p ↔ begets p c)
    (asymmetry : ∀ p c, begets p c → ¬ begets c p)
    : (fatherOf father son ∧ begottenOf son father) ∧ (∀ c p, sonOf c p ↔ begottenOf c p) ∧ ¬ sonOf father son := by
  have h := Lombard.the_terms_father_and_begetter_reverse_the_reference_of_son_and_begotten_without_changing_the_two_persons father son begets fatherOf sonOf begottenOf generation origin sonship passiveTitle asymmetry
  exact ⟨⟨h.1.1,h.1.2.2⟩,h.2⟩

/-- ST I. 41.1, ad 2 How the words are learned. -/
theorem in_the_first_sensible_case_motion_and_its_origin_give_active_and_passive_descriptions_of_one_occurrence
    (Person Kind : Type)
    (mover patient : Person)
    (displacement : Kind)
    (arisesFrom inPatient : Kind → Person → Prop)
    (actingOn undergoingFrom : Person → Person → Prop)
    (motion : arisesFrom displacement mover ∧ inPatient displacement patient)
    (firstUse : ∀ m p q, arisesFrom m p → inPatient m q → actingOn p q ∧ undergoingFrom q p)
    : (actingOn mover patient ∧ undergoingFrom patient mover) ∧ (∃ m, arisesFrom m mover ∧ inPatient m patient) := ⟨firstUse _ _ _ motion.1 motion.2,⟨displacement,motion⟩⟩

/-- ST I. 41.1, ad 2 One origin in two modes of speech. -/
theorem distinct_modes_of_signifying_the_same_order_require_neither_two_origins_nor_identity_of_the_expressions
    (Kind : Type)
    (actWord relationWord : Kind)
    (reference mode : Kind → Kind)
    (same : reference actWord = reference relationWord)
    (different : mode actWord ≠ mode relationWord)
    : actWord ≠ relationWord ∧ ¬ (∃ f : Kind → Kind, ∀ n, mode n = f (reference n)) := by
  refine ⟨fun e => different (congrArg mode e),?_⟩
  rintro ⟨f,h⟩
  exact different ((h _).trans ((congrArg f same).trans (h _).symm))

/-- ST I. 41.1, ad 3 Being begotten and undergoing change. -/
theorem a_passive_verbal_form_can_refer_to_the_son_without_entailing_real_passion
    (Person : Type)
    (father son : Person)
    (begets : Person → Person → Prop)
    (passiveVoice suffers changes : Person → Prop)
    (generation : begets father son)
    (grammar : ∀ a b, begets a b → passiveVoice b)
    (passion : ∀ p, suffers p → changes p)
    (immutable : ¬ changes son)
    : (passiveVoice son ∧ ¬ suffers son) ∧ ¬ (∀ p, passiveVoice p → suffers p) := by
  have voice := grammar _ _ generation
  have no := fun h => immutable (passion _ h)
  exact ⟨⟨voice,no⟩,fun rule => no (rule _ voice)⟩

end Aquinas.Prima
