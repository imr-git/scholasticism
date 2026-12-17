import Scholasticism.Aquinas.SupplementTimeAndPlaceOfJudgment

namespace Aquinas.Supplement

/-- ST Suppl. 89.1, arg. 1 John 5 and the honour of the Son. -/
theorem exclusive_honour_due_to_the_son_excludes_fellow_judges_only_under_an_unqualified_reading_of_judging
    (Person : Type)
    (son : Person)
    (judges honour : Person → Prop)
    (transfer : ∀ p, judges p → honour p)
    (exclusive : ∀ p, honour p → p = son)
    : ∀ p, p ≠ son → ¬ judges p := fun p h j => h (exclusive p (transfer p j))

/-- ST Suppl. 89.1, arg. 2 The object of final judgment. -/
theorem authority_over_human_recompense_excludes_another_judge_if_all_judgment_requires_sovereignty_over_its_object
    (Person : Type)
    (god : Person)
    (judges sovereign : Person → Prop)
    (jurisdiction : ∀ p, judges p → sovereign p)
    (domain : ∀ p, sovereign p → p = god)
    : ∀ p, judges p → p = god := fun p h => domain p (jurisdiction p h)

/-- ST Suppl. 89.1, arg. 3 The probable mental mode of judgment. -/
theorem divine_power_alone_excludes_an_independent_judgment_without_already_excluding_instrumental_notice
    (Person : Type)
    (christ : Person)
    (independent producesInteriorKnowledge divine : Person → Prop)
    (effect : ∀ p, independent p → producesInteriorKnowledge p)
    (divinePower : ∀ p, producesInteriorKnowledge p → divine p)
    (assumedHumanScope : ∀ p, divine p → p = christ)
    : ∀ p, independent p → p = christ := fun p h => assumedHumanScope p (divinePower p (effect p h))

/-- ST Suppl. 89.1, s. c. 1 The twelve tribes. -/
theorem the_promise_of_seats_and_judgment_in_matthew_attributes_a_judicial_role_to_its_addressees
    (Person : Type)
    (disciple : Person)
    (addressee seated participates : Person → Prop)
    (heard : addressee disciple)
    (matthew : ∀ p, addressee p → seated p ∧ participates p)
    : ∃ p, addressee p ∧ seated p ∧ participates p := ⟨disciple,heard,matthew _ heard⟩

/-- ST Suppl. 89.1, s. c. 2 With the elders of his people. -/
theorem the_elders_in_isaiah_establish_attendance_and_require_a_role_premise_to_establish_judicial_participation
    (Person : Type)
    (elder : Person)
    (attends appointed judges : Person → Prop)
    (isaiah : attends elder)
    (reading : ∀ p, attends p → appointed p)
    (office : ∀ p, appointed p → judges p)
    : attends elder ∧ judges elder := ⟨isaiah,office _ (reading _ isaiah)⟩

/-- ST Suppl. 89.1, co. Three preliminary senses of judging. -/
theorem comparison_consent_and_a_seat_of_honour_are_distinct_from_promulgating_a_sentence_to_others
    (Kind : Type)
    (comparison consent seat : Kind)
    (exemplary approves seated announces : Kind → Prop)
    (casesGiven : exemplary comparison ∧ approves consent ∧ seated seat)
    (simpleCases : ¬ announces comparison ∧ ¬ announces consent ∧ ¬ announces seat)
    : ¬ (∀ a, exemplary a ∨ approves a ∨ seated a → announces a) := fun h => simpleCases.1 (h _ (Or.inl casesGiven.1))

/-- ST Suppl. 89.1, co. The fourth sense and the judicial act. -/
theorem a_sentence_received_from_the_principal_judge_can_be_proclaimed_by_another_without_transferring_the_authority_that_established_it
    (Person Kind : Type)
    (god assessor hearer : Person)
    (sentence : Kind)
    (issued learnt : Person → Kind → Prop)
    (announces : Person → Person → Kind → Prop)
    (authority : issued god sentence)
    (exclusive : ∀ p d, issued p d → p = god)
    (distinct : assessor ≠ god)
    (instruction : ∀ d, issued god d → learnt assessor d)
    (promulgates : ∀ d, learnt assessor d → announces assessor hearer d)
    : learnt assessor sentence ∧ announces assessor hearer sentence ∧ ¬ issued assessor sentence := by
  have held := instruction sentence authority
  exact ⟨held,promulgates sentence held,fun h => distinct (exclusive _ _ h)⟩

/-- ST Suppl. 89.1, ad 1 The first objection’s restricted conclusion. -/
theorem the_exclusive_judgment_of_authority_is_consistent_with_an_assessors_announcement
    (Person Kind : Type)
    (god assessor hearer : Person)
    (sentence : Kind)
    (issued learnt : Person → Kind → Prop)
    (announces : Person → Person → Kind → Prop)
    (authority : issued god sentence)
    (exclusive : ∀ p d, issued p d → p = god)
    (distinct : assessor ≠ god)
    (instruction : ∀ d, issued god d → learnt assessor d)
    (promulgates : ∀ d, learnt assessor d → announces assessor hearer d)
    : announces assessor hearer sentence ∧ ¬ issued assessor sentence := (a_sentence_received_from_the_principal_judge_can_be_proclaimed_by_another_without_transferring_the_authority_that_established_it Person Kind god assessor hearer sentence issued learnt announces authority exclusive distinct instruction promulgates).2

/-- ST Suppl. 89.1, ad 2 The same distinction applied to jurisdiction. -/
theorem an_exclusive_domain_of_sovereignty_does_not_rule_out_a_minister_making_the_verdict_public
    (Person : Type)
    (assessor : Person)
    (announces sovereign : Person → Prop)
    (preceding : announces assessor ∧ ¬ sovereign assessor)
    : ¬ (∀ p, announces p → sovereign p) := fun h => preceding.2 (h _ preceding.1)

/-- ST Suppl. 89.1, ad 3 Illumination and speech. -/
theorem communication_of_a_judgment_can_run_in_opposite_directions_without_assigning_the_same_rank_to_both_speakers
    (Person : Type)
    (superior inferior : Person)
    (illuminates speaks communicates : Person → Person → Prop)
    (examples : illuminates superior inferior ∧ speaks inferior superior)
    (light : ∀ p q, illuminates p q → communicates p q)
    (word : ∀ p q, speaks p q → communicates p q)
    : communicates superior inferior ∧ communicates inferior superior := ⟨light _ _ examples.1,word _ _ examples.2⟩

/-- ST Suppl. 89.2, arg. 1 The addressees of Matthew 19.28. -/
theorem limiting_the_promise_to_the_twelve_would_exclude_a_nonapostolic_disciple_who_chose_poverty
    (Person : Type)
    (disciple : Person)
    (poor apostle judge : Person → Prop)
    (caseHere : poor disciple ∧ ¬ apostle disciple)
    (scope : ∀ p, judge p → apostle p)
    : ¬ (∀ p, poor p → judge p) := fun h => caseHere.2 (scope _ (h _ caseHere.1))

/-- ST Suppl. 89.2, arg. 2 Exterior possessions, martyrdom and virginity. -/
theorem ranking_sacrifices_by_the_value_of_what_is_offered_does_not_rank_judicial_fitness_without_a_rule_of_transfer
    (Kind : Type)
    (bodily exterior : Kind)
    (offering fitness : Kind → Nat)
    (comparison : offering exterior < offering bodily)
    (transfer : ∀ x y, offering x < offering y → fitness x < fitness y)
    : fitness exterior < fitness bodily := transfer _ _ comparison

/-- ST Suppl. 89.2, arg. 3 Moses and the word spoken. -/
theorem a_teachers_words_can_provide_the_criterion_of_accusation_without_establishing_the_teachers_own_jurisdiction
    (Person : Type)
    (teacher : Person)
    (taught standard office : Person → Prop)
    (instruction : taught teacher)
    (rule : ∀ p, taught p → standard p)
    (transfer : ∀ p, standard p → office p)
    : office teacher := transfer _ (rule _ instruction)

/-- ST Suppl. 89.2, arg. 4 The Son of Man’s unjust trial. -/
theorem the_example_of_christ_supports_a_comparison_with_the_persecuted_only_if_the_ground_of_merit_is_fully_shared
    (Person : Type)
    (christ persecuted : Person)
    (unjustlyJudged qualifies : Person → Prop)
    (examples : unjustlyJudged christ ∧ unjustlyJudged persecuted)
    (title : qualifies christ)
    (parity : ∀ a b, unjustlyJudged a → unjustlyJudged b → qualifies a → qualifies b)
    : qualifies persecuted := parity _ _ examples.1 examples.2 title

/-- ST Suppl. 89.2, arg. 5 The lawful possessor of wealth. -/
theorem a_lower_rank_of_essential_merit_would_prevent_exercising_office_only_if_office_always_required_higher_personal_rank
    (richer poorer : Nat)
    (delegated : Prop)
    (ranking : poorer < richer)
    (restriction : delegated → richer ≤ poorer)
    : ¬ delegated := fun h => (Nat.not_le_of_lt ranking) (restriction h)

/-- ST Suppl. 89.2, s. c. 1 Judgment to the poor. -/
theorem job_supplies_a_textual_assignment_of_judgment_to_the_poor_without_individually_naming_its_recipients
    (Person : Type)
    (recipient : Person)
    (poor receivesJudgment : Person → Prop)
    (job : poor recipient ∧ receivesJudgment recipient)
    : ∃ p, poor p ∧ receivesJudgment p := ⟨recipient,job⟩

/-- ST Suppl. 89.2, s. c. 2 Two cases in the gloss on Matthew. -/
theorem the_gloss_distinguishes_abandoning_all_and_following_from_right_use_of_possessions
    (Person : Type)
    (disciple steward : Person)
    (leaves follows usesRightly judges isJudged : Person → Prop)
    (persons : leaves disciple ∧ follows disciple ∧ usesRightly steward)
    (renunciation : ∀ p, leaves p → follows p → judges p)
    (stewardship : ∀ p, usesRightly p → isJudged p)
    : judges disciple ∧ isJudged steward := ⟨renunciation _ persons.1 persons.2.1,stewardship _ persons.2.2⟩

/-- ST Suppl. 89.2, co. Fitness, humility and disposition. -/
theorem renunciation_as_a_first_disposition_gives_the_judicial_qualification_only_in_the_completed_course_of_following_christ
    (Person : Type)
    (follower other : Person)
    (leaves follows impartial humble taught canCommunicate : Person → Prop)
    (disciples : leaves follower ∧ follows follower ∧ leaves other ∧ ¬ follows other)
    (fitness : ∀ p, leaves p → follows p → impartial p ∧ humble p)
    (formation : ∀ p, leaves p → follows p → taught p)
    (office : ∀ p, taught p → canCommunicate p)
    : (impartial follower ∧ humble follower ∧ canCommunicate follower) ∧ ¬ (∀ p, leaves p → follows p) := by
  obtain ⟨fair,low⟩ := fitness follower disciples.1 disciples.2.1
  exact ⟨⟨fair,low,office follower (formation follower disciples.1 disciples.2.1)⟩,fun h => disciples.2.2.2 (h _ disciples.2.2.1)⟩

/-- ST Suppl. 89.2, ad 1 Twelve seats and more than twelve participants. -/
theorem augustines_two_numerical_readings_of_twelve_are_equally_compatible_with_a_symbolic_universality

    : 3 + 4 = (7 : Nat) ∧ 3 * 4 = (12 : Nat) ∧ 6 + 6 = (12 : Nat) := by decide

/-- ST Suppl. 89.2, ad 2 The cares that choke the word. -/
theorem a_first_disposition_can_be_shared_with_later_works_of_perfection_without_becoming_a_sufficient_condition_in_isolation
    (Person : Type)
    (beginner mature : Person)
    (renounces advanced fit : Person → Prop)
    (stages : renounces beginner ∧ ¬ advanced beginner ∧ renounces mature ∧ advanced mature)
    (requiresProgress : ∀ p, fit p → advanced p)
    (fruit : ∀ p, renounces p → advanced p → fit p)
    : fit mature ∧ ¬ fit beginner := ⟨fruit _ stages.2.2.1 stages.2.2.2,fun h => stages.2.1 (requiresProgress _ h)⟩

/-- ST Suppl. 89.2, ad 3 The teacher as measure and the teacher as judge. -/
theorem the_proposal_that_teaching_completes_judicial_formation_keeps_three_conditions_distinct
    (Person : Type)
    (formed teacherOnly : Person)
    (detached knowsJustice teaches : Person → Prop)
    (completeCase : detached formed ∧ knowsJustice formed ∧ teaches formed)
    (partialCase : teaches teacherOnly ∧ ¬ detached teacherOnly)
    : (∃ p, detached p ∧ knowsJustice p ∧ teaches p) ∧ ¬ (∀ p, teaches p → detached p ∧ knowsJustice p) := ⟨⟨formed,completeCase⟩,fun h => partialCase.2 (h _ partialCase.1).1⟩

/-- ST Suppl. 89.2, ad 4 An injury borne willingly. -/
theorem voluntary_humility_is_a_further_condition_in_the_analogy_with_christs_unjust_trial
    (Person : Type)
    (christ other : Person)
    (lowered freelyAccepts : Person → Prop)
    (examples : lowered christ ∧ freelyAccepts christ ∧ lowered other ∧ ¬ freelyAccepts other)
    : (∃ p, lowered p ∧ freelyAccepts p) ∧ ¬ (∀ p, lowered p → freelyAccepts p) := ⟨⟨christ,examples.1,examples.2.1⟩,fun h => examples.2.2.2 (h _ examples.2.2.1)⟩

/-- ST Suppl. 89.2, ad 5 Two measures of rank. -/
theorem a_lower_rank_of_essential_reward_is_compatible_with_a_delegated_office_over_a_higher_rank
    (Person : Type)
    (minister other : Person)
    (merit : Person → Nat)
    (delegated acts : Person → Person → Prop)
    (rank : merit minister < merit other)
    (commission : delegated minister other)
    (empowerment : ∀ a p, delegated a p → acts a p)
    : acts minister other ∧ ¬ (∀ a p, acts a p → merit p ≤ merit a) := ⟨empowerment _ _ commission,fun h => (Nat.not_le_of_lt rank) (h _ _ (empowerment _ _ commission))⟩

end Aquinas.Supplement
