import Scholasticism.Aquinas.SupplementPublicJudgmentAndEnumeration

namespace Aquinas.Supplement

/-- ST Suppl. 88.1, arg. 1 Nahum and the same matter. -/
theorem a_second_hearing_of_the_same_person_violates_the_objections_rule_only_if_the_object_is_the_same
    (Kind : Type)
    (first last : Kind)
    (matter : Kind → Nat)
    (judged : Kind → Prop)
    (already : judged first)
    (another : first ≠ last)
    (identityOfMatter : matter first = matter last)
    (restriction : ∀ a b, judged a → judged b → matter a = matter b → a = b)
    : ¬ judged last := fun h => another (restriction _ _ already h identityOfMatter)

/-- ST Suppl. 88.1, arg. 2 The priority of judgment to execution. -/
theorem an_already_executed_sentence_excludes_a_later_judgment_only_if_it_is_the_same_complete_sentence
    (earlier last : Nat)
    (fullEffect : Prop)
    (prior : earlier < last)
    (alreadyComplete : fullEffect)
    (orderRule : fullEffect → last ≤ earlier)
    : False := (Nat.not_le_of_lt prior) (orderRule alreadyComplete)

/-- ST Suppl. 88.1, arg. 3 The need for an undetermined question. -/
theorem a_determined_individual_verdict_excludes_a_later_hearing_only_if_resolving_individual_doubt_is_its_only_end
    (laterHearing individualDoubt resolved : Prop)
    (determined : resolved)
    (excludes : resolved → ¬ individualDoubt)
    (soleEnd : laterHearing → individualDoubt)
    : ¬ laterHearing := fun h => excludes determined (soleEnd h)

/-- ST Suppl. 88.1, s. c. 1 The Ninevites at judgment. -/
theorem matthews_ninevites_place_a_judicial_act_among_the_raised
    (Person : Type)
    (ninevite : Person)
    (rises participates judgesByComparison : Person → Prop)
    (matthew : rises ninevite ∧ judgesByComparison ninevite)
    (judicial : ∀ p, judgesByComparison p → participates p)
    : ∃ p, rises p ∧ participates p := ⟨ninevite,matthew.1,judicial _ matthew.2⟩

/-- ST Suppl. 88.1, s. c. 2 John’s resurrection of judgment. -/
theorem the_judgment_named_in_johns_distinction_between_two_resurrections_supplies_a_judicial_end
    (Person : Type)
    (subject : Person)
    (didEvil risesToJudgment judgedAfter : Person → Prop)
    (caseHere : didEvil subject)
    (john : ∀ p, didEvil p → risesToJudgment p)
    (gloss : ∀ p, risesToJudgment p → judgedAfter p)
    : ∃ p, didEvil p ∧ judgedAfter p := ⟨subject,caseHere,gloss _ (john _ caseHere)⟩

/-- ST Suppl. 88.1, co. Institution, government and completion. -/
theorem governance_for_anothers_benefit_can_differ_from_a_final_public_order_according_to_each_persons_own_due
    (Person : Type)
    (witness : Person)
    (presentAward finalAward due : Person → Nat)
    (delay : presentAward witness < due witness)
    (completion : ∀ p, finalAward p = due p)
    : (∃ p, presentAward p ≠ finalAward p) ∧ ¬ (∀ p, presentAward p = due p) := ⟨⟨witness,fun h => Nat.ne_of_lt delay (h.trans (completion witness))⟩,fun h => Nat.ne_of_lt delay (h witness)⟩

/-- ST Suppl. 88.1, co. The end of a providential association. -/
theorem removing_the_end_of_mutual_temporal_improvement_removes_the_stated_reason_for_leaving_the_two_groups_mixed
    (Kind : Type)
    (last : Kind)
    (mustMix canBenefit : Kind → Prop)
    (purpose : ∀ stage, mustMix stage → canBenefit stage)
    (finality : ¬ canBenefit last)
    : ¬ mustMix last := fun h => finality (purpose _ h)

/-- ST Suppl. 88.1, ad 1 The person alone and within the community. -/
theorem completion_of_one_penalty_in_two_respects_does_not_require_two_penalties_on_the_same_respect
    (soul bodily : Nat)
    (completion : 0 < bodily)
    : (soul,0) ≠ (soul,bodily) ∧ (soul,(0:Nat)).1 = (soul,bodily).1 := by
  constructor
  · intro eq
    have h : (0:Nat) = bodily := congrArg Prod.snd eq
    omega
  · rfl

/-- ST Suppl. 88.1, ad 2 Which effects already obtain?. -/
theorem earlier_recompense_need_not_exhaust_the_completed_recompense_when_bodily_and_common_goods_are_added
    (priorShare bodily common : Nat)
    (additional : 0 < bodily ∨ 0 < common)
    : priorShare < priorShare + bodily + common := by omega

/-- ST Suppl. 88.1, ad 3 The diagonal of a knowledge relation. -/
theorem everyone_knowing_their_own_outcome_does_not_yield_everyone_knowing_every_outcome
    (Person : Type)
    (first second : Person)
    (different : first ≠ second)
    : (∀ p : Person, p = p) ∧ ¬ (∀ p q : Person, p = q) := ⟨fun _ => rfl,fun every => different (every first second)⟩

/-- ST Suppl. 88.2, arg. 1 Augustine’s undetermined number of days. -/
theorem uncertainty_about_the_duration_between_two_dates_does_not_identify_the_mode_of_speech_without_a_timing_rule
    (mental durationSettled vocal : Prop)
    (unknown : ¬ durationSettled)
    (hypothesis : mental → durationSettled)
    (alternatives : mental ∨ vocal)
    : vocal := alternatives.elim (fun h => False.elim (unknown (hypothesis h))) id

/-- ST Suppl. 88.2, arg. 2 Gregory on those who hear the judge. -/
theorem an_exclusive_class_of_hearers_would_preclude_identifying_that_hearing_with_a_universal_disclosure
    (Person : Type)
    (unbeliever : Person)
    (believes hears knows : Person → Prop)
    (boundary : ¬ believes unbeliever)
    (onlyBelievers : ∀ p, hears p → believes p)
    (common : ∀ p, knows p)
    : knows unbeliever ∧ ¬ hears unbeliever := ⟨common _,fun h => boundary (onlyBelievers _ h)⟩

/-- ST Suppl. 88.2, arg. 3 An argument by analogy between sight and hearing. -/
theorem bodily_visibility_implies_vocal_audibility_only_under_a_cross_sensory_parity_premise
    (Person : Type)
    (judge : Person)
    (visible publiclyIdentified vocal : Person → Prop)
    (appearance : visible judge)
    (sight : ∀ p, visible p → publiclyIdentified p)
    (parity : ∀ p, publiclyIdentified p → vocal p)
    : vocal judge := parity _ (sight _ appearance)

/-- ST Suppl. 88.2, s. c. 1 The book of life and simultaneous judgment. -/
theorem successive_distinct_utterances_cannot_all_occur_at_one_and_the_same_instant
    (first second : Nat)
    (spokenAt : Nat → Nat)
    (sequence : spokenAt first < spokenAt second)
    : ¬ (∃ t, spokenAt first = t ∧ spokenAt second = t) := successive_lamentation_precludes_a_single_instant_only_if_the_acts_of_attention_themselves_are_distinct_in_time first second spokenAt sequence

/-- ST Suppl. 88.2, s. c. 2 Proportion between testimony and sentence. -/
theorem a_sentence_corresponding_in_mode_to_inward_testimony_can_itself_be_understood_inwardly
    (Kind : Type)
    (witness verdict : Kind)
    (mode : Kind → Nat)
    (inward : Nat)
    (romans : mode witness = inward)
    (correspondence : mode verdict = mode witness)
    : mode verdict = inward := correspondence.trans romans

/-- ST Suppl. 88.2, co. A probable account of mental pronouncement. -/
theorem speaking_all_the_deeds_requires_at_least_the_lower_bound_which_rules_out_a_short_universal_reading
    (entries lower reading speaking deadline : Nat)
    (cost : entries * lower ≤ reading)
    (comparison : reading ≤ speaking)
    (excess : deadline < entries * lower)
    : ¬ speaking ≤ deadline := fun h => a_positive_uniform_reading_time_would_bound_the_number_of_entries_that_can_be_read_before_a_deadline entries lower deadline reading (Nat.le_trans comparison h) cost excess

/-- ST Suppl. 88.2, ad 1 Why Augustine leaves duration uncertain. -/
theorem two_admissible_modes_with_different_durations_leave_the_duration_unsettled
    (Kind : Type)
    (vocal mental : Kind)
    (possible : Kind → Prop)
    (duration : Kind → Nat)
    (options : possible vocal ∧ possible mental)
    (orderGiven : duration mental < duration vocal)
    : ¬ (∃ n, ∀ k, possible k → duration k = n) := fun ⟨_,h⟩ => Nat.ne_of_lt orderGiven ((h _ options.2).trans (h _ options.1).symm)

/-- ST Suppl. 88.2, ad 2 Common knowledge and a special criterion. -/
theorem a_universally_disclosed_history_is_compatible_with_a_rule_addressed_to_those_who_received_a_particular_law
    (Person : Type)
    (believer other : Person)
    (knows received judgedByWord : Person → Prop)
    (publicScope : ∀ p, knows p)
    (histories : received believer ∧ ¬ received other)
    (criterion : ∀ p, judgedByWord p ↔ received p)
    : knows believer ∧ knows other ∧ judgedByWord believer ∧ ¬ judgedByWord other := ⟨publicScope _,publicScope _,(criterion _).mpr histories.1,fun h => histories.2 ((criterion _).mp h)⟩

/-- ST Suppl. 88.2, ad 3 Different temporal structures of seeing and speaking. -/
theorem instant_identification_by_sight_does_not_give_a_zero_duration_for_articulating_distinct_entries
    (appearance firstWord lastWord : Nat)
    (recognition : appearance = firstWord)
    (sequence : firstWord < lastWord)
    : appearance < lastWord ∧ appearance ≠ lastWord := ⟨recognition ▸ sequence,Nat.ne_of_lt (recognition ▸ sequence)⟩

end Aquinas.Supplement
