import Scholasticism.Lombard.ConsentAndFreeJudgmentArguments
import Scholasticism.Aquinas.MoralKindsOfLaw
import Scholasticism.Aquinas.TheCustodianOfTheCommunityAndPublicPromulgation

namespace Aquinas.AnEternalRuleAndItsParticipationInPracticalReason

/-- I-II.91.1, arg. 1. Law is imposed on someone. The objection takes this to require an already existing creature at the time the rule is conceived. -/
theorem eternal_law_would_need_an_eternally_existing_subject_if_a_law_could_only_govern_a_subject_already_actual
    {L P : Type}
    (eternalLaw : L → Prop)
    (eternallyExists governed : P → Prop)
    (imposition : ∀ l, eternalLaw l → ∃ p, eternallyExists p ∧ governed p)
    (creation : ∀ p, governed p → ¬ eternallyExists p) :
    ¬ (∃ l, eternalLaw l) := fun ⟨l,h⟩ => (imposition l h).elim (fun p w => creation p w.2 w.1)

/-- I-II.91.1, ad 1. Aquinas reads Romans 4:17 as permitting divine reference to a creature in foreknowledge. A subject foreordained for governance need not share the eternity of the divine conception. -/
theorem a_foreknown_and_preordained_creature_can_be_intended_by_a_rule_before_it_exists_in_itself
    {P : Type}
    (creature : P)
    (foreknown ordained intended eternallyActual : P → Prop)
    (providence : foreknown creature ∧ ordained creature)
    (direction : ∀ p, foreknown p → ordained p → intended p)
    (temporal : ¬ eternallyActual creature) :
    (intended creature ∧ ¬ eternallyActual creature) ∧ ¬ (∀ p, intended p → eternallyActual p) := by
  have h := direction creature providence.1 providence.2
  exact ⟨⟨h,temporal⟩,fun all => temporal (all creature h)⟩

/-- I-II.91.1, arg. 2. The objection uses the established requirement of promulgation but makes an eternally present hearer essential to an eternal making-known. -/
theorem the_temporality_of_every_recipient_excludes_eternal_promulgation_if_proclamation_must_be_received_contemporaneously
    {N P : Type}
    (eternalLaw proclaimedEternally : N → Prop)
    (eternalRecipient : P → Prop)
    (requirement : ∀ n, eternalLaw n → proclaimedEternally n)
    (audience : ∀ n, proclaimedEternally n → ∃ p, eternalRecipient p)
    (temporality : ∀ p, ¬ eternalRecipient p) :
    ¬ (∃ n, eternalLaw n) := fun ⟨n,h⟩ => (audience n (requirement n h)).elim (fun p e => temporality p e)

/-- I-II.91.1, ad 2. Aquinas names the divine Word and the book of life. An eternal act on the giver’s side and the temporality of every creature’s reception answer different questions. -/
theorem word_and_book_support_eternal_promulgation_on_the_givers_side_while_creaturely_hearing_or_reading_is_temporal
    {M P : Type}
    (word book : M)
    (eternal issued : M → Prop)
    (recipient hearsEternally : P → Prop)
    (ways : eternal word ∧ eternal book)
    (communication : ∀ m, eternal m → issued m)
    (creature : ∀ p, recipient p → ¬ hearsEternally p) :
    (issued word ∧ issued book) ∧ (∀ p, recipient p → ¬ hearsEternally p) := ⟨⟨communication word ways.1,communication book ways.2⟩,creature⟩

/-- I-II.91.1, arg. 3. The objection changes actively ordering other things to their end into being ordered oneself to a further end. Combined with its account of what is eternal this excludes eternal law. -/
theorem an_external_end_would_preclude_an_eternal_law_on_the_supposition_that_only_the_ultimate_end_is_eternal
    {L : Type}
    (law passivelyOrdered eternal : L → Prop)
    (transfer : ∀ l, law l → passivelyOrdered l)
    (ultimate : ∀ l, eternal l → ¬ passivelyOrdered l) :
    ∀ l, law l → ¬ eternal l := fun l h e => ultimate l e (transfer l h)

/-- I-II.91.1, ad 3. The law actively directs things. Its own being ordered to an external end would require a ruler whose end was outside him. Here both law and ultimate end are identified with God. -/
theorem divine_governance_can_direct_the_creature_to_god_without_directing_its_own_law_to_something_other_than_god
    {X : Type}
    (rule god creature : X)
    (ultimate : X → X)
    (ordersTo : X → X → X → Prop)
    (identity : rule = god)
    (endRule : ultimate rule = god)
    (direction : ordersTo rule creature god) :
    ordersTo rule creature god ∧ ultimate rule = rule ∧ ¬ (∃ e, ultimate rule = e ∧ e ≠ rule) := by
  have h := endRule.trans identity.symm
  exact ⟨direction,h,fun ⟨e,he,ne⟩ => ne (he.symm.trans h)⟩

/-- I-II.91.1, s. c.. Aquinas cites Augustine on supreme reason as eternal. In the source dialogue the same standard allows appointment by a responsible people and its transfer when the people become corrupt. The proof exhibits what that example contributes to recognizing the stable measure. -/
theorem augustines_example_of_justly_changed_public_office_distinguishes_a_stable_standard_from_a_rule_that_varies_with_a_peoples_conduct
    {T : Type}
    (earlier later : T)
    (responsible corrupt grantsOffice : T → Prop)
    (first : responsible earlier)
    (second : corrupt later)
    (stableAffirmation : ∀ t, responsible t → grantsOffice t)
    (stableDenial : ∀ t, corrupt t → ¬ grantsOffice t) :
    (grantsOffice earlier ∧ ¬ grantsOffice later) ∧ earlier ≠ later ∧ ¬ (∀ s t, grantsOffice s ↔ grantsOffice t) := by
  have h := stableAffirmation earlier first
  have k := stableDenial later second
  exact ⟨⟨h,k⟩,fun e => k (e ▸ h),fun all => k ((all earlier later).mp h)⟩

/-- I-II.91.2, arg. 1. Augustine requires the best ordering of all things. The redundancy objection depends on counting natural law as a second, independent provision alongside eternal law. -/
theorem the_sufficiency_of_eternal_governance_excludes_natural_law_if_natural_law_is_assumed_to_be_an_independent_addition
    {N : Type}
    (natural : N)
    (genuinelyGiven independent redundant : N → Prop)
    (addition : genuinelyGiven natural → independent natural)
    (sufficiency : ∀ n, independent n → redundant n)
    (economy : ∀ n, genuinelyGiven n → ¬ redundant n) :
    ¬ genuinelyGiven natural := fun h => economy natural h (sufficiency natural (addition h))

/-- I-II.91.2, ad 1. If the natural rule is the received participation of the eternal rule, the two descriptions can trace back to one governing source. Distinct locations in giver and recipient leave the redundancy premise unsupported. -/
theorem an_inward_participation_can_convey_the_eternal_rule_without_establishing_two_independent_governing_principles
    {N S : Type}
    (eternal natural : N)
    (source : N → S)
    (participates : N → N → Prop)
    (reception : participates natural eternal)
    (derivation : ∀ p r, participates p r → source p = source r) :
    source natural = source eternal ∧ ¬ (∀ p r, participates p r → source p ≠ source r) := by
  have h := derivation natural eternal reception
  exact ⟨h,fun all => all natural eternal reception h⟩

/-- I-II.91.2, arg. 2. The objection contrasts natural action in animals with rational and voluntary choice. Its exclusion of a natural rule assumes those modes exhaust the relevant uses of nature. -/
theorem rational_and_voluntary_action_excludes_natural_direction_if_nature_is_taken_to_mean_only_the_mode_of_irrational_appetite
    {P : Type}
    (human : P)
    (actsRationally onlyInstinct directedNaturally : P → Prop)
    (agency : actsRationally human)
    (exclusion : ∀ p, actsRationally p → ¬ onlyInstinct p)
    (restriction : ∀ p, directedNaturally p → onlyInstinct p) :
    ¬ directedNaturally human := fun h => exclusion human agency (restriction human h)

/-- I-II.91.2, ad 2. Reasoning starts from naturally known principles. Desire of a means likewise derives from desire of an end. These dependencies can both be present in a freely elicited choice. -/
theorem the_natural_principles_of_reason_and_the_natural_appetite_for_the_end_supply_two_grounds_of_a_voluntary_choice
    {A : Type}
    (choice : A)
    (reasoned desiresMeans usesFirstTruth desiresEnd voluntary : A → Prop)
    (case : reasoned choice ∧ desiresMeans choice ∧ voluntary choice)
    (intellect : ∀ a, reasoned a → usesFirstTruth a)
    (appetite : ∀ a, desiresMeans a → desiresEnd a) :
    (usesFirstTruth choice ∧ desiresEnd choice ∧ voluntary choice) ∧ ¬ (∀ a, voluntary a → ¬ usesFirstTruth a) := by
  have h := intellect choice case.1
  exact ⟨⟨h,appetite choice case.2.1,case.2.2⟩,fun all => all choice case.2.2 h⟩

/-- I-II.91.2, arg. 3. Aquinas’s objector makes lesser subjection follow increasing freedom. It then transfers the exclusion attributed to animals to the freer human case. -/
theorem less_subjection_for_freer_agents_would_exclude_natural_law_for_man_if_animal_and_human_subjection_shared_one_scale
    {P : Type}
    (human beast : P)
    (freer : P → P → Prop)
    (underLaw : P → Prop)
    (choice : freer human beast)
    (animalCase : ¬ underLaw beast)
    (inverse : ∀ p q, freer p q → underLaw p → underLaw q) :
    ¬ underLaw human := fun h => animalCase (inverse human beast choice h)

/-- I-II.91.2, ad 3. Both kinds of creature participate in direction under providence. Aquinas reserves the proper use of law to the rational participation and permits likeness in the other case. -/
theorem human_and_animal_participation_in_eternal_direction_differ_in_the_rational_mode_required_for_the_proper_use_of_law
    {P : Type}
    (human beast : P)
    (shares rational properLaw analogous : P → Prop)
    (both : shares human ∧ shares beast)
    (modes : rational human ∧ ¬ rational beast)
    (proper : ∀ p, shares p → (properLaw p ↔ rational p))
    (likeness : ∀ p, shares p → ¬ rational p → analogous p) :
    properLaw human ∧ (analogous beast ∧ ¬ properLaw beast) ∧ human ≠ beast := ⟨(proper human both.1).2 modes.1,⟨likeness beast both.2 modes.2,fun h => modes.2 ((proper beast both.2).1 h)⟩,fun e => modes.2 (e ▸ modes.1)⟩

/-- I-II.91.2, s. c.. The Master distinguishes discerning good and evil from choosing the known good in II.24.3. The Pauline gloss distinguishes this discernment from possessing the written Mosaic law. With Aquinas’s account of rational participation these jointly explain how a subject can direct action, even on an occasion when the choice falls short of the good recognized. -/
theorem a_gentile_can_discern_good_and_evil_without_possessing_the_written_mosaic_law_in_the_gloss_on_romans_two
    {O A : Type}
    (wrong right : O)
    (good evil : A)
    (chosen : O → A)
    (judgesGood judgesEvil : O → A → Prop)
    (rationalShare directsSelf hasWritten aided : O → Prop)
    (participants : ∀ c, rationalShare c)
    (gloss : ∀ c, rationalShare c → judgesGood c good ∧ judgesEvil c evil)
    (selfDirection : ∀ c, (judgesGood c good ∧ judgesEvil c evil) → directsSelf c)
    (gentile : ¬ hasWritten wrong)
    (opposed : ∀ c a, judgesEvil c a → ¬ judgesGood c a)
    (wrongChoice : chosen wrong = evil)
    (rightChoice : chosen right = good)
    (aid : ∀ c, chosen c = good → aided c) :
    (judgesGood wrong good ∧ judgesEvil wrong (chosen wrong) ∧ directsSelf wrong ∧ ¬ hasWritten wrong) ∧ (chosen wrong ≠ good ∧ aided right) ∧ ¬ (∀ c a, judgesGood c a → chosen c = a) := by
  have choice := Lombard.discerning_the_good_and_the_evil_does_not_ensure_choice_of_the_good_that_one_discerns wrong right good evil chosen judgesGood judgesEvil aided (fun c => gloss c (participants c)) opposed wrongChoice rightChoice aid
  have direction := Aquinas.MoralKindsOfLaw.rational_participation_in_eternal_law_accounts_for_natural_law rationalShare (fun c => judgesGood c good ∧ judgesEvil c evil) directsSelf wrong (participants wrong) gloss selfDirection
  exact ⟨⟨choice.1.1,choice.1.2.1,direction,gentile⟩,⟨choice.1.2.2,choice.2.1.2⟩,choice.2.2⟩

/-- I-II.91.3, arg. 1. The objection transfers the completeness of the divine ordering to the natural participation in it. The claim that every particular directive is already received is the step awaiting justification. -/
theorem if_a_participant_received_every_determination_of_eternal_law_no_further_human_determination_would_be_needed
    {C : Type}
    (eternallyOrdered naturallySettled requiresDetermination : C → Prop)
    (providence : ∀ c, eternallyOrdered c)
    (transfer : ∀ c, eternallyOrdered c → naturallySettled c)
    (sufficiency : ∀ c, naturallySettled c → ¬ requiresDetermination c) :
    ¬ (∃ c, requiresDetermination c) := fun ⟨c,h⟩ => sufficiency c (transfer c (providence c)) h

/-- I-II.91.3, ad 1. The analogy with speculative first principles distinguishes participation in a common principle from possession of all its particular determinations. A local question can remain open under a common rule. -/
theorem sharing_a_general_practical_principle_need_not_supply_the_local_determination_of_every_case_it_orders
    {C : Type}
    (caseUnderRule : C)
    (sharesGeneral needsFurther determinedByNature : C → Prop)
    (principle : sharesGeneral caseUnderRule)
    (openCase : ¬ determinedByNature caseUnderRule)
    (practical : ∀ c, sharesGeneral c → ¬ determinedByNature c → needsFurther c) :
    (sharesGeneral caseUnderRule ∧ needsFurther caseUnderRule) ∧ ¬ (∀ c, sharesGeneral c → determinedByNature c) := ⟨⟨principle,practical caseUnderRule principle openCase⟩,fun all => openCase (all caseUnderRule principle)⟩

/-- I-II.91.3, arg. 2. In speculative knowledge the independently existing thing measures the mind. The objection generalizes the privation of measure across the whole field of action. -/
theorem aristotles_measure_argument_would_exclude_a_human_law_if_reason_could_measure_no_kind_of_object
    {N : Type}
    (humanLaw : N → Prop)
    (suppliesMeasure : N → Prop)
    (requirement : ∀ n, humanLaw n → suppliesMeasure n)
    (generalization : ∀ n, ¬ suppliesMeasure n) :
    ¬ (∃ n, humanLaw n) := fun ⟨n,h⟩ => generalization n (requirement n h)

/-- I-II.91.3, ad 2. The reply confines the practical rule to human action. Things existing by nature and things to be done by an agent are different objects for the two uses of measure. -/
theorem a_principle_of_human_reason_can_measure_things_to_be_done_while_receiving_its_measure_from_things_in_nature
    {X : Type}
    (deed naturalThing : X)
    (toBeDone alreadyNatural measuredByReason : X → Prop)
    (objects : toBeDone deed ∧ alreadyNatural naturalThing)
    (practice : ∀ x, toBeDone x → measuredByReason x)
    (nature : ∀ x, alreadyNatural x → ¬ measuredByReason x) :
    (measuredByReason deed ∧ ¬ measuredByReason naturalThing) ∧ deed ≠ naturalThing := by
  have h := practice deed objects.1
  have k := nature naturalThing objects.2
  exact ⟨⟨h,k⟩,fun e => k (e ▸ h)⟩

/-- I-II.91.3, arg. 3. The objection reads Wisdom’s description of mortal judgment together with an unqualified standard of certainty for every measure. -/
theorem the_uncertainty_of_human_deliberation_excludes_law_only_if_every_measure_requires_demonstrative_certainty
    {N : Type}
    (humanLegal humanJudgment infallible : N → Prop)
    (origin : ∀ n, humanLegal n → humanJudgment n)
    (wisdom : ∀ n, humanJudgment n → ¬ infallible n)
    (criterion : ∀ n, humanLegal n → infallible n) :
    ¬ (∃ n, humanLegal n) := fun ⟨n,h⟩ => wisdom n (origin n h) (criterion n h)

/-- I-II.91.3, ad 3. The appropriate certainty of a measure depends on the kind of object measured. A directive reaching the available precision in contingent actions can qualify even without the infallibility of demonstration. -/
theorem adequacy_to_contingent_action_need_not_equal_the_certainty_of_a_demonstration
    {N : Type}
    (directive : N)
    (adequateInKind measure infallible : N → Prop)
    (practical : adequateInKind directive ∧ ¬ infallible directive)
    (withinKind : ∀ n, adequateInKind n → measure n) :
    (measure directive ∧ ¬ infallible directive) ∧ ¬ (∀ n, measure n → infallible n) := by
  have h := withinKind directive practical.1
  exact ⟨⟨h,practical.2⟩,fun all => practical.2 (all directive h)⟩

/-- I-II.91.3, s. c.. Augustine’s distinction of temporal and eternal law is exemplified by changes in who confers public office. A law whose provisions change at a different time gives a witness of temporal human law. -/
theorem the_temporal_ordinance_in_augustines_dialogue_can_change_justly_while_the_supreme_standard_is_unaltered
    {N T : Type}
    (civic supreme : N)
    (first later : T)
    (applies : N → T → Prop)
    (human : N → Prop)
    (firstOrder : applies civic first ∧ ¬ applies civic later)
    (standard : ∀ t, applies supreme t)
    (temporalAuthority : human civic) :
    (human civic ∧ applies civic first ∧ ¬ applies civic later) ∧ civic ≠ supreme := ⟨⟨temporalAuthority,firstOrder⟩,fun e => firstOrder.2 (e ▸ standard later)⟩

end Aquinas.AnEternalRuleAndItsParticipationInPracticalReason
