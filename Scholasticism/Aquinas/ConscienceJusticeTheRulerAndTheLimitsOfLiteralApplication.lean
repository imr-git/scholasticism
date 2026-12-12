import Scholasticism.Aquinas.EquityLegislativeIntentionAndTheScopeOfJudgmentDisputed
import Scholasticism.Aquinas.TheGeneralityOfCivilRulesPublicCapacityAndTheActsOfVirtue

namespace Aquinas.ConscienceJusticeTheRulerAndTheLimitsOfLiteralApplication

/-- I-II.96.4, arg. 1. The objection places a civil authority below divine judgment. It assumes that binding conscience must signify jurisdiction over that judgment. -/
theorem the_lesser_authoritys_inability_to_govern_a_higher_tribunal_excludes_obligation_in_conscience_only_if_it_lacks_a_delegated_ground
    {N : Type}
    (humanLaw : N)
    (rulesDivineJudgment binds : N → Prop)
    (lower : ¬ rulesDivineJudgment humanLaw)
    (identification : ∀ n, binds n → rulesDivineJudgment n) :
    ¬ binds humanLaw := fun h => lower (identification humanLaw h)

/-- I-II.96.4, ad 1. Romans 13 is applied to what belongs within the order of authority. The proof preserves the qualification on scope in relating resistance to the delegated power and resistance to the higher ordinance. -/
theorem resistance_to_a_lawful_exercise_of_delegated_authority_can_have_a_moral_consequence_without_giving_a_subordinate_authority_power_over_god
    {C : Type}
    (caseAct : C)
    (withinCompetence resists violatesHigher answerable : C → Prop)
    (case : withinCompetence caseAct ∧ resists caseAct)
    (delegation : ∀ c, withinCompetence c → resists c → violatesHigher c)
    (conscience : ∀ c, violatesHigher c → answerable c) :
    violatesHigher caseAct ∧ answerable caseAct := by
  have h := delegation caseAct case.1 case.2
  exact ⟨h,conscience caseAct h⟩

/-- I-II.96.4, arg. 2. The objection invokes the tradition condemned in Matthew 15. At most the example refutes the obligation of every enactment indiscriminately. -/
theorem the_tradition_that_voids_a_divine_command_in_matthew_yields_a_counterexample_to_universal_obligation
    {N : Type}
    (tradition : N)
    (madeByHumans voidsDivine binds : N → Prop)
    (matthew : madeByHumans tradition ∧ voidsDivine tradition)
    (conscience : ∀ n, voidsDivine n → ¬ binds n) :
    ¬ (∀ n, madeByHumans n → binds n) := fun all => conscience tradition matthew.2 (all tradition matthew.1)

/-- I-II.96.4, ad 2. Aquinas expressly restricts the objection to a conflicting mandate. The original argument about the divine good supplies the conclusion about obligation. The further conclusion concerns the competence of the human lawgiver. -/
theorem a_rule_contrary_to_a_divine_command_lies_outside_the_authoritys_moral_competence_and_cannot_bind_to_compliance
    {N : Type}
    (rule : N)
    (contrary compatible binds withinOffice : N → Prop)
    (conflict : contrary rule)
    (opposition : ∀ n, contrary n → ¬ compatible n)
    (conscience : ∀ n, binds n → compatible n)
    (delegated : ∀ n, withinOffice n → compatible n) :
    ¬ binds rule ∧ ¬ withinOffice rule := ⟨Aquinas.MoralForceOfLaw.a_command_contrary_to_divine_good_cannot_bind_to_compliance contrary compatible binds rule conflict opposition conscience,fun h => opposition rule conflict (delegated rule h)⟩

/-- I-II.96.4, arg. 3. Isaiah 10 denounces judgment against the poor. Where avoiding such a burden is conceded as lawful, the case contradicts obligation to comply merely because a statute exists. -/
theorem isaiahs_unjust_burden_on_the_poor_challenges_a_claim_that_every_enactment_binds_by_its_mere_enactment
    {N : Type}
    (burden : N)
    (enacted mayDecline mustComply : N → Prop)
    (isaiah : enacted burden ∧ mayDecline burden)
    (incompatible : ∀ n, mustComply n → ¬ mayDecline n) :
    ¬ (∀ n, enacted n → mustComply n) := fun all => incompatible burden (all burden isaiah.1) isaiah.2

/-- I-II.96.4, ad 3. Unjust burdens exceed the moral scope of the granted power. Aquinas expressly qualifies his answer by scandal or greater detriment. The proof distinguishes what the rule itself requires from a further obligation grounded in circumstances. -/
theorem absence_of_a_duty_from_an_unjust_burden_can_coexist_with_an_independent_reason_to_prevent_a_graver_wrong
    {N : Type}
    (safe risky : N)
    (unjust dutyFromStatute createsFurtherHarm dutyForOthers : N → Prop)
    (burdens : unjust safe ∧ unjust risky)
    (limit : ∀ n, unjust n → ¬ dutyFromStatute n)
    (consequences : ¬ createsFurtherHarm safe ∧ createsFurtherHarm risky)
    (secondary : ∀ n, dutyForOthers n ↔ createsFurtherHarm n) :
    (¬ dutyFromStatute safe ∧ ¬ dutyForOthers safe) ∧ (¬ dutyFromStatute risky ∧ dutyForOthers risky) := ⟨⟨limit safe burdens.1,fun h => consequences.1 ((secondary safe).1 h)⟩,⟨limit risky burdens.2,(secondary risky).2 consequences.2⟩⟩

/-- I-II.96.4, s. c.. The testimony from 1 Peter 2 links endurance and consciousness of God. This gives a reason in conscience for a response by the sufferer while leaving the burden unjust. -/
theorem first_peter_allows_a_conscientious_motive_for_bearing_an_injustice_without_making_the_injustice_itself_just
    {P : Type}
    (sufferer : P)
    (enduresForConscience wrongSuffered conscientiouslyActs : P → Prop)
    (testimony : enduresForConscience sufferer ∧ wrongSuffered sufferer)
    (motive : ∀ p, enduresForConscience p → conscientiouslyActs p) :
    (conscientiouslyActs sufferer ∧ wrongSuffered sufferer) ∧ ¬ (∀ p, conscientiouslyActs p → ¬ wrongSuffered p) := by
  have h := motive sufferer testimony.1
  exact ⟨⟨h,testimony.2⟩,fun all => all sufferer h testimony.2⟩

/-- I-II.96.4, co.. Aquinas identifies three conditions for justice in the end, the maker’s commission, and proportional burdens. Holding two conditions constant while varying the third shows why even an enactment aimed at public benefit can be unjust. -/
theorem a_common_purpose_and_a_competent_lawmaker_do_not_make_a_burden_just_if_its_distribution_lacks_proportion
    {N : Type}
    (equitable unequal : N)
    (common authorized proportionate just : N → Prop)
    (ends : common equitable ∧ common unequal)
    (offices : authorized equitable ∧ authorized unequal)
    (forms : proportionate equitable ∧ ¬ proportionate unequal)
    (criterion : ∀ n, just n ↔ common n ∧ authorized n ∧ proportionate n) :
    (just equitable ∧ ¬ just unequal) ∧ ¬ (∀ n, common n → authorized n → just n) := by
  have good := (criterion equitable).2 ⟨ends.1,offices.1,forms.1⟩
  have bad := fun h => forms.2 ((criterion unequal).1 h).2.2
  exact ⟨⟨good,bad⟩,fun all => bad (all unequal ends.2 offices.2)⟩

/-- I-II.96.5, arg. 1. First Timothy 1 describes for whom the law is laid down. The objection assumes that every person directed by it belongs to the group singled out by that description. -/
theorem the_pauline_statement_that_law_is_not_laid_down_for_the_just_excludes_all_subjection_only_if_these_predicates_coincide
    {P : Type}
    (justPerson : P)
    (imposed directed : P → Prop)
    (timothy : ¬ imposed justPerson)
    (identification : ∀ p, directed p → imposed p) :
    ¬ directed justPerson := fun h => timothy (identification justPerson h)

/-- I-II.96.5, ad 1. Aquinas joins the law written on the heart in Romans 2 to the willing mode of action. His prior distinction of direction and coercion explains the restricted sense of 1 Timothy 1. -/
theorem a_person_who_fulfills_the_law_willingly_can_be_directed_by_it_while_first_timothy_excludes_coercion_in_that_case
    {P : Type}
    (justPerson : P)
    (written willing directed coerced : P → Prop)
    (romans : written justPerson)
    (interior : ∀ p, written p → willing p)
    (direction : ∀ p, willing p → directed p)
    (force : ∀ p, coerced p → ¬ willing p) :
    (directed justPerson ∧ ¬ coerced justPerson) ∧ ¬ (∀ p, directed p → coerced p) := by
  have h := Aquinas.MoralForceOfLaw.direction_by_law_and_coercion_by_law_differ willing directed coerced justPerson (interior justPerson romans) direction force
  exact ⟨h,fun all => h.2 (all justPerson h.1)⟩

/-- I-II.96.5, arg. 2. The Urban canon concerns a particular conflict of obligations. The objection extends the private law of a Spirit-led person to exclude public subjection generally. -/
theorem the_private_law_of_the_spirit_excludes_every_public_requirement_only_if_the_canon_applies_to_all_public_matters_without_qualification
    {P : Type}
    (believer : P)
    (spiritLed underPrivate publiclyConstrained : P → Prop)
    (romans : spiritLed believer)
    (adoption : ∀ p, spiritLed p → underPrivate p)
    (broadReading : ∀ p, underPrivate p → ¬ publiclyConstrained p) :
    ¬ publiclyConstrained believer := broadReading believer (adoption believer romans)

/-- I-II.96.5, ad 2. First Peter supplies the affirmative instance of public obedience for God’s sake. The qualification from the higher law applies to the conflicting prescription, so the inference to general exemption fails. -/
theorem direction_by_the_spirit_can_require_obedience_to_one_human_rule_and_preclude_obedience_to_another_that_conflicts_with_it
    {N : Type}
    (justRule conflictingRule : N)
    (human consistent commandedToObey : N → Prop)
    (civil : human justRule ∧ human conflictingRule)
    (tests : consistent justRule ∧ ¬ consistent conflictingRule)
    (peter : ∀ n, human n → consistent n → commandedToObey n)
    (priority : ∀ n, commandedToObey n → consistent n) :
    (commandedToObey justRule ∧ ¬ commandedToObey conflictingRule) ∧ ¬ (∀ n, human n → ¬ commandedToObey n) := by
  have y := peter justRule civil.1 tests.1
  have n := fun h => tests.2 (priority conflictingRule h)
  exact ⟨⟨y,n⟩,fun all => all justRule civil.1 y⟩

/-- I-II.96.5, arg. 3. The objector cites the maxim on the prince being released from the laws. It assumes that whatever remains subject to a norm must be exposed to coercion under it. -/
theorem the_roman_jurists_immunity_of_the_prince_would_remove_every_obligation_only_if_all_direction_were_coercive
    {P : Type}
    (prince : P)
    (coercible directed : P → Prop)
    (jurist : ¬ coercible prince)
    (identification : ∀ p, directed p → coercible p) :
    ¬ directed prince := fun h => jurist (identification prince h)

/-- I-II.96.5, ad 3. Cassiodorus reads the Psalm through the jurisdiction of David as king. The Leonine text has rex and its apparatus records lex, the Corpus reading. Augustine separately interprets the verse through the innocence of Christ as judge. Aquinas excludes human coercion of the prince on his constitutional premises. Reciprocity of the law he imposes and accountability before God retain their force. -/
theorem the_royal_defendants_lack_of_a_human_judge_does_not_remove_his_accountability_before_god_or_the_laws_direction_over_his_acts
    {P : Type}
    (king : P)
    (judgedByHuman judgedByGod setsRule owesObservance : P → Prop)
    (psalm : ¬ judgedByHuman king)
    (divine : judgedByGod king)
    (legislation : setsRule king)
    (reciprocity : ∀ p, setsRule p → owesObservance p) :
    (¬ judgedByHuman king ∧ judgedByGod king ∧ owesObservance king) ∧ ¬ (∀ p, ¬ judgedByHuman p → ¬ owesObservance p) := by
  have h := reciprocity king legislation
  exact ⟨⟨psalm,divine,h⟩,fun all => all king psalm h⟩

/-- I-II.96.5, s. c.. Romans 13 speaks of subjection to higher powers. Jurisdiction specifies the relation needed to move from being subject to a power to being directed by a law of that power. -/
theorem the_universal_exhortation_in_romans_carries_a_person_to_the_law_of_the_authority_having_jurisdiction_over_that_person
    {P G N : Type}
    (person : P)
    (authority : G)
    (law : N)
    (subjectTo : P → G → Prop)
    (issued : G → N → Prop)
    (directed : P → N → Prop)
    (romans : subjectTo person authority)
    (enactment : issued authority law)
    (competence : ∀ p g n, subjectTo p g → issued g n → directed p n) :
    directed person law := competence person authority law romans enactment

/-- I-II.96.6, arg. 1. The objection quotes True Religion. The jurist’s commission to apply an existing rule differs from authority to revise it. Identifying any nonliteral application with revision supplies the step to the objection’s conclusion. -/
theorem augustines_restriction_on_judging_an_established_law_would_exclude_equitable_application_if_every_exception_were_a_revision
    {P N : Type}
    (judge : P)
    (rule : N)
    (commissioned mayRevise decidesException : P → N → Prop)
    (office : commissioned judge rule)
    (limit : ¬ mayRevise judge rule)
    (identification : ∀ p n, decidesException p n → mayRevise p n) :
    ¬ (∀ p n, commissioned p n → mayRevise p n) ∧ ¬ decidesException judge rule := ⟨Aquinas.EquityLegislativeIntentionAndTheScopeOfJudgmentDisputed.augustines_distinction_between_applying_an_established_law_and_revising_it_survives_in_the_objection commissioned mayRevise judge rule office limit,fun h => limit (identification judge rule h)⟩

/-- I-II.96.6, ad 1. The reply distinguishes judgment of a particular case from judgment about the law itself. The central result on urgent necessity exhibits a case outside literal observance. The rule can still stand. -/
theorem a_judgment_that_the_words_do_not_fit_an_emergency_can_leave_the_general_law_still_valid
    {C : Type}
    (emergency : C)
    (literalHarms urgent cannotConsult exemptLiteral : C → Prop)
    (ruleRemainsValid : Prop)
    (danger : literalHarms emergency)
    (haste : urgent emergency)
    (timeLimit : ∀ c, urgent c → cannotConsult c)
    (commonEnd : ∀ c, literalHarms c → cannotConsult c → exemptLiteral c)
    (validity : ruleRemainsValid) :
    (exemptLiteral emergency ∧ ruleRemainsValid) ∧ ¬ (∀ c, exemptLiteral c → ¬ ruleRemainsValid) := by
  have h := Aquinas.MoralForceOfLaw.urgent_exception_follows_the_purpose_of_the_common_rule literalHarms urgent cannotConsult exemptLiteral emergency danger haste timeLimit commonEnd
  exact ⟨⟨h,validity⟩,fun all => all emergency h validity⟩

/-- I-II.96.6, arg. 2. The objector moves from lack of legislative office to denial of any ability to follow the legislator’s intent in a particular case. He must classify every such judgment as a reserved interpretation. -/
theorem the_reservation_of_authoritative_interpretation_to_a_lawmaker_yields_a_ban_on_every_subjects_case_judgment_only_if_the_two_acts_are_identical
    {P : Type}
    (subject : P)
    (legislates formallyInterprets followsIntent : P → Prop)
    (office : ¬ legislates subject)
    (monopoly : ∀ p, formallyInterprets p → legislates p)
    (scope : ∀ p, followsIntent p → formallyInterprets p) :
    ¬ followsIntent subject := fun h => office (monopoly subject (scope subject h))

/-- I-II.96.6, ad 2. Aquinas concedes the reservation of authoritative interpretation in a case of doubt. His account of equity distinguishes this from a manifest case, and the reply gives literal observance or consultation as the alternatives when doubt persists. -/
theorem a_manifest_exception_and_a_doubtful_case_give_different_conditions_for_private_judgment_and_consultation
    {C : Type}
    (apparent doubtfulCase : C)
    (manifest doubtful requiresInterpretation followsWordsOrConsults : C → Prop)
    (clearCase : manifest apparent)
    (distinction : ∀ c, manifest c → ¬ doubtful c)
    (domain : ∀ c, requiresInterpretation c → doubtful c)
    (uncertainty : doubtful doubtfulCase)
    (procedure : ∀ c, doubtful c → followsWordsOrConsults c) :
    ¬ requiresInterpretation apparent ∧ followsWordsOrConsults doubtfulCase ∧ apparent ≠ doubtfulCase := by
  have restriction := Aquinas.EquityLegislativeIntentionAndTheScopeOfJudgmentDisputed.manifest_application_and_authoritative_interpretation_in_doubt_have_different_conditions manifest doubtful requiresInterpretation apparent clearCase distinction domain
  exact ⟨restriction,procedure doubtfulCase uncertainty,fun e => distinction apparent clearCase (e ▸ uncertainty)⟩

/-- I-II.96.6, arg. 3. The objection invokes Proverbs 8 for the wisdom of legislators. It adds a claim about their capacity for expression that does not follow from wisdom alone. -/
theorem the_wisdom_of_lawgivers_entails_verbal_exhaustiveness_only_if_a_wise_person_specifies_every_case_in_advance
    {P C : Type}
    (legislator : P)
    (wise : P → Prop)
    (expresses : P → C → Prop)
    (proverbs : wise legislator)
    (exhaustive : ∀ p, wise p → ∀ c, expresses p c) :
    ∀ c, expresses legislator c := exhaustive legislator proverbs

/-- I-II.96.6, ad 3. The reply gives two grounds, human inability to foresee all singulars and the confusion of trying to express every unusual case even when one can foresee it. The second defeats the inference from foresight to express provision. -/
theorem the_reason_to_omit_a_rare_case_from_general_wording_can_persist_even_if_the_case_has_been_foreseen
    {C : Type}
    (rare : C)
    (foreseen ordinarilyOccurs expresslyCovered : C → Prop)
    (insight : foreseen rare)
    (exceptional : ¬ ordinarilyOccurs rare)
    (drafting : ∀ c, expresslyCovered c → ordinarilyOccurs c) :
    (foreseen rare ∧ ¬ expresslyCovered rare) ∧ ¬ (∀ c, foreseen c → expresslyCovered c) := by
  have n := fun e => exceptional (drafting rare e)
  exact ⟨⟨insight,n⟩,fun all => n (all rare insight)⟩

/-- I-II.96.6, s. c.. Hilary applies the hermeneutical rule to Moses’ profession of one God. Aquinas transfers it to legislative expression. Where two readings fit the wording but only one preserves its established purpose, the purpose distinguishes them. -/
theorem hilarys_rule_for_reading_words_in_light_of_the_reason_for_speaking_places_a_condition_on_the_choice_between_two_interpretations
    {I : Type}
    (fitted unfitted : I)
    (fitsWords fitsPurpose admissible : I → Prop)
    (wording : fitsWords fitted ∧ fitsWords unfitted)
    (purposes : fitsPurpose fitted ∧ ¬ fitsPurpose unfitted)
    (hermeneutic : ∀ i, admissible i ↔ fitsWords i ∧ fitsPurpose i) :
    (admissible fitted ∧ ¬ admissible unfitted) ∧ ¬ (∀ i, fitsWords i → admissible i) := by
  have yes := (hermeneutic fitted).2 ⟨wording.1,purposes.1⟩
  have no := fun h => purposes.2 ((hermeneutic unfitted).1 h).2
  exact ⟨⟨yes,no⟩,fun all => no (all unfitted wording.2)⟩

end Aquinas.ConscienceJusticeTheRulerAndTheLimitsOfLiteralApplication
