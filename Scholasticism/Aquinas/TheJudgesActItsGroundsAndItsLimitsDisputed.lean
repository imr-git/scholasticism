import Scholasticism.Aquinas.ConsentMaterialInequalityAndCulpabilityDisputed
import Scholasticism.Aquinas.JusticeAndJudgment

namespace Aquinas.TheJudgesActItsGroundsAndItsLimitsDisputed

/-- II-II.60.1, arg. 1. The objection appeals to Aristotle on judging things one knows. It treats the eliciting cognitive act as the sole respect in which a judgment can belong to a virtue. -/
theorem assigning_a_judgment_only_to_its_cognitive_power_would_exclude_attribution_to_the_virtue_of_the_will
    {A : Type}
    (cognitive fromPrudence fromJustice : A → Prop)
    (verdict : A)
    (knowledge : cognitive verdict)
    (office : ∀ a, cognitive a → fromPrudence a)
    (exclusion : ∀ a, fromPrudence a → ¬ fromJustice a) :
    ¬ fromJustice verdict := exclusion verdict (office verdict knowledge)

/-- II-II.60.1, arg. 2. The objection links First Corinthians 2 and Romans 5 through the Holy Spirit and the spiritual person’s ability to judge. -/
theorem pauls_account_of_the_spiritual_person_and_charity_yields_a_spiritual_judgment_but_needs_a_further_premise_to_exclude_justice
    {P : Type}
    (hasCharity spiritual judgesSpiritually : P → Prop)
    (person : P)
    (gift : hasCharity person)
    (romans : ∀ p, hasCharity p → spiritual p)
    (corinthians : ∀ p, spiritual p → judgesSpiritually p) :
    judgesSpiritually person := corinthians person (romans person gift)

/-- II-II.60.1, arg. 3. The objector cites the virtuous person as measure in each domain. Judgment in another virtue’s matter challenges a claim to universal exclusivity. -/
theorem each_virtues_capacity_for_right_judgment_in_its_own_matter_excludes_an_unrestricted_monopoly_of_judgment_by_justice
    {V : Type}
    (judgesOwnMatter : V → Prop)
    (temperance justice : V)
    (ethics : judgesOwnMatter temperance)
    (different : temperance ≠ justice) :
    ¬ (∀ v, judgesOwnMatter v → v = justice) := fun h => different (h temperance ethics)

/-- II-II.60.1, arg. 4. The objection contrasts the restriction of verdicts to judges with the wide distribution of the virtue of justice. -/
theorem the_existence_of_just_people_without_judicial_office_challenges_the_claim_that_every_just_person_rules_publicly
    {P : Type}
    (just personInOffice givesVerdict : P → Prop)
    (subjectPerson : P)
    (standing : just subjectPerson ∧ ¬ personInOffice subjectPerson)
    (restriction : ∀ p, givesVerdict p → personInOffice p) :
    ¬ (∀ p, just p → givesVerdict p) := fun h => standing.2 (restriction subjectPerson (h subjectPerson standing.1))

/-- II-II.60.1, s. c.. The contrary cites the Psalm. The model states its reading as a relation between justice in the person and the particular determination to which it tends. -/
theorem the_psalmists_movement_from_justice_to_judgment_admits_the_reading_of_a_disposition_coming_to_expression_in_a_verdict
    {P A : Type}
    (just : P → Prop)
    (determinesDue : P → A → Prop)
    (caseInPoint : A)
    (person : P)
    (disposition : just person)
    (reading : ∀ p, just p → determinesDue p caseInPoint) :
    ∃ p, just p ∧ determinesDue p caseInPoint := ⟨person, disposition, reading person disposition⟩

/-- II-II.60.1, ad 1. Aquinas distinguishes the act of reason from the judge’s inclination and invokes synesis for sound practical judgment. -/
theorem a_judgment_can_come_from_justice_as_disposition_and_from_prudence_as_the_power_that_pronounces_it
    {A H : Type}
    (inclines pronounces : H → A → Prop)
    (justice prudence : H)
    (verdict : A)
    (disposition : inclines justice verdict)
    (rationalAct : pronounces prudence verdict)
    (offices : justice ≠ prudence) :
    ∃ v w, v ≠ w ∧ inclines v verdict ∧ pronounces w verdict := ⟨justice, prudence, offices, disposition, rationalAct⟩

/-- II-II.60.1, ad 2. Aquinas compares judgment through wisdom under divine rules with judgment through prudence under legal rules. The earlier exposition of charity as a cause of connatural judgment supplies the spiritual side. -/
theorem charity_can_ground_the_affinity_through_which_wisdom_judges_by_divine_rules
    {P : Type}
    (lovesGod hasAffinity judgesThroughAffinity : P → Prop)
    (person : P)
    (charity : lovesGod person)
    (union : ∀ p, lovesGod p → hasAffinity p)
    (assessment : ∀ p, hasAffinity p → judgesThroughAffinity p) :
    hasAffinity person ∧ judgesThroughAffinity person := Aquinas.SourcesObjectsAndActsOfWisdomDisputed.the_role_of_charity_as_cause_of_connatural_judgment_explains_the_affective_language_ascribed_to_augustine lovesGod hasAffinity judgesThroughAffinity person charity union assessment

/-- II-II.60.1, ad 3. Aquinas distinguishes a person judging what concerns that person from a judgment binding two parties. The earlier treatment of private responsibility and office supplies the first distinction. -/
theorem being_responsible_for_ones_own_conduct_does_not_give_public_jurisdiction_over_a_second_person
    {P : Type}
    (directsOwn mayJudgeOthers holdsOffice : P → Prop)
    (person : P)
    (selfDirection : directsOwn person)
    (noOffice : ¬ holdsOffice person)
    (jurisdiction : ∀ p, mayJudgeOthers p → holdsOffice p) :
    directsOwn person ∧ ¬ mayJudgeOthers person := Aquinas.DegreesOfWisdomAndTheWorkOfPeaceDisputed.a_person_can_be_responsible_for_their_own_conduct_without_holding_office_over_others directsOwn mayJudgeOthers holdsOffice person selfDirection noOffice jurisdiction

/-- II-II.60.1, ad 4. The reply returns to the directing work of the ruler and the executive work of the subject in the earlier definition of justice. -/
theorem execution_of_a_just_obligation_by_a_subject_and_public_declaration_of_it_are_distinct_offices
    {P : Type}
    (directs executes rendersDue : P → Prop)
    (subjectPerson : P)
    (office : executes subjectPerson ∧ ¬ directs subjectPerson)
    (execution : ∀ p, executes p → rendersDue p) :
    rendersDue subjectPerson ∧ ¬ directs subjectPerson := Aquinas.TheHabitOfJusticeAndItsRelationToAnotherDisputed.the_person_who_executes_a_just_order_can_render_the_due_without_issuing_the_order directs executes rendersDue subjectPerson office execution

/-- II-II.60.2, arg. 1. The objection assumes that the warning of judgment in Matthew 7 marks the illegality of every act to which it applies. -/
theorem taking_matthews_warning_to_cover_every_act_of_judgment_would_imply_an_unrestricted_prohibition
    {A : Type}
    (rendersVerdict underWarning licit : A → Prop)
    (broadReading : ∀ a, rendersVerdict a → underWarning a)
    (penalCondition : ∀ a, underWarning a → ¬ licit a) :
    ∀ a, rendersVerdict a → ¬ licit a := fun a h => penalCondition a (broadReading a h)

/-- II-II.60.2, arg. 2. The objection reads Romans 14 as reserving all judgment exclusively to the servant’s lord and invokes divine lordship over every person. -/
theorem pauls_reference_to_anothers_servant_would_exclude_human_judgment_if_the_divine_lordship_ruled_out_delegation
    {P : Type}
    (divineServant : P → Prop)
    (mayJudge : P → P → Prop)
    (humanJudge : P)
    (universalLordship : ∀ p, divineServant p)
    (exclusion : ∀ p, divineServant p → ¬ mayJudge humanJudge p) :
    ∀ p, ¬ mayJudge humanJudge p := fun p => exclusion p (universalLordship p)

/-- II-II.60.2, arg. 3. The objection combines the universality of sin in First John 1 with an expansive reading of the condemnation in Romans 2. -/
theorem reading_romans_on_the_sinner_who_judges_as_disqualifying_every_sinner_yields_a_universal_exclusion_with_first_john
    {P : Type}
    (sinner mayJudge : P → Prop)
    (john : ∀ p, sinner p)
    (broadReading : ∀ p, sinner p → ¬ mayJudge p) :
    ∀ p, ¬ mayJudge p := fun p => broadReading p (john p)

/-- II-II.60.2, s. c.. The contrary invokes the institution of judges in Deuteronomy 16. A commissioned judgment performed according to the prescribed standard gives an instance under that command. -/
theorem deuteronomys_command_to_appoint_judges_and_judge_justly_supports_the_possibility_of_a_right_judgment
    {P A : Type}
    (appointed : P → Prop)
    (judgesJustly : P → A → Prop)
    (judgesUnderCommission : P → A → Prop)
    (official : P)
    (ruling : A)
    (commission : appointed official)
    (conformity : judgesJustly official ruling)
    (institution : ∀ p a, appointed p → judgesJustly p a → judgesUnderCommission p a) :
    ∃ p a, judgesUnderCommission p a := ⟨official, ruling, institution official ruling commission conformity⟩

/-- II-II.60.2, ad 1. The reply gives Augustine on rash judgments, Hilary on divine things and Chrysostom on bitterness. The selected proof develops Augustine’s first reading using the article’s evidentiary condition. -/
theorem matthews_warning_against_rash_judgment_can_prohibit_a_verdict_about_a_hidden_intention_on_slender_evidence
    {C : Type}
    (slightOnly sufficientEvidence warrantedCondemnation : C → Prop)
    (doubtful : C)
    (appearance : slightOnly doubtful)
    (insufficiency : ∀ c, slightOnly c → ¬ sufficientEvidence c)
    (evidentiaryRule : ∀ c, warrantedCondemnation c → sufficientEvidence c) :
    ¬ warrantedCondemnation doubtful := Aquinas.JusticeAndJudgment.slight_indications_do_not_warrant_a_definitive_condemnation slightOnly sufficientEvidence warrantedCondemnation doubtful appearance insufficiency evidentiaryRule

/-- II-II.60.2, ad 2. The reply distinguishes exercising a delegated commission from possessing original authority, joining two statements from Deuteronomy 1. -/
theorem a_judge_can_exercise_ministerial_authority_under_the_divine_judgment_named_in_deuteronomy
    {P : Type}
    (commissioned exercisesOfficiaryAuthority originalSource : P → Prop)
    (official : P)
    (appointment : commissioned official)
    (minister : ∀ p, commissioned p → exercisesOfficiaryAuthority p)
    (derivation : ¬ originalSource official) :
    exercisesOfficiaryAuthority official ∧ ¬ originalSource official := ⟨minister official appointment, derivation⟩

/-- II-II.60.2, ad 3. Aquinas differentiates public serious fault from a hidden fault in a case of necessary judgment, and invokes humility and fear for the latter case. The conclusion expresses only the qualified permission described. -/
theorem the_public_scandal_of_a_fault_and_the_private_obligation_of_office_are_distinct_conditions_in_the_reply
    {P : Type}
    (hiddenFault dutyToJudge actsHumbly qualifiedPermission : P → Prop)
    (official : P)
    (occasion : hiddenFault official ∧ dutyToJudge official)
    (manner : actsHumbly official)
    (qualification : ∀ p, hiddenFault p → dutyToJudge p → actsHumbly p → qualifiedPermission p) :
    dutyToJudge official ∧ qualifiedPermission official := ⟨occasion.2, qualification official occasion.1 occasion.2 manner⟩

end Aquinas.TheJudgesActItsGroundsAndItsLimitsDisputed
