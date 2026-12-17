import Scholasticism.Aquinas.WitnessingConfidenceAndTheMeasureOfEvidenceDisputed

namespace Aquinas.CompetenceTestimonyAndFactualErrorDisputed

/-- II-II.70.3, arg. 1. The objection starts with exclusions explicitly imposed as penalties and generalizes to every exclusion. The proof shows where that generalization enters. -/
theorem the_objection_from_personal_guilt_treats_every_exclusion_of_evidence_as_a_penalty
    {C : Type}
    (excluded punitive guilt : C → Prop)
    (matter : C)
    (rejection : excluded matter)
    (proposedReading : ∀ c, excluded c → punitive c)
    (penalty : ∀ c, punitive c → guilt c) :
    guilt matter := penalty matter (proposedReading matter rejection)

/-- II-II.70.3, arg. 2. The objection combines a presumption of good character with the virtue of telling the truth. An honest mistake distinguishes sincerity from accuracy. -/
theorem presuming_a_persons_good_intention_does_not_guarantee_the_accuracy_of_every_report
    {P : Type}
    (sincere accurate : P → Prop)
    (mistakenWitness : P)
    (goodFaith : sincere mistakenWitness)
    (memoryError : ¬ accurate mistakenWitness) :
    ¬ (∀ p, sincere p → accurate p) := fun h => memoryError (h mistakenWitness goodFaith)

/-- II-II.70.3, arg. 3. The objector reasons from the spiritual duty to give truthful evidence to the conditions for being a witness, assuming no independent condition of procedural suitability. -/
theorem the_salvation_objection_supposes_that_every_person_has_the_same_duty_to_speak_in_every_case
    {P : Type}
    (owesWitness eligible guilty : P → Prop)
    (person : P)
    (spiritualDuty : owesWitness person)
    (limit : ¬ eligible person)
    (identification : ∀ p, owesWitness p → ¬ eligible p → guilty p) :
    guilty person := identification person spiritualDuty limit

/-- II-II.70.3, s. c.. The contrary cites Gregory’s discussion of enslaved persons accusing a bishop. The theorem attributes the disqualification to the cited historical rule and distinguishes it from a finding of personal guilt. -/
theorem the_citation_attributed_to_gregory_reports_a_medieval_exclusion_based_on_a_household_relation
    {P : Type}
    (excludedByCitedRule personalGuiltEstablished : P → Prop)
    (historicalParty : P)
    (gregory : excludedByCitedRule historicalParty)
    (noFinding : ¬ personalGuiltEstablished historicalParty) :
    ¬ (∀ p, excludedByCitedRule p → personalGuiltEstablished p) := fun h => noFinding (h historicalParty gregory)

/-- II-II.70.3, ad 1. Aquinas explains the logical point by distinguishing precaution from punishment. The earlier witness lemma supplies a case-specific counterexample using an individual reliability condition. -/
theorem a_case_specific_limit_on_reliability_and_a_punitive_finding_of_guilt_are_separate_judgments
    {P : Type}
    (reliableInMatter guilty admittedOnGroundOfReliability : P → Prop)
    (witness : P)
    (limitation : ¬ reliableInMatter witness)
    (faultless : ¬ guilty witness)
    (competence : ∀ p, admittedOnGroundOfReliability p → reliableInMatter p) :
    ¬ admittedOnGroundOfReliability witness ∧ ¬ guilty witness := Aquinas.JusticeAndWitnesses.a_limit_on_testimonial_competence_need_not_allege_personal_guilt reliableInMatter guilty admittedOnGroundOfReliability witness limitation faultless competence

/-- II-II.70.3, ad 2. The reply cites 1 John 4 about testing what one hears, qualifying the presumption of good where reliance could put another at risk. The two judgments can be maintained together. -/
theorem prudential_examination_of_a_report_can_protect_a_third_party_without_attributing_personal_guilt
    {C : Type}
    (riskToOther requiresChecking guiltEstablished : C → Prop)
    (report : C)
    (risk : riskToOther report)
    (caution : ∀ c, riskToOther c → requiresChecking c)
    (presumption : ¬ guiltEstablished report) :
    requiresChecking report ∧ ¬ guiltEstablished report := ⟨caution report risk, presumption⟩

/-- II-II.70.3, ad 3. The reply qualifies its earlier language about salvation by attaching conditions of suitability and due order to giving testimony in a case. -/
theorem the_duty_to_testify_in_a_particular_proceeding_presupposes_suitability_and_proper_order
    {C : Type}
    (suitable properOrder obligedHere : C → Prop)
    (matter : C)
    (requisite : ∀ c, obligedHere c → suitable c ∧ properOrder c)
    (oneMissing : ¬ suitable matter ∨ ¬ properOrder matter) :
    ¬ obligedHere matter := fun h => oneMissing.elim (fun hs => hs (requisite matter h).1) (fun ho => ho (requisite matter h).2)

/-- II-II.70.4, arg. 1. The objection invokes ignorance of fact. A false statement under an excusing mistake refutes the unqualified inference to deliberate falsification. -/
theorem factual_falsehood_and_a_deliberate_decision_to_testify_falsely_can_come_apart
    {A : Type}
    (factuallyFalse intentionalFalsehood : A → Prop)
    (mistakenReport : A)
    (falsity : factuallyFalse mistakenReport)
    (excusingError : ¬ intentionalFalsehood mistakenReport) :
    ¬ (∀ a, factuallyFalse a → intentionalFalsehood a) := fun h => excusingError (h mistakenReport falsity)

/-- II-II.70.4, arg. 2. The objection considers a statement intended to prevent an unjust sentence and argues that a helpful lie which harms no one is not mortal on account of its helpful motive alone. -/
theorem the_officious_lie_objection_depends_on_the_absence_of_injury_and_on_which_ground_of_fault_is_assessed
    {A : Type}
    (helps harmsAnother mortalFromThisGround : A → Prop)
    (statement : A)
    (benefit : helps statement)
    (noInjury : ¬ harmsAnother statement)
    (assumedRule : ∀ a, helps a → ¬ harmsAnother a → ¬ mortalFromThisGround a) :
    ¬ mortalFromThisGround statement := assumedRule statement benefit noInjury

/-- II-II.70.4, arg. 3. The objector argues from requiring an oath to the absence of an independent grave fault. The inference needs an assumption that the oath supplies no further deterrence in that case. -/
theorem the_objection_from_the_oath_supposes_that_deterrence_adds_nothing_if_another_ground_of_fault_already_exists
    {A : Type}
    (independentFault oathUseful : A → Prop)
    (deposition : A)
    (practice : oathUseful deposition)
    (allegedRedundancy : ∀ a, independentFault a → ¬ oathUseful a) :
    ¬ independentFault deposition := fun h => allegedRedundancy deposition h practice

/-- II-II.70.4, s. c.. Proverbs 19 states that a false witness will not go unpunished. The warning concerns accountability and does not by itself distinguish the article’s several grounds of fault. -/
theorem proverbs_nineteen_supplies_a_warning_about_accountability_for_the_false_witness
    {P : Type}
    (falseWitness accountable : P → Prop)
    (witness : P)
    (description : falseWitness witness)
    (proverbs : ∀ p, falseWitness p → accountable p) :
    accountable witness := proverbs witness description

/-- II-II.70.4, ad 1. Aquinas requires doubts to be reported as doubts. He nevertheless allows the witness to have taken due care and been misled by memory, distinguishing material falsity from intentional falsehood. -/
theorem a_witness_who_mistakes_a_carefully_reviewed_memory_for_certainty_can_say_something_false_without_intending_false_testimony
    {A : Type}
    (supposedCertain afterDueCare materiallyFalse knowinglyFalse : A → Prop)
    (report : A)
    (confidence : supposedCertain report)
    (examination : afterDueCare report)
    (errorInMemory : materiallyFalse report)
    (goodFaith : ∀ a, supposedCertain a → afterDueCare a → ¬ knowinglyFalse a) :
    materiallyFalse report ∧ ¬ knowinglyFalse report := ⟨errorInMemory, goodFaith report confidence examination⟩

/-- II-II.70.4, ad 2. In the case directed to preventing an unjust judgment, the reply distinguishes injury under that judgment from perjury under an oath. -/
theorem absence_of_a_judicial_deprivation_does_not_remove_the_distinct_ground_of_a_violated_oath
    {A : Type}
    (deprivesOfDue violatedOath perjury : A → Prop)
    (statement : A)
    (noInjuryByJudgment : ¬ deprivesOfDue statement)
    (oath : violatedOath statement)
    (oathGround : ∀ a, violatedOath a → perjury a) :
    perjury statement ∧ ¬ deprivesOfDue statement := ⟨oathGround statement oath, noInjuryByJudgment⟩

/-- II-II.70.4, ad 3. Aquinas interprets the oath as a further deterrent because sins directly against God are often feared more than an injury to a neighbor. The psychological premise is attributed to his reply. -/
theorem fear_of_perjury_can_add_a_motive_to_truthfulness_where_the_duty_to_a_neighbor_already_applies
    {P : Type}
    (motiveToRespectNeighbor fearsPerjury hasAdditionalMotive : P → Prop)
    (witness : P)
    (priorGround : motiveToRespectNeighbor witness)
    (fear : fearsPerjury witness)
    (deterrence : ∀ p, fearsPerjury p → hasAdditionalMotive p) :
    motiveToRespectNeighbor witness ∧ hasAdditionalMotive witness := ⟨priorGround, deterrence witness fear⟩

end Aquinas.CompetenceTestimonyAndFactualErrorDisputed
