import Aesop

namespace Suarez.Causes

/-- DM XIX.1, §§1–3, 10–12. A nonrational natural power acts necessarily when a suitable
    recipient, divine cooperation, and the other required conditions are present. If the effect
    fails, an impediment or missing condition can explain the failure. A natural power can thus
    be prevented from acting even though it has no choice. -/
theorem dm_19_01_conditional_natural_necessity {α : Type u}
    (nonrationalAgent : α → Prop)
    (allEnablingConditionsPresent produces : α → α → Prop)
    (a e : α)
    (nature : nonrationalAgent a)
    (determination : nonrationalAgent a → allEnablingConditionsPresent a e → produces a e)
    (failure : ¬ produces a e) :
    ¬ allEnablingConditionsPresent a e := by
  aesop

/-- DM XIX.1, §§1–3, 10–12. Suárez’s necessity claim is conditional. A natural power directed to
    one effect produces it when it has a suitable recipient, no impediment, and the required
    cooperation of the first cause. A blocked agent falls outside those conditions. -/
theorem dm_19_01_necessity_with_requisites {α : Type u}
    (allEnablingConditionsPresent suitablePatient noImpediment firstCauseConcurs naturallyDirectedToThisEffect produces : α → α → Prop)
    (agent effect : α)
    (requisites : allEnablingConditionsPresent agent effect ↔ suitablePatient agent effect ∧ noImpediment agent effect ∧ firstCauseConcurs agent effect)
    (power : naturallyDirectedToThisEffect agent effect)
    (exercise : naturallyDirectedToThisEffect agent effect ∧ suitablePatient agent effect ∧ noImpediment agent effect ∧ firstCauseConcurs agent effect → produces agent effect) :
    allEnablingConditionsPresent agent effect → produces agent effect := by
  aesop

/-- DM XIX.2, §§12–16. In deliberation we experience some acts as ones we can initiate or
    withhold. Suárez takes this as evidence that we can sometimes do either with the conditions
    for action in place. A single such case challenges the claim that every human act is
    necessitated. -/
theorem dm_19_02_human_freedom {α : Type u}
    (deliberativeMastery canInitiate canWithhold necessitated freelyChooses : α → α → Prop)
    (person act : α)
    (experience : deliberativeMastery person act)
    (alternatives : deliberativeMastery person act → canInitiate person act ∧ canWithhold person act)
    (necessity : necessitated person act → ¬ canWithhold person act)
    (liberty : canInitiate person act ∧ canWithhold person act → freelyChooses person act) :
    freelyChooses person act ∧ ¬ necessitated person act := by
  aesop

/-- DM XIX.3, §§6–7, 12–16, 21. Suppose God necessarily offers the cooperation needed for either
    alternative. That supposition leaves the agent free to determine which act occurs. A divine
    contribution that necessitated the choice itself would eliminate this freedom. The necessity
    of receiving help and the determination of the choice concern different features of one act. -/
theorem dm_19_03_necessity_of_a_concurring_cause {α : Type u}
    (determinesWhatIsChosen canWithhold offersSufficientCooperation freeExercise canInitiate : α → α → Prop)
    (w a : α)
    (determination : determinesWhatIsChosen w a → ¬ canWithhold w a)
    (permission : offersSufficientCooperation w a → canWithhold w a)
    (exercise : freeExercise w a ↔ canInitiate w a ∧ canWithhold w a)
    (power : canInitiate w a) :
    (determinesWhatIsChosen w a → ¬ freeExercise w a) ∧ (offersSufficientCooperation w a → freeExercise w a) := by
  aesop

/-- DM XIX.4, §§4–7, 13–15. Before the choice, the agent has what it needs to act and can still
    refrain. Once we include God’s actual cooperation in this particular action among the things
    held fixed, the action is already included. An alternative with the same enabling conditions
    can involve a different exercise of will. -/
theorem dm_19_04_concurrence_and_the_alternative {α : Type u}
    (allAntecedentRequisites canOmit actualConcurrenceWith elicits omits : α → α → Prop)
    (w a : α)
    (antecedent : allAntecedentRequisites w a)
    (indifference : allAntecedentRequisites w a → canOmit w a)
    (concurrence : actualConcurrenceWith w a → elicits w a)
    (omission : omits w a → ¬ elicits w a) :
    canOmit w a ∧ ¬ (actualConcurrenceWith w a ∧ omits w a) := by
  aesop

/-- DM XIX.5, §§1–3, 11–13, 18–21. Reason makes alternatives available for consideration. The
    will exercises the power of choice when it selects one. Thus understanding the alternatives
    is necessary for free action, while the will is the faculty directly responsible for
    choosing. -/
theorem dm_19_05_will_and_intellect {α : Type u}
    (presentsAlternatives makesTheChoice rootOfFreedom facultyThatMakesTheChoice : α → α → Prop)
    (reason will a : α)
    (presentation : presentsAlternatives reason a ∧ ¬ makesTheChoice reason a)
    (choice : makesTheChoice will a)
    (root : presentsAlternatives reason a → rootOfFreedom reason a)
    (seat : ∀ p, facultyThatMakesTheChoice p a ↔ makesTheChoice p a) :
    rootOfFreedom reason a ∧ facultyThatMakesTheChoice will a ∧ ¬ facultyThatMakesTheChoice reason a := by
  aesop

/-- DM XIX.5, §§1–3, 13, 21. An intellectual creature can consider the same good under several
    descriptions. Together with a capacity to desire what it understands, this gives it
    alternatives to pursue. Having that faculty is compatible with having to will a particular
    object under some conditions. -/
theorem dm_19_05_intellectual_natures {α : Type u}
    (createdIntellectualNature canCompareGoods canDesireAnUnderstoodGood hasFreeFaculty : α → Prop)
    (x : α)
    (intellect : createdIntellectualNature x)
    (comparison : createdIntellectualNature x → canCompareGoods x ∧ canDesireAnUnderstoodGood x)
    (choice : canCompareGoods x ∧ canDesireAnUnderstoodGood x → hasFreeFaculty x) :
    canCompareGoods x ∧ hasFreeFaculty x := by
  aesop

/-- DM XIX.6, §§7–12. One can judge that an option is worth choosing and still leave it aside.
    When the object does not compel the will, the same judgment can precede acting or refraining.
    Suárez therefore sees no need for a settled judgment that this very act must be done before
    every free choice. -/
theorem dm_19_06_practical_judgment {α : Type u}
    (judgedWorthChoosing determinesWillByJudgment canChoose canWithhold : α → α → Prop)
    (objectThatCompelsChoice : α → Prop)
    (w g : α)
    (judgment : judgedWorthChoosing w g)
    (limited_good : ¬ objectThatCompelsChoice g)
    (object : determinesWillByJudgment w g → objectThatCompelsChoice g)
    (proposal : judgedWorthChoosing w g → canChoose w g)
    (indifference : canChoose w g ∧ ¬ determinesWillByJudgment w g → canWithhold w g) :
    canChoose w g ∧ canWithhold w g ∧ ¬ determinesWillByJudgment w g := by
  aesop

/-- DM XIX.7, §§7–13. The will can choose against sound judgment, so making a bad choice need not
    require first believing something false. A failure to give a reason due attention ordinarily
    precedes the fault. Suárez regards a mistaken practical judgment after consent as a further,
    probable consequence. -/
theorem dm_19_07_defect_of_free_choice {α : Type u}
    (canConsentAgainstSoundJudgment possibleFaultWithoutPriorError needsAntecedentFalseJudgment ordinarilyChoosesWrongly failsToAttendToAReason : α → α → Prop)
    (w act : α)
    (case : canConsentAgainstSoundJudgment w act)
    (possibility : canConsentAgainstSoundJudgment w act → possibleFaultWithoutPriorError w act)
    (necessity : needsAntecedentFalseJudgment w act → ¬ possibleFaultWithoutPriorError w act)
    (moral_order : ordinarilyChoosesWrongly w act → failsToAttendToAReason w act) :
    ¬ needsAntecedentFalseJudgment w act ∧ (ordinarilyChoosesWrongly w act → failsToAttendToAReason w act) := by
  aesop

/-- DM XIX.7, §§10–13. Failing to attend to a reason before choosing differs from subsequently
    judging that the wrong choice should be carried out. Suárez presents the latter consequence
    as probable. It could arise even when the person made no false judgment before consenting. -/
theorem dm_19_07_antecedent_and_subsequent_judgment {α : Type u}
    (ordinarilyConsentsToWrong overlooksAvailableReason settlesWhatToDo judgesWronglyAfterConsent antecedentJudgmentSound : α → α → Prop)
    (w a : α)
    (choice : ordinarilyConsentsToWrong w a)
    (inattention : ordinarilyConsentsToWrong w a → overlooksAvailableReason w a)
    (resolution : ordinarilyConsentsToWrong w a → settlesWhatToDo w a)
    (error : settlesWhatToDo w a → judgesWronglyAfterConsent w a)
    (earlier : antecedentJudgmentSound w a) :
    overlooksAvailableReason w a ∧ judgesWronglyAfterConsent w a ∧ antecedentJudgmentSound w a := by
  aesop

/-- DM XIX.8, §§4–8, 11–15, 19–21. Insofar as the will acts for good in general, it cannot reject
    the good precisely as good. This constrains the object of willing and leaves a separate
    question about whether the will exercises a particular act. We see the alternatives most
    clearly in choices about particular ends and the means of achieving them. -/
theorem dm_19_08_exercise_and_specification {α : Type u}
    (universalGood eligibleMeans : α → Prop)
    (canRejectAsGood canAbstainFrom canChoose : α → α → Prop)
    (w general means : α)
    (universal : universalGood general)
    (specification : universalGood general → ¬ canRejectAsGood w general)
    (finite : eligibleMeans means ∧ canAbstainFrom w means)
    (eligibility : eligibleMeans means → canChoose w means) :
    ¬ canRejectAsGood w general ∧ canChoose w means ∧ canAbstainFrom w means := by
  aesop

/-- DM XIX.9, §§3–7. Suárez locates freedom at the moment of acting. At that very instant the
    agent could have refrained. Holding the actual choice fixed excludes its simultaneous
    omission. The modal claim compares what the agent could do in the same circumstances. -/
theorem dm_19_09_freedom_during_exercise {α : Type u}
    (freelyChoosesAt couldInsteadOmitAt choosesAt omitsAt : α → α → α → Prop)
    (w a t : α)
    (exercise : freelyChoosesAt w a t)
    (alternative : freelyChoosesAt w a t → couldInsteadOmitAt w a t)
    (actual : freelyChoosesAt w a t → choosesAt w a t)
    (incompatibility : omitsAt w a t → ¬ choosesAt w a t) :
    couldInsteadOmitAt w a t ∧ ¬ omitsAt w a t := by
  aesop

/-- DM XIX.9 §§3–7. The proof exhibits two possible cases with all the same conditions required
    before choice. In one the agent chooses the act, and in the other the agent omits it. Neither
    case contains a simultaneous choice and omission of that act. -/
theorem dm_19_09_same_requisites_different_exercise :
    ∃ (sameRequisites : Bool → Bool → Prop) (elicits : Bool → Prop),
      (∀ first second, sameRequisites first second) ∧ elicits true ∧
      (∃ alternative, sameRequisites true alternative ∧ ¬ elicits alternative) ∧
      ¬ (elicits true ∧ ¬ elicits true) := by
  refine ⟨fun _ _ => True, fun h => h = true, fun _ _ => True.intro, rfl, ?_, ?_⟩
  · exact ⟨false, True.intro, by decide⟩
  · exact fun h => h.2 h.1

/-- DM XIX.10, §§3–8, 13. Consider a natural power on its own. It can be blocked, even if the
    whole natural order determines whether it will be blocked. If a free agent can apply or
    withhold a cause indispensable to the effect, the outcome can also vary when all the
    antecedent conditions are held fixed. -/
theorem dm_19_10_relative_and_absolute_contingency {α : Type u}
    (canFreelyWithholdApplication mustApplyCauseForEffect : α → α → Prop)
    (canFailInWholeOrder canOccurInWholeOrder contingentInWholeOrder : α → Prop)
    (e a : α)
    (application : canFreelyWithholdApplication a e)
    (dependence : mustApplyCauseForEffect a e)
    (alternatives : canFreelyWithholdApplication a e ∧ mustApplyCauseForEffect a e → canFailInWholeOrder e)
    (possibility : canOccurInWholeOrder e)
    (contingency : contingentInWholeOrder e ↔ canOccurInWholeOrder e ∧ canFailInWholeOrder e) :
    contingentInWholeOrder e := by
  aesop

/-- DM XIX.10, §§3–5, 13. An impediment outside an agent’s own powers can keep it from acting.
    Once the whole determining order, including that very impediment, is fixed, the result is
    fixed too. This explains a sense of contingency relative to the agent that need not involve
    anyone’s free intervention. -/
theorem dm_19_10_local_contingency {α : Type u}
    (canBeImpeded normallyProduces contingentRelativeTo : α → α → Prop)
    (allCausesTogetherDetermineOutcome contingentInEntireOrder : α → Prop)
    (a e : α)
    (locality : canBeImpeded a e ∧ normallyProduces a e)
    (relative : canBeImpeded a e ∧ normallyProduces a e → contingentRelativeTo e a)
    (totality : allCausesTogetherDetermineOutcome e)
    (global : allCausesTogetherDetermineOutcome e → ¬ contingentInEntireOrder e) :
    contingentRelativeTo e a ∧ ¬ contingentInEntireOrder e := by
  aesop

/-- DM XIX.11, §§4–10. An ordered set of secondary causes can account for the necessity of
    particular natural events. Treating it as a cause that necessitates every event would
    eliminate free choice. Suárez accepts talk of fate insofar as it refers to an order in which
    natural causes and free agents retain their respective ways of acting. -/
theorem dm_19_11_fate_and_providence {α : Type u}
    (freeChoice canOtherwise necessitatedByTheOrderOfCauses providentiallyOrdered : α → Prop)
    (choice : α)
    (liberty : freeChoice choice)
    (alternative : freeChoice choice → canOtherwise choice)
    (fatalism : necessitatedByTheOrderOfCauses choice → ¬ canOtherwise choice)
    (order : providentiallyOrdered choice) :
    providentiallyOrdered choice ∧ ¬ necessitatedByTheOrderOfCauses choice := by
  aesop

/-- DM XIX.11, §§9–12. On the acceptable natural reading, several organized secondary causes
    jointly explain an event even when no one of them suffices. The ordering relation describes
    how the causes cooperate. It supplies no additional agent acting alongside them. -/
theorem dm_19_11_order_of_secondary_causes {α : Type u}
    (orderedCausesCooperateIn memberAloneSuffices jointlyProduce merelyOrders efficientCauseOf : α → α → Prop)
    (series order e : α)
    (situation : orderedCausesCooperateIn series e ∧ ¬ memberAloneSuffices series e)
    (efficacy : orderedCausesCooperateIn series e → jointlyProduce series e)
    (relation : merelyOrders order series ∧ (merelyOrders order series → ¬ efficientCauseOf order e)) :
    jointlyProduce series e ∧ ¬ memberAloneSuffices series e ∧ ¬ efficientCauseOf order e := by
  aesop

/-- DM XIX.12, §§5–6, 9–10. An effect can accompany what an agent set out to do while falling
    outside that agent’s intention. It is then accidental relative to that intention. In
    purposive human action Suárez calls this fortune. God’s foreknowledge of the result leaves
    the human agent’s intention as it was. -/
theorem dm_19_12_chance_and_fortune {α : Type u}
    (accompaniesIntendedOutcome intendedBy chanceFor fortuneFor : α → α → Prop)
    (rationalPurposiveAgent foreseenByGod : α → Prop)
    (a e : α)
    (conjunction : accompaniesIntendedOutcome a e ∧ ¬ intendedBy e a)
    (chance : chanceFor e a ↔ accompaniesIntendedOutcome a e ∧ ¬ intendedBy e a)
    (purpose : rationalPurposiveAgent a)
    (fortune : fortuneFor e a ↔ chanceFor e a ∧ rationalPurposiveAgent a)
    (providence : foreseenByGod e) :
    fortuneFor e a ∧ foreseenByGod e := by
  aesop

end Suarez.Causes
