theory CausesXIX
  imports Main
begin

text \<open>DM XIX.1, paragraphs 1–3, 10–12. A nonrational natural power acts necessarily when a suitable
    recipient, divine cooperation, and the other required conditions are present. If the effect
    fails, an impediment or missing condition can explain the failure. A natural power can thus
    be prevented from acting even though it has no choice.\<close>
lemma dm_19_01_conditional_natural_necessity:
    fixes nonrationalAgent :: "'a \<Rightarrow> bool"
      and allEnablingConditionsPresent produces :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and a e :: "'a"
    assumes premise_nature: "nonrationalAgent a"
      and premise_determination: "nonrationalAgent a \<longrightarrow> allEnablingConditionsPresent a e \<longrightarrow> produces a e"
      and premise_failure: "\<not> produces a e"
    shows "\<not> allEnablingConditionsPresent a e"
  using assms by blast

text \<open>DM XIX.1, paragraphs 1–3, 10–12. Suárez’s necessity claim is conditional. A natural power
    directed to one effect produces it when it has a suitable recipient, no impediment, and the
    required cooperation of the first cause. A blocked agent falls outside those conditions.\<close>
lemma dm_19_01_necessity_with_requisites:
    fixes allEnablingConditionsPresent suitablePatient noImpediment firstCauseConcurs naturallyDirectedToThisEffect produces :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and agent effect :: "'a"
    assumes premise_requisites: "allEnablingConditionsPresent agent effect \<longleftrightarrow> suitablePatient agent effect \<and> noImpediment agent effect \<and> firstCauseConcurs agent effect"
      and premise_power: "naturallyDirectedToThisEffect agent effect"
      and premise_exercise: "naturallyDirectedToThisEffect agent effect \<and> suitablePatient agent effect \<and> noImpediment agent effect \<and> firstCauseConcurs agent effect \<longrightarrow> produces agent effect"
    shows "allEnablingConditionsPresent agent effect \<longrightarrow> produces agent effect"
  using assms by blast

text \<open>DM XIX.2, paragraphs 12–16. In deliberation we experience some acts as ones we can initiate
    or withhold. Suárez takes this as evidence that we can sometimes do either with the
    conditions for action in place. A single such case challenges the claim that every human act
    is necessitated.\<close>
lemma dm_19_02_human_freedom:
    fixes deliberativeMastery canInitiate canWithhold necessitated freelyChooses :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and person act :: "'a"
    assumes premise_experience: "deliberativeMastery person act"
      and premise_alternatives: "deliberativeMastery person act \<longrightarrow> canInitiate person act \<and> canWithhold person act"
      and premise_necessity: "necessitated person act \<longrightarrow> \<not> canWithhold person act"
      and premise_liberty: "canInitiate person act \<and> canWithhold person act \<longrightarrow> freelyChooses person act"
    shows "freelyChooses person act \<and> \<not> necessitated person act"
  using assms by blast

text \<open>DM XIX.3, paragraphs 6–7, 12–16, 21. Suppose God necessarily offers the cooperation needed
    for either alternative. That supposition leaves the agent free to determine which act occurs.
    A divine contribution that necessitated the choice itself would eliminate this freedom. The
    necessity of receiving help and the determination of the choice concern different features of
    one act.\<close>
lemma dm_19_03_necessity_of_a_concurring_cause:
    fixes determinesWhatIsChosen canWithhold offersSufficientCooperation freeExercise canInitiate :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and w a :: "'a"
    assumes premise_determination: "determinesWhatIsChosen w a \<longrightarrow> \<not> canWithhold w a"
      and premise_permission: "offersSufficientCooperation w a \<longrightarrow> canWithhold w a"
      and premise_exercise: "freeExercise w a \<longleftrightarrow> canInitiate w a \<and> canWithhold w a"
      and premise_power: "canInitiate w a"
    shows "(determinesWhatIsChosen w a \<longrightarrow> \<not> freeExercise w a) \<and> (offersSufficientCooperation w a \<longrightarrow> freeExercise w a)"
  using assms by blast

text \<open>DM XIX.4, paragraphs 4–7, 13–15. Before the choice, the agent has what it needs to act and
    can still refrain. Once we include God’s actual cooperation in this particular action among
    the things held fixed, the action is already included. An alternative with the same enabling
    conditions can involve a different exercise of will.\<close>
lemma dm_19_04_concurrence_and_the_alternative:
    fixes allAntecedentRequisites canOmit actualConcurrenceWith elicits omits :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and w a :: "'a"
    assumes premise_antecedent: "allAntecedentRequisites w a"
      and premise_indifference: "allAntecedentRequisites w a \<longrightarrow> canOmit w a"
      and premise_concurrence: "actualConcurrenceWith w a \<longrightarrow> elicits w a"
      and premise_omission: "omits w a \<longrightarrow> \<not> elicits w a"
    shows "canOmit w a \<and> \<not> (actualConcurrenceWith w a \<and> omits w a)"
  using assms by blast

text \<open>DM XIX.5, paragraphs 1–3, 11–13, 18–21. Reason makes alternatives available for
    consideration. The will exercises the power of choice when it selects one. Thus understanding
    the alternatives is necessary for free action, while the will is the faculty directly
    responsible for choosing.\<close>
lemma dm_19_05_will_and_intellect:
    fixes presentsAlternatives makesTheChoice rootOfFreedom facultyThatMakesTheChoice :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and reason will a :: "'a"
    assumes premise_presentation: "presentsAlternatives reason a \<and> \<not> makesTheChoice reason a"
      and premise_choice: "makesTheChoice will a"
      and premise_root: "presentsAlternatives reason a \<longrightarrow> rootOfFreedom reason a"
      and premise_seat: "\<forall> p. facultyThatMakesTheChoice p a \<longleftrightarrow> makesTheChoice p a"
    shows "rootOfFreedom reason a \<and> facultyThatMakesTheChoice will a \<and> \<not> facultyThatMakesTheChoice reason a"
  using assms by blast

text \<open>DM XIX.5, paragraphs 1–3, 13, 21. An intellectual creature can consider the same good under
    several descriptions. Together with a capacity to desire what it understands, this gives it
    alternatives to pursue. Having that faculty is compatible with having to will a particular
    object under some conditions.\<close>
lemma dm_19_05_intellectual_natures:
    fixes createdIntellectualNature canCompareGoods canDesireAnUnderstoodGood hasFreeFaculty :: "'a \<Rightarrow> bool"
      and x :: "'a"
    assumes premise_intellect: "createdIntellectualNature x"
      and premise_comparison: "createdIntellectualNature x \<longrightarrow> canCompareGoods x \<and> canDesireAnUnderstoodGood x"
      and premise_choice: "canCompareGoods x \<and> canDesireAnUnderstoodGood x \<longrightarrow> hasFreeFaculty x"
    shows "canCompareGoods x \<and> hasFreeFaculty x"
  using assms by blast

text \<open>DM XIX.6, paragraphs 7–12. One can judge that an option is worth choosing and still leave it
    aside. When the object does not compel the will, the same judgment can precede acting or
    refraining. Suárez therefore sees no need for a settled judgment that this very act must be
    done before every free choice.\<close>
lemma dm_19_06_practical_judgment:
    fixes judgedWorthChoosing determinesWillByJudgment canChoose canWithhold :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and objectThatCompelsChoice :: "'a \<Rightarrow> bool"
      and w g :: "'a"
    assumes premise_judgment: "judgedWorthChoosing w g"
      and premise_limited_good: "\<not> objectThatCompelsChoice g"
      and premise_object: "determinesWillByJudgment w g \<longrightarrow> objectThatCompelsChoice g"
      and premise_proposal: "judgedWorthChoosing w g \<longrightarrow> canChoose w g"
      and premise_indifference: "canChoose w g \<and> \<not> determinesWillByJudgment w g \<longrightarrow> canWithhold w g"
    shows "canChoose w g \<and> canWithhold w g \<and> \<not> determinesWillByJudgment w g"
  using assms by blast

text \<open>DM XIX.7, paragraphs 7–13. The will can choose against sound judgment, so making a bad choice
    need not require first believing something false. A failure to give a reason due attention
    ordinarily precedes the fault. Suárez regards a mistaken practical judgment after consent as
    a further, probable consequence.\<close>
lemma dm_19_07_defect_of_free_choice:
    fixes canConsentAgainstSoundJudgment possibleFaultWithoutPriorError needsAntecedentFalseJudgment ordinarilyChoosesWrongly failsToAttendToAReason :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and w act :: "'a"
    assumes premise_case: "canConsentAgainstSoundJudgment w act"
      and premise_possibility: "canConsentAgainstSoundJudgment w act \<longrightarrow> possibleFaultWithoutPriorError w act"
      and premise_necessity: "needsAntecedentFalseJudgment w act \<longrightarrow> \<not> possibleFaultWithoutPriorError w act"
      and premise_moral_order: "ordinarilyChoosesWrongly w act \<longrightarrow> failsToAttendToAReason w act"
    shows "\<not> needsAntecedentFalseJudgment w act \<and> (ordinarilyChoosesWrongly w act \<longrightarrow> failsToAttendToAReason w act)"
  using assms by blast

text \<open>DM XIX.7, paragraphs 10–13. Failing to attend to a reason before choosing differs from
    subsequently judging that the wrong choice should be carried out. Suárez presents the latter
    consequence as probable. It could arise even when the person made no false judgment before
    consenting.\<close>
lemma dm_19_07_antecedent_and_subsequent_judgment:
    fixes ordinarilyConsentsToWrong overlooksAvailableReason settlesWhatToDo judgesWronglyAfterConsent antecedentJudgmentSound :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and w a :: "'a"
    assumes premise_choice: "ordinarilyConsentsToWrong w a"
      and premise_inattention: "ordinarilyConsentsToWrong w a \<longrightarrow> overlooksAvailableReason w a"
      and premise_resolution: "ordinarilyConsentsToWrong w a \<longrightarrow> settlesWhatToDo w a"
      and premise_error: "settlesWhatToDo w a \<longrightarrow> judgesWronglyAfterConsent w a"
      and premise_earlier: "antecedentJudgmentSound w a"
    shows "overlooksAvailableReason w a \<and> judgesWronglyAfterConsent w a \<and> antecedentJudgmentSound w a"
  using assms by blast

text \<open>DM XIX.8, paragraphs 4–8, 11–15, 19–21. Insofar as the will acts for good in general, it
    cannot reject the good precisely as good. This constrains the object of willing and leaves a
    separate question about whether the will exercises a particular act. We see the alternatives
    most clearly in choices about particular ends and the means of achieving them.\<close>
lemma dm_19_08_exercise_and_specification:
    fixes universalGood eligibleMeans :: "'a \<Rightarrow> bool"
      and canRejectAsGood canAbstainFrom canChoose :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and w general means :: "'a"
    assumes premise_universal: "universalGood general"
      and premise_specification: "universalGood general \<longrightarrow> \<not> canRejectAsGood w general"
      and premise_finite: "eligibleMeans means \<and> canAbstainFrom w means"
      and premise_eligibility: "eligibleMeans means \<longrightarrow> canChoose w means"
    shows "\<not> canRejectAsGood w general \<and> canChoose w means \<and> canAbstainFrom w means"
  using assms by blast

text \<open>DM XIX.9, paragraphs 3–7. Suárez locates freedom at the moment of acting. At that very
    instant the agent could have refrained. Holding the actual choice fixed excludes its
    simultaneous omission. The modal claim compares what the agent could do in the same
    circumstances.\<close>
lemma dm_19_09_freedom_during_exercise:
    fixes freelyChoosesAt couldInsteadOmitAt choosesAt omitsAt :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
      and w a t :: "'a"
    assumes premise_exercise: "freelyChoosesAt w a t"
      and premise_alternative: "freelyChoosesAt w a t \<longrightarrow> couldInsteadOmitAt w a t"
      and premise_actual: "freelyChoosesAt w a t \<longrightarrow> choosesAt w a t"
      and premise_incompatibility: "omitsAt w a t \<longrightarrow> \<not> choosesAt w a t"
    shows "couldInsteadOmitAt w a t \<and> \<not> omitsAt w a t"
  using assms by blast

text \<open>DM XIX.9, paragraphs 3–7. The proof exhibits two possible cases with all the same conditions
    required before choice. In one the agent chooses the act, and in the other the agent omits
    it. Neither case contains a simultaneous choice and omission of that act.\<close>
lemma dm_19_09_same_requisites_different_exercise:
  "\<exists>(same_requisites :: bool \<Rightarrow> bool \<Rightarrow> bool) (elicits :: bool \<Rightarrow> bool).
      (\<forall>first second. same_requisites first second) \<and> elicits True \<and>
      (\<exists>alternative. same_requisites True alternative \<and> \<not> elicits alternative) \<and>
      \<not> (elicits True \<and> \<not> elicits True)"
  by (rule exI[of _ "\<lambda>_ _. True"], rule exI[of _ "\<lambda>h. h = True"]) auto

text \<open>DM XIX.10, paragraphs 3–8, 13. Consider a natural power on its own. It can be blocked, even
    if the whole natural order determines whether it will be blocked. If a free agent can apply
    or withhold a cause indispensable to the effect, the outcome can also vary when all the
    antecedent conditions are held fixed.\<close>
lemma dm_19_10_relative_and_absolute_contingency:
    fixes canFreelyWithholdApplication mustApplyCauseForEffect :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and canFailInWholeOrder canOccurInWholeOrder contingentInWholeOrder :: "'a \<Rightarrow> bool"
      and e a :: "'a"
    assumes premise_application: "canFreelyWithholdApplication a e"
      and premise_dependence: "mustApplyCauseForEffect a e"
      and premise_alternatives: "canFreelyWithholdApplication a e \<and> mustApplyCauseForEffect a e \<longrightarrow> canFailInWholeOrder e"
      and premise_possibility: "canOccurInWholeOrder e"
      and premise_contingency: "contingentInWholeOrder e \<longleftrightarrow> canOccurInWholeOrder e \<and> canFailInWholeOrder e"
    shows "contingentInWholeOrder e"
  using assms by blast

text \<open>DM XIX.10, paragraphs 3–5, 13. An impediment outside an agent’s own powers can keep it from
    acting. Once the whole determining order, including that very impediment, is fixed, the
    result is fixed too. This explains a sense of contingency relative to the agent that need not
    involve anyone’s free intervention.\<close>
lemma dm_19_10_local_contingency:
    fixes canBeImpeded normallyProduces contingentRelativeTo :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and allCausesTogetherDetermineOutcome contingentInEntireOrder :: "'a \<Rightarrow> bool"
      and a e :: "'a"
    assumes premise_locality: "canBeImpeded a e \<and> normallyProduces a e"
      and premise_relative: "canBeImpeded a e \<and> normallyProduces a e \<longrightarrow> contingentRelativeTo e a"
      and premise_totality: "allCausesTogetherDetermineOutcome e"
      and premise_global: "allCausesTogetherDetermineOutcome e \<longrightarrow> \<not> contingentInEntireOrder e"
    shows "contingentRelativeTo e a \<and> \<not> contingentInEntireOrder e"
  using assms by blast

text \<open>DM XIX.11, paragraphs 4–10. An ordered set of secondary causes can account for the necessity
    of particular natural events. Treating it as a cause that necessitates every event would
    eliminate free choice. Suárez accepts talk of fate insofar as it refers to an order in which
    natural causes and free agents retain their respective ways of acting.\<close>
lemma dm_19_11_fate_and_providence:
    fixes freeChoice canOtherwise necessitatedByTheOrderOfCauses providentiallyOrdered :: "'a \<Rightarrow> bool"
      and choice :: "'a"
    assumes premise_liberty: "freeChoice choice"
      and premise_alternative: "freeChoice choice \<longrightarrow> canOtherwise choice"
      and premise_fatalism: "necessitatedByTheOrderOfCauses choice \<longrightarrow> \<not> canOtherwise choice"
      and premise_order: "providentiallyOrdered choice"
    shows "providentiallyOrdered choice \<and> \<not> necessitatedByTheOrderOfCauses choice"
  using assms by blast

text \<open>DM XIX.11, paragraphs 9–12. On the acceptable natural reading, several organized secondary
    causes jointly explain an event even when no one of them suffices. The ordering relation
    describes how the causes cooperate. It supplies no additional agent acting alongside them.\<close>
lemma dm_19_11_order_of_secondary_causes:
    fixes orderedCausesCooperateIn memberAloneSuffices jointlyProduce merelyOrders efficientCauseOf :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and series order e :: "'a"
    assumes premise_situation: "orderedCausesCooperateIn series e \<and> \<not> memberAloneSuffices series e"
      and premise_efficacy: "orderedCausesCooperateIn series e \<longrightarrow> jointlyProduce series e"
      and premise_relation: "merelyOrders order series \<and> (merelyOrders order series \<longrightarrow> \<not> efficientCauseOf order e)"
    shows "jointlyProduce series e \<and> \<not> memberAloneSuffices series e \<and> \<not> efficientCauseOf order e"
  using assms by blast

text \<open>DM XIX.12, paragraphs 5–6, 9–10. An effect can accompany what an agent set out to do while
    falling outside that agent’s intention. It is then accidental relative to that intention. In
    purposive human action Suárez calls this fortune. God’s foreknowledge of the result leaves
    the human agent’s intention as it was.\<close>
lemma dm_19_12_chance_and_fortune:
    fixes accompaniesIntendedOutcome intendedBy chanceFor fortuneFor :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and rationalPurposiveAgent foreseenByGod :: "'a \<Rightarrow> bool"
      and a e :: "'a"
    assumes premise_conjunction: "accompaniesIntendedOutcome a e \<and> \<not> intendedBy e a"
      and premise_chance: "chanceFor e a \<longleftrightarrow> accompaniesIntendedOutcome a e \<and> \<not> intendedBy e a"
      and premise_purpose: "rationalPurposiveAgent a"
      and premise_fortune: "fortuneFor e a \<longleftrightarrow> chanceFor e a \<and> rationalPurposiveAgent a"
      and premise_providence: "foreseenByGod e"
    shows "fortuneFor e a \<and> foreseenByGod e"
  using assms by blast

end
