theory AccidentsXLIV
  imports Main
begin

text \<open>DM XLIV.1, paragraphs 2–11, 13–15. Practice can make a later performance easier even though
    the agent already had the basic ability. Suárez takes this improvement as evidence of a persisting
    disposition in the capacity that produced the acts. The capacity must also be able to receive the
    acquired disposition.\<close>
lemma dm_44_1_stable_facilitation:
  fixes receptive bearsAcquiredOperativeDisposition producesInternalActs participatesInRationalActivity
        belongsToRationalAgent :: "'faculty \<Rightarrow> bool"
    and practiceLeaves facilitates stableDispositionForAction presupposesCapacity :: "'disposition \<Rightarrow> 'faculty
        \<Rightarrow> bool"
    and h :: "'disposition"
    and f :: "'faculty"
  assumes practice_and_facility: "practiceLeaves h f \<and> facilitates h f \<longrightarrow> stableDispositionForAction h f"
    and underlying_capacity: "stableDispositionForAction h f \<longrightarrow> presupposesCapacity h f \<and> receptive f"
    and acquired_ease: "practiceLeaves h f \<and> facilitates h f"
    and rational_exercise: "bearsAcquiredOperativeDisposition f \<longrightarrow> producesInternalActs f \<and>
        participatesInRationalActivity f"
    and rational_subject: "producesInternalActs f \<and> participatesInRationalActivity f \<longrightarrow> belongsToRationalAgent
        f"
  shows "(stableDispositionForAction h f \<and> presupposesCapacity h f \<and> receptive f) \<and>
        (bearsAcquiredOperativeDisposition f \<longrightarrow> belongsToRationalAgent f)"
  using assms by blast

text \<open>DM XLIV.2, paragraphs 3–5. Practice can improve the way a limb executes a movement. On
    Suárez’s account the acquired disposition in the strict sense belongs to the capacity that directs
    performance. The bodily capacity that executes an already determinate command plays a different
    role.\<close>
lemma dm_44_2_motor_instrument:
  fixes solelyExecutesCommands determinedByCommand selectsMannerOfPerformance bearsAcquiredMotorDisposition
        :: "'capacity \<Rightarrow> bool"
    and f :: "'capacity"
  assumes execution_by_command: "solelyExecutesCommands f \<longrightarrow> determinedByCommand f"
    and fixed_execution: "determinedByCommand f \<longrightarrow> \<not> selectsMannerOfPerformance f"
    and disposition_allows_choice: "bearsAcquiredMotorDisposition f \<longrightarrow> selectsMannerOfPerformance f"
  shows "solelyExecutesCommands f \<longrightarrow> \<not> bearsAcquiredMotorDisposition f"
  using assms by blast

text \<open>DM XLIV.3, paragraphs 3–7. Suárez explains a trained animal’s response through changes in
    what it imagines or expects. He reserves an acquired habit in the strict sense for a capacity whose
    exercise admits a relevant choice. The behavioral improvement by itself does not decide between
    those explanations.\<close>
lemma dm_44_3_animal_training:
  fixes nonrationalAnimalAppetite determinedByPresentation exerciseIsOpen bearsAcquiredOperativeDisposition
        :: "'capacity \<Rightarrow> bool"
    and f :: "'capacity"
  assumes animal_response: "nonrationalAnimalAppetite f \<longrightarrow> determinedByPresentation f"
    and determinate_response: "determinedByPresentation f \<longrightarrow> \<not> exerciseIsOpen f"
    and habit_requires_openness: "bearsAcquiredOperativeDisposition f \<longrightarrow> exerciseIsOpen f"
  shows "nonrationalAnimalAppetite f \<longrightarrow> \<not> bearsAcquiredOperativeDisposition f"
  using assms by blast

text \<open>DM XLIV.4, paragraphs 3–8. A person can retain the same representation of a proposition and
    yet become differently disposed to assent to it. Suárez concludes that an intellectual habit
    contributes something beyond retaining the representation. It changes readiness to judge on
    particular grounds.\<close>
lemma dm_44_4_intellectual_habit:
  fixes readyForDistinctAssents needsFurtherBasisForAssent hasAcquiredDispositionToJudge :: "'state \<Rightarrow> bool"
    and sameRepresentations differentReadiness representationsSuffice :: "'state \<Rightarrow> 'state \<Rightarrow> bool"
    and before after :: "'state"
  assumes representation_unchanged: "sameRepresentations before after"
    and readiness_changes: "differentReadiness before after"
    and sufficiency_test: "representationsSuffice before after \<longrightarrow> (sameRepresentations before after \<longrightarrow> \<not>
        differentReadiness before after)"
    and variation_in_assent: "readyForDistinctAssents after \<longrightarrow> needsFurtherBasisForAssent after"
    and acquired_readiness: "\<not> representationsSuffice before after \<and> needsFurtherBasisForAssent after \<longrightarrow>
        hasAcquiredDispositionToJudge after"
  shows "(\<not> representationsSuffice before after) \<and> (readyForDistinctAssents after \<longrightarrow>
        hasAcquiredDispositionToJudge after)"
  using assms by blast

text \<open>DM XLIV.5, paragraphs 2–10. An acquired habit makes it easier for an agent to produce an
    act. A change confined to receiving an act would leave that productive difference unexplained. Given
    the alternatives Suárez considers, the habit contributes causally to performance.\<close>
lemma dm_44_5_efficient_assistance:
  fixes makesActEasierToProduce assistance passiveOnly contributesToProducing :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and h a :: "'a"
  assumes facilitates_performance: "makesActEasierToProduce h a"
    and kinds_of_assistance: "assistance h a \<longrightarrow> passiveOnly h a \<or> contributesToProducing h a"
    and contribution_to_production: "makesActEasierToProduce h a \<longrightarrow> assistance h a \<and> \<not> passiveOnly h a"
  shows "contributesToProducing h a"
  using assms by blast

text \<open>DM XLIV.6, paragraphs 6–13. The acquired disposition helps the underlying capacity produce
    the act itself, including the degree of intensity the act attains. Ease of performance follows from
    that cooperation. The agent’s basic ability to perform the act still comes from the capacity.\<close>
lemma dm_44_6_whole_elicited_act:
  fixes habitCooperates helpsProduceAct dependsOnPower onlyChangesEase sufficesForPerformance :: "'a \<Rightarrow> 'a \<Rightarrow>
        bool"
    and h a :: "'a"
  assumes joint_production: "habitCooperates h a \<longrightarrow> helpsProduceAct h a \<and> dependsOnPower h a"
    and contribution_to_act: "helpsProduceAct h a \<longrightarrow> \<not> onlyChangesEase h a"
    and underlying_power_needed: "dependsOnPower h a \<longrightarrow> \<not> sufficesForPerformance h a"
  shows "habitCooperates h a \<longrightarrow> \<not> onlyChangesEase h a \<and> \<not> sufficesForPerformance h a"
  using assms by blast

text \<open>DM XLIV.7, paragraphs 2–5. A disposition directly contributes to acts of the capacity it
    modifies. Its contribution extends to acts resembling, or within the causal range of, those through
    which it was acquired. It can still guide another capacity indirectly by directing what the agent
    does.\<close>
lemma dm_44_7_proper_acts_of_a_habit:
  fixes directlyProduces modifiesCapacity actOf resemblesSource withinAcquiredCausalRange :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and h a f :: "'a"
  assumes same_acting_capacity: "directlyProduces h a \<longrightarrow> modifiesCapacity h f \<and> actOf a f"
    and fits_causal_range: "directlyProduces h a \<longrightarrow> resemblesSource a h \<or> withinAcquiredCausalRange a h"
    and direct_conditions_fail: "\<not> modifiesCapacity h f \<or> (\<not> resemblesSource a h \<and> \<not>
        withinAcquiredCausalRange a h)"
  shows "\<not> directlyProduces h a"
  using assms by blast

text \<open>DM XLIV.8, paragraphs 6–14, 20–21. An act that leaves an acquired disposition in the
    capacity helps cause that disposition. The disposition can then help produce a later act. Separating
    the two performances explains the reciprocal causal claims without making any act a cause of itself.\<close>
lemma dm_44_8_acts_generate_habits:
  fixes producesInVirtueOfBeingAnOperation actionItselfProducesFurtherAction :: "'a \<Rightarrow> bool"
    and generates merelyPrepares efficientlyCauses leavesStableDisposition causesAsProducedFeature :: "'a \<Rightarrow>
        'a \<Rightarrow> bool"
    and a h :: "'a"
  assumes two_causal_accounts: "generates a h \<longrightarrow> merelyPrepares a h \<or> efficientlyCauses a h"
    and lasting_effect: "leavesStableDisposition a h \<longrightarrow> \<not> merelyPrepares a h"
    and acquisition_occurs: "generates a h \<and> leavesStableDisposition a h"
    and action_as_such: "producesInVirtueOfBeingAnOperation a \<longrightarrow> actionItselfProducesFurtherAction a"
    and no_second_operation: "\<not> actionItselfProducesFurtherAction a"
    and quality_of_performance: "efficientlyCauses a h \<and> \<not> producesInVirtueOfBeingAnOperation a \<longrightarrow>
        causesAsProducedFeature a h"
  shows "(efficientlyCauses a h) \<and> (causesAsProducedFeature a h)"
  using assms by blast

text \<open>DM XLIV.9, paragraphs 6–15. One successful performance can initiate a disposition that
    further performances make stable and easy to exercise. Intellectual assent provides a qualification.
    A single evident demonstration can settle what one accepts as long as one retains the relevant
    representations.\<close>
lemma dm_44_9_inchoate_habit:
  fixes initialAcquiredDisposition settledHabit rooted rootedThroughPractice confersEase
        sameKindAsDevelopedHabit firstEvidentAssent retainsRepresentations settlesJudgment
        settledInWhatItAccepts :: "'acquisition \<Rightarrow> bool"
    and firstEffectiveAct initiates :: "'acquisition \<Rightarrow> 'acquisition \<Rightarrow> bool"
    and a h k :: "'acquisition"
  assumes first_acquisition: "firstEffectiveAct a h \<longrightarrow> initiates a h \<and> initialAcquiredDisposition h"
    and stability_condition: "settledHabit h \<longrightarrow> rooted h"
    and stability_not_yet_reached: "\<not> rooted h"
    and practice_settles: "rootedThroughPractice k \<and> confersEase k \<longrightarrow> settledHabit k"
    and continuity_of_kind: "initiates a h \<longrightarrow> sameKindAsDevelopedHabit h"
    and evident_assent: "firstEvidentAssent k \<and> retainsRepresentations k \<longrightarrow> settlesJudgment k"
    and determinate_judgment: "settlesJudgment k \<longrightarrow> settledInWhatItAccepts k"
  shows "((firstEffectiveAct a h \<longrightarrow> initialAcquiredDisposition h \<and> \<not> settledHabit h) \<and> ((firstEffectiveAct a h
        \<longrightarrow> sameKindAsDevelopedHabit h) \<and> (rootedThroughPractice k \<and> confersEase k \<longrightarrow> settledHabit k))) \<and>
        (firstEvidentAssent k \<and> retainsRepresentations k \<longrightarrow> settledInWhatItAccepts k)"
  using assms by blast

text \<open>DM XLIV.10, paragraphs 3, 9–12, 15–18. Suárez considers it probable that repeating equally
    intense performances makes performance at that level easier until the gain is exhausted. Readiness
    to perform at a higher level calls for a correspondingly stronger cause. These are different senses
    of improvement.\<close>
lemma dm_44_10_two_senses_of_growth:
  fixes equalPractice belowSaturation easierAtSameDegree strongerSource readinessAboveSource :: "'practice \<Rightarrow>
        bool"
    and p :: "'practice"
  assumes learning_at_fixed_level: "equalPractice p \<and> belowSaturation p \<longrightarrow> easierAtSameDegree p"
    and equal_practice: "equalPractice p \<longrightarrow> \<not> strongerSource p"
    and higher_level_needs_stronger_source: "readinessAboveSource p \<longrightarrow> strongerSource p"
  shows "equalPractice p \<and> belowSaturation p \<longrightarrow> easierAtSameDegree p \<and> \<not> readinessAboveSource p"
  using assms by blast

text \<open>DM XLIV.11, paragraphs 20–29, 51–57, 62–70. One disposition can extend to several objects
    when exercising it involves the same kind of operation. A science can also develop through several
    coordinated dispositions to demonstrate different conclusions. Their organization explains the unity
    of the science. Suárez leaves open the precise criterion for when one simple disposition suffices.\<close>
lemma dm_44_11_unity_of_science:
  fixes distinctDemonstrations hasSeveralAcquiredDispositions coordinated unifiedByOrganization
        singleSimpleQuality :: "'discipline \<Rightarrow> bool"
    and science :: "'discipline"
  assumes distinct_demonstrations: "distinctDemonstrations science \<longrightarrow> hasSeveralAcquiredDispositions science"
    and organization_of_parts: "coordinated science \<and> hasSeveralAcquiredDispositions science \<longrightarrow>
        unifiedByOrganization science"
    and plurality_of_dispositions: "hasSeveralAcquiredDispositions science \<longrightarrow> \<not> singleSimpleQuality science"
  shows "distinctDemonstrations science \<and> coordinated science \<longrightarrow> unifiedByOrganization science \<and> \<not>
        singleSimpleQuality science"
  using assms by blast

text \<open>DM XLIV.12, paragraphs 2–6, 9–16, 21–23. Disuse can allow obstacles or contrary activities
    to arise. Such factors can weaken an acquired disposition. Difficulty exercising it is also
    consistent with the disposition’s persisting intact, so interrupted performance alone does not
    establish intrinsic loss.\<close>
lemma dm_44_12_disuse_and_loss:
  fixes dispositionWeakens opposingCause disuseAlone blockedExercise :: "'disposition \<Rightarrow> bool"
    and h :: "'disposition"
  assumes loss_needs_cause: "dispositionWeakens h \<longrightarrow> opposingCause h"
    and disuse_without_opposition: "disuseAlone h \<longrightarrow> \<not> opposingCause h"
    and exercise_impeded: "blockedExercise h \<and> disuseAlone h"
  shows "blockedExercise h \<and> \<not> dispositionWeakens h"
  using assms by blast

text \<open>DM XLIV.13, paragraphs 37–45, 47–54. An intellectual disposition is theoretical insofar as
    its aim is understanding truth for its own sake. It is practical insofar as it supplies a rule for
    action. Suárez holds that faith can serve both ends under different descriptions.\<close>
lemma dm_44_13_ends_of_intellectual_habits:
  fixes aimsAtTruthForItself theoretical givesRuleForAction actionGuiding :: "'disposition \<Rightarrow> bool"
    and h :: "'disposition"
  assumes theoretical_end: "aimsAtTruthForItself h \<longrightarrow> theoretical h"
    and practical_end: "givesRuleForAction h \<longrightarrow> actionGuiding h"
    and both_ends: "aimsAtTruthForItself h \<and> givesRuleForAction h"
  shows "actionGuiding h \<and> theoretical h"
  using assms by blast

end
