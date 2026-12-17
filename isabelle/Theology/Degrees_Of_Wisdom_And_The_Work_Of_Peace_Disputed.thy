theory Degrees_Of_Wisdom_And_The_Work_Of_Peace_Disputed
  imports Sources_Objects_And_Acts_Of_Wisdom_Disputed
begin

lemma the_objection_from_jeremiah_assumes_every_gift_incompatible_with_mortal_fault_is_a_proper_ground_for_boasting:
  fixes incompatibleWithMortal properGroundForBoast :: "'h \<Rightarrow> bool"
    and wisdom :: "'h"
  assumes "\<not> properGroundForBoast wisdom"
    "\<forall> h. incompatibleWithMortal h \<longrightarrow> properGroundForBoast h"
  shows "\<not> incompatibleWithMortal wisdom"
  using assms by blast

lemma the_argument_from_romans_requires_knowledge_of_divine_truth_to_be_sufficient_for_wisdom_as_gift:
  fixes knowsDivineTruth unjust wisdomAsGift :: "'p \<Rightarrow> bool"
    and agent :: "'p"
  assumes "knowsDivineTruth agent \<and> unjust agent"
    "\<forall> p. knowsDivineTruth p \<longrightarrow> wisdomAsGift p"
  shows "\<exists> p. wisdomAsGift p \<and> unjust p"
  using assms by blast

lemma augustines_claim_for_charity_excludes_other_gifts_as_marks_only_if_distinct_gifts_cannot_depend_on_it:
  fixes distinguishes :: "'h \<Rightarrow> bool"
    and wisdom charity :: "'h"
  assumes "wisdom \<noteq> charity"
    "\<forall> h. distinguishes h \<longrightarrow> h = charity"
  shows "\<not> distinguishes wisdom"
  using assms by blast

lemma wisdom_ones_description_excludes_the_gift_from_the_state_to_which_the_text_opposes_it:
  fixes subjectToSin harborsWisdom :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "subjectToSin person"
    "\<forall> p. subjectToSin p \<longrightarrow> \<not> harborsWisdom p"
  shows "\<not> harborsWisdom person"
  using assms by blast

lemma jeremiahs_prohibition_and_pauls_language_of_glory_can_concern_distinct_grounds:
  fixes properObjectOfGlory :: "'w \<Rightarrow> bool"
    and humanWisdom divineGift :: "'w"
  assumes "\<not> properObjectOfGlory humanWisdom"
    "properObjectOfGlory divineGift"
  shows "humanWisdom \<noteq> divineGift"
  using assms by metis

lemma studied_knowledge_can_remain_in_someone_who_lacks_the_gift_dependent_on_charity:
  fixes learned wisdom affinity charity mortalFault :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "learned person"
    "mortalFault person"
    "\<forall> p. wisdom p \<longrightarrow> affinity p"
    "\<forall> p. affinity p \<longrightarrow> charity p"
    "\<forall> p. mortalFault p \<longrightarrow> \<not> charity p"
  shows "learned person \<and> \<not> wisdom person"
proof (rule conjI)
  show "learned person" using assms(1) .
  show "\<not> wisdom person"
  proof
    assume gift: "wisdom person"
    from gift assms(3-5) have "\<not> mortalFault person"
      by (rule a_judgment_requiring_charitable_affinity_is_incompatible_with_loss_of_charity)
    with assms(2) show False by contradiction
  qed
qed

lemma a_distinct_gift_can_mark_charitys_presence_if_it_presupposes_charity:
  fixes wisdom charity excludedState :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. wisdom p \<longrightarrow> charity p"
    "\<forall> p. charity p \<longrightarrow> \<not> excludedState p"
  shows "\<forall> p. wisdom p \<longrightarrow> \<not> excludedState p"
  using assms by blast

lemma the_objection_from_wisdom_spoken_among_the_perfect_treats_hearing_mysteries_as_a_condition_of_any_possession_of_wisdom:
  fixes hasGrace perfect hearsMysteries hasWisdom :: "'p \<Rightarrow> bool"
    and beginner :: "'p"
  assumes "hasGrace beginner"
    "\<not> perfect beginner"
    "\<forall> p. hearsMysteries p \<longrightarrow> perfect p"
    "\<forall> p. hasWisdom p \<longrightarrow> hearsMysteries p"
  shows "\<exists> p. hasGrace p \<and> \<not> hasWisdom p"
  using assms by blast

lemma the_objection_takes_judgment_in_wisdom_to_require_authority_to_judge_other_persons:
  fixes hasGrace holdsOffice judgesOthers hasWisdom :: "'p \<Rightarrow> bool"
    and member :: "'p"
  assumes "hasGrace member"
    "\<not> holdsOffice member"
    "\<forall> p. judgesOthers p \<longrightarrow> holdsOffice p"
    "\<forall> p. hasWisdom p \<longrightarrow> judgesOthers p"
  shows "hasGrace member \<and> \<not> hasWisdom member"
  using assms by blast

lemma the_objection_from_impeded_reasoning_requires_present_exercise_to_be_necessary_for_possession_of_the_gift:
  fixes hasGrace exercisesJudgment hasWisdom :: "'p \<Rightarrow> bool"
    and baptizedPerson :: "'p"
  assumes "hasGrace baptizedPerson"
    "\<not> exercisesJudgment baptizedPerson"
    "\<forall> p. hasWisdom p \<longrightarrow> exercisesJudgment p"
  shows "hasGrace baptizedPerson \<and> \<not> hasWisdom baptizedPerson"
  using assms by blast

lemma proverbs_eight_and_wisdom_seven_connect_love_of_god_and_the_indwelling_of_wisdom_in_the_contrary_argument:
  fixes hasCharity lovedByGod indwellingWisdom :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. hasCharity p \<longrightarrow> lovedByGod p"
    "\<forall> p. lovedByGod p \<longrightarrow> indwellingWisdom p"
  shows "\<forall> p. hasCharity p \<longrightarrow> indwellingWisdom p"
  using assms by blast

lemma pauls_speech_of_hidden_mysteries_does_not_identify_personal_spiritual_direction_with_a_public_teaching_gift:
  fixes sufficientJudgment teachesMysteries :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "sufficientJudgment person"
    "\<not> teachesMysteries person"
  shows "\<not> (\<forall> p. sufficientJudgment p \<longrightarrow> teachesMysteries p)"
  using assms by (rule wisdom_sufficient_for_ones_salvation_is_distinct_from_a_teaching_gift)

lemma a_person_can_be_responsible_for_their_own_conduct_without_holding_office_over_others:
  fixes directsOwn mayJudgeOthers holdsOffice :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "directsOwn person"
    "\<not> holdsOffice person"
    "\<forall> p. mayJudgeOthers p \<longrightarrow> holdsOffice p"
  shows "directsOwn person \<and> \<not> mayJudgeOthers person"
  using assms by blast

lemma a_habit_can_remain_present_despite_a_bodily_impediment_to_its_current_exercise:
  fixes hasHabit impeded usesReason expressesWisdom :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "hasHabit person"
    "impeded person"
    "\<forall> p. impeded p \<longrightarrow> \<not> usesReason p"
    "\<forall> p. expressesWisdom p \<longrightarrow> usesReason p"
  shows "hasHabit person \<and> \<not> expressesWisdom person"
  using assms by blast

lemma the_objection_from_charity_links_the_possession_of_peace_and_the_spirit_of_adoption_to_the_same_gift:
  fixes associatedWithPeace associatedWithAdoption soleAttribution :: "'h \<Rightarrow> bool"
    and charity :: "'h"
  assumes "associatedWithPeace charity"
    "associatedWithAdoption charity"
    "\<forall> h. associatedWithPeace h \<longrightarrow> associatedWithAdoption h \<longrightarrow> soleAttribution h"
  shows "soleAttribution charity"
  using assms by blast

lemma the_objection_from_wisdom_seven_gives_charity_priority_if_it_is_wisdoms_more_immediate_effect:
  fixes nearer manifestsBetter :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and charitableLove peace :: "'e"
  assumes "nearer charitableLove peace"
    "\<forall> x y. nearer x y \<longrightarrow> manifestsBetter x y"
  shows "manifestsBetter charitableLove peace"
  using assms by blast

lemma the_objection_from_james_requires_all_listed_features_of_wisdom_to_have_equal_status_as_its_end:
  fixes inList :: "'e \<Rightarrow> bool"
    and rank :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and peace modesty :: "'e"
  assumes "inList peace \<and> inList modesty"
    "\<forall> x y. inList x \<longrightarrow> inList y \<longrightarrow> rank x y"
  shows "rank peace modesty \<and> rank modesty peace"
  using assms by blast

lemma augustines_description_of_the_peacemaker_connects_the_beatitude_to_reason_ordering_the_movements_of_the_person:
  fixes makesPeace passionsInOrder manifestsWisdom :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. makesPeace p \<longrightarrow> passionsInOrder p"
    "\<forall> p. passionsInOrder p \<longrightarrow> manifestsWisdom p"
  shows "\<forall> p. makesPeace p \<longrightarrow> manifestsWisdom p"
  using assms by blast

lemma wisdoms_ordering_can_explain_making_peace_while_charity_explains_the_possession_of_peace:
  fixes wise hasCharity hasPeace :: "'p \<Rightarrow> bool"
    and restoresOrder makesPeace :: "'p \<Rightarrow> 's \<Rightarrow> bool"
    and person :: "'p"
    and situation :: "'s"
  assumes "wise person"
    "restoresOrder person situation"
    "\<forall> p s. wise p \<longrightarrow> restoresOrder p s \<longrightarrow> makesPeace p s"
    "hasCharity person"
    "\<forall> p. hasCharity p \<longrightarrow> hasPeace p"
  shows "makesPeace person situation \<and> hasPeace person"
proof (rule conjI)
  from assms(1-3) show "makesPeace person situation" by (rule wisdom_can_contribute_to_peace_by_bringing_acts_under_due_order)
  from assms(4,5) show "hasPeace person" by blast
qed

lemma the_order_from_uncreated_wisdom_through_charity_to_wisdom_as_gift_distinguishes_two_senses_of_wisdom:
  fixes priorTo :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and uncreated charity infused :: "'g"
  assumes "priorTo uncreated charity"
    "priorTo charity infused"
    "\<forall> x y z. priorTo x y \<longrightarrow> priorTo y z \<longrightarrow> priorTo x z"
    "\<forall> x. \<not> priorTo x x"
  shows "uncreated \<noteq> infused"
  using assms by metis

lemma the_removal_of_disorder_can_begin_a_sequence_which_reaches_peace_as_its_end:
  fixes beforeEffect :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and finalEffect :: "'e \<Rightarrow> bool"
    and purity moderation peace :: "'e"
  assumes "beforeEffect purity moderation"
    "beforeEffect moderation peace"
    "finalEffect peace"
    "\<forall> x y z. beforeEffect x y \<longrightarrow> beforeEffect y z \<longrightarrow> beforeEffect x z"
  shows "beforeEffect purity peace \<and> finalEffect peace"
  using assms by blast

end
