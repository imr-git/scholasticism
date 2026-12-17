theory Scriptural_Testimony_Moral_Objects_And_Conditional_Promises_Disputed
  imports False_Signification_And_Three_Divisions_Of_Lying_Disputed Scriptural_Senses
begin

lemma differences_in_the_evangelists_wording_entail_different_meanings_only_given_an_additional_assumption:
  fixes meaning :: "'w \<Rightarrow> 't"
    and first second :: "'w"
  assumes "first \<noteq> second"
    "\<forall> a b. meaning a = meaning b \<longrightarrow> a = b"
  shows "meaning first \<noteq> meaning second"
  using assms by blast

lemma the_argument_from_the_midwives_reward_requires_that_the_disputed_act_itself_was_rewarded:
  fixes lie sinful receivesReward :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "lie act"
    "receivesReward act"
    "\<forall> a. sinful a \<longrightarrow> \<not> receivesReward a"
  shows "\<not> (\<forall> a. lie a \<longrightarrow> sinful a)"
  using assms by blast

lemma praise_of_a_biblical_person_would_commend_every_reported_deed_only_under_a_universal_restriction:
  fixes commended :: "'p \<Rightarrow> bool"
    and did :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and exemplary :: "'a \<Rightarrow> bool"
    and person :: "'p"
    and deed :: "'a"
  assumes "commended person"
    "did person deed"
    "\<forall> p a. commended p \<longrightarrow> did p a \<longrightarrow> exemplary a"
  shows "exemplary deed"
  using assms by blast

lemma comparing_two_harms_does_not_yet_supply_the_objectors_rule_of_permission:
  fixes harm :: "'a \<Rightarrow> nat"
    and permissible :: "'a \<Rightarrow> bool"
    and act alternative :: "'a"
  assumes "harm act < harm alternative"
    "\<forall> a b. harm a < harm b \<longrightarrow> permissible a"
  shows "permissible act"
  using assms by blast

lemma a_promised_act_that_should_be_omitted_challenges_any_unconditional_rule_to_perform_every_promise:
  fixes promised obligatory :: "'a \<Rightarrow> bool"
    and wrongful :: "'a"
  assumes "promised wrongful"
    "\<not> obligatory wrongful"
  shows "\<not> (\<forall> a. promised a \<longrightarrow> obligatory a)"
  using assms by blast

lemma an_unbelieved_joke_would_be_exempt_if_actual_deception_were_necessary_for_fault:
  fixes deceives culpable :: "'a \<Rightarrow> bool"
    and joke :: "'a"
  assumes "\<not> deceives joke"
    "\<forall> a. culpable a \<longrightarrow> deceives a"
  shows "\<not> culpable joke"
  using assms by blast

lemma sirachs_prohibition_reaches_each_instance_under_the_universal_reading_cited:
  fixes lies shouldBeWilled :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "\<forall> a. lies a \<longrightarrow> \<not> shouldBeWilled a"
    "lies act"
  shows "\<not> shouldBeWilled act"
  using assms by blast

lemma different_words_reporting_the_same_meaning_can_be_equally_accurate:
  fixes meaning :: "'w \<Rightarrow> 't"
    and first second :: "'w"
    and eventMeaning :: "'t"
  assumes "first \<noteq> second"
    "meaning first = eventMeaning"
    "meaning second = meaning first"
  shows "first \<noteq> second \<and> meaning first = eventMeaning \<and> meaning second = eventMeaning"
  using assms by blast

lemma the_reward_of_the_midwives_can_be_attributed_to_their_fear_of_god_without_being_a_reward_for_the_lie:
  fixes groundsReward :: "'g \<Rightarrow> bool"
    and fearOfGod falseStatement :: "'g"
  assumes "groundsReward fearOfGod"
    "\<forall> g. groundsReward g \<longrightarrow> g = fearOfGod"
    "falseStatement \<noteq> fearOfGod"
  shows "groundsReward fearOfGod \<and> \<not> groundsReward falseStatement"
  using assms by blast

lemma commendation_of_judiths_concern_for_her_people_can_be_specified_without_commending_every_deed:
  fixes commended :: "'g \<Rightarrow> bool"
    and concern deed :: "'g"
  assumes "commended concern"
    "\<forall> g. commended g \<longrightarrow> g = concern"
    "deed \<noteq> concern"
  shows "\<exists> g. commended g \<and> \<not> commended deed"
  using assms by blast

lemma a_benevolent_end_cannot_by_itself_rectify_the_chosen_false_signification:
  fixes lie dueSignification goodAct benevolentEnd :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "lie act"
    "benevolentEnd act"
    "\<forall> a. lie a \<longrightarrow> \<not> dueSignification a"
    "\<forall> a. goodAct a \<longrightarrow> dueSignification a"
  shows "benevolentEnd act \<and> \<not> goodAct act"

proof
  show "benevolentEnd act" using assms by simp
  have rule: "\<forall>a. lie a \<longrightarrow> \<not> goodAct a"
    by (rule a_good_purpose_cannot_supply_a_missing_due_object[where hasDueSignification=dueSignification]) (use assms in auto)+
  from rule assms show "\<not> goodAct act" by blast
qed

lemma unforeseen_changed_conditions_can_release_a_sincere_promise_without_making_it_a_lie_when_given:
  fixes correspondsToIntention lieWhenGiven sameConditions nowDue :: "'p \<Rightarrow> bool"
    and promise :: "'p"
  assumes "correspondsToIntention promise"
    "\<forall> p. lieWhenGiven p \<longrightarrow> \<not> correspondsToIntention p"
    "\<not> sameConditions promise"
    "\<forall> p. nowDue p \<longrightarrow> sameConditions p"
  shows "\<not> lieWhenGiven promise \<and> \<not> nowDue promise"
  using assms by blast

lemma the_literal_sense_of_a_scriptural_figure_can_be_the_intended_spiritual_reality:
  fixes figure :: "'w"
    and power limb :: "'t"
    and intended :: "'w \<Rightarrow> 't"
    and literal :: "'w \<Rightarrow> 't \<Rightarrow> bool"
  assumes "intended figure = power"
    "\<forall> w t. literal w t \<longleftrightarrow> intended w = t"
    "power \<noteq> limb"
  shows "literal figure power \<and> \<not> literal figure limb"
  by (rule the_arm_signifies_operative_power_in_the_literal_sense[where intended=intended]) (use assms in auto)+

end
