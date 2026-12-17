theory Aquinas_KeepingTheGardenAndTheAgentWhoCultivates
  imports Aquinas_FittingHabitationsForAngelsHumansAndTheBlessed
begin

lemma agriculture_can_exist_without_penal_toil_if_the_work_remains_when_the_affliction_is_removed:
  fixes tilling :: "'act"
    and farming distress delightful :: "'act \<Rightarrow> bool"
  assumes "farming tilling \<and> delightful tilling"
    "\<forall> a. delightful a \<longrightarrow> \<not> distress a"
  shows "(farming tilling \<and> \<not> distress tilling) \<and> \<not> (\<forall> a. farming a \<longrightarrow> distress a)"
  using assms by blast

lemma keeping_possession_against_forfeiture_and_guarding_against_an_invader_answer_different_risks:
  fixes fidelity breach :: "'course"
    and invaded forfeits keeps :: "'course \<Rightarrow> bool"
  assumes "\<forall> h. \<not> invaded h"
    "keeps fidelity \<and> forfeits breach"
    "\<forall> h. forfeits h \<longrightarrow> \<not> keeps h"
  shows "(\<not> invaded breach \<and> \<not> keeps breach) \<and> \<not> (\<forall> h. \<not> invaded h \<longrightarrow> keeps h) \<and> fidelity \<noteq> breach"
  using assms by blast

lemma tending_one_thing_for_anothers_benefit_does_not_reverse_their_order_as_means_and_end:
  fixes garden human :: "'thing"
    and work :: "'act"
    and object beneficiary :: "'act \<Rightarrow> 'thing"
  assumes "object work = garden"
    "beneficiary work = human"
    "garden \<noteq> human"
  shows "object work \<noteq> beneficiary work \<and> \<not> (\<forall> a. object a = beneficiary a)"
  using assms by auto

lemma the_latin_and_greek_discussion_of_genesis_preserves_the_charge_to_work_and_keep_while_leaving_its_arguments_to_be_interpreted:
  fixes divine humanReading :: "'reading"
    and god human garden :: "'being"
    and worker tended :: "'reading \<Rightarrow> 'being"
  assumes "worker divine = god \<and> tended divine = human"
    "worker humanReading = human \<and> tended humanReading = garden"
    "god \<noteq> human \<and> human \<noteq> garden"
  shows "divine \<noteq> humanReading \<and> worker divine \<noteq> worker humanReading \<and> tended divine \<noteq> tended humanReading"
  using assms by auto

lemma the_creator_can_act_on_an_existing_person_to_make_that_person_just_just_as_cultivation_can_make_existing_land_fruitful:
  fixes illuminated withdrawn :: "'stage"
    and existsPerson receives just :: "'stage \<Rightarrow> bool"
  assumes "existsPerson illuminated \<and> existsPerson withdrawn"
    "receives illuminated \<and> \<not> receives withdrawn"
    "\<forall> s. just s \<longrightarrow> receives s"
    "just illuminated"
  shows "(just illuminated \<and> existsPerson withdrawn \<and> \<not> just withdrawn) \<and> \<not> (\<forall> s. existsPerson s \<longrightarrow> just s)"
  using assms by blast

lemma cultivation_that_reveals_a_natural_capacity_and_fidelity_that_prevents_expulsion_both_benefit_the_person:
  fixes work keeping :: "'act"
    and instructive delightful retains benefits :: "'act \<Rightarrow> bool"
  assumes "instructive work"
    "\<forall> a. instructive a \<longrightarrow> delightful a"
    "retains keeping"
    "\<forall> a. delightful a \<longrightarrow> benefits a"
    "\<forall> a. retains a \<longrightarrow> benefits a"
  shows "(instructive work \<and> benefits work) \<and> (retains keeping \<and> benefits keeping)"
  using cultivating_and_keeping_the_garden_can_benefit_the_person[where work=work and keeping=keeping and delightful=delightful and preventsLoss=retains and benefitsPerson=benefits] assms by blast

end
