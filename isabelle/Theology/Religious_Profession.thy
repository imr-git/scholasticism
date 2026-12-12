theory Religious_Profession
  imports Episcopal_Office
begin

lemma a_stable_dedication_can_order_many_distinct_acts_to_divine_service:
  fixes professed :: "'p \<Rightarrow> bool"
    and undertakes directsToService :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and religious :: "'p"
  assumes "professed religious"
    "\<forall> p a. professed p \<longrightarrow> undertakes p a \<longrightarrow> directsToService p a"
  shows "\<forall> a. undertakes religious a \<longrightarrow> directsToService religious a"
  using assms by blast

lemma undertaking_one_rule_need_not_bind_a_person_to_every_permissible_exercise:
  fixes useful writtenInRule bindingByProfession :: "'a \<Rightarrow> bool"
    and exercise :: "'a"
  assumes "useful exercise"
    "\<not> writtenInRule exercise"
    "\<forall> a. bindingByProfession a \<longrightarrow> writtenInRule a"
  shows "\<not> (\<forall> a. useful a \<longrightarrow> bindingByProfession a)"
  using assms by blast

lemma renouncing_property_can_remove_a_source_of_distraction_in_training_for_charity:
  fixes renouncesProperty removesCare aidsAttention :: "'a \<Rightarrow> bool"
    and poverty :: "'a"
  assumes "renouncesProperty poverty"
    "\<forall> a. renouncesProperty a \<longrightarrow> removesCare a"
    "\<forall> a. removesCare a \<longrightarrow> aidsAttention a"
  shows "aidsAttention poverty"
  using assms by blast

lemma continence_can_release_someone_from_the_peculiar_cares_of_married_life:
  fixes vowedContinence freeFromMaritalCares availableForService :: "'p \<Rightarrow> bool"
    and religious :: "'p"
  assumes "vowedContinence religious"
    "\<forall> p. vowedContinence p \<longrightarrow> freeFromMaritalCares p"
    "\<forall> p. freeFromMaritalCares p \<longrightarrow> availableForService p"
  shows "availableForService religious"
  using assms by blast

lemma training_under_direction_gives_obedience_a_role_in_religious_discipline:
  fixes undertakingTraining acceptsDirection underObedience :: "'p \<Rightarrow> bool"
    and learner :: "'p"
  assumes "undertakingTraining learner"
    "\<forall> p. undertakingTraining p \<longrightarrow> acceptsDirection p"
    "\<forall> p. acceptsDirection p \<longrightarrow> underObedience p"
  shows "underObedience learner"
  using assms by blast

lemma a_vow_adds_a_standing_bond_to_the_work_undertaken:
  fixes promisesToGod bound :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and religious :: "'p"
    and work :: "'a"
  assumes "promisesToGod religious work"
    "\<forall> p a. promisesToGod p a \<longrightarrow> bound p a"
  shows "\<exists> a. promisesToGod religious a \<and> bound religious a"
  using assms by blast

datatype vow_of_profession = Poverty_Vow | Chastity_Vow | Obedience_Vow
datatype offering_of_profession = Possessions_Offered | Bodily_Use_Offered | Will_Offered

fun offering_of_vow where
  "offering_of_vow Poverty_Vow = Possessions_Offered"
| "offering_of_vow Chastity_Vow = Bodily_Use_Offered"
| "offering_of_vow Obedience_Vow = Will_Offered"

lemma the_three_vows_address_possessions_bodily_use_and_self_direction:
  "(\<forall>a b. offering_of_vow a = offering_of_vow b \<longrightarrow> a = b) \<and> (\<forall>d. \<exists>v. offering_of_vow v = d)"
proof
  show "\<forall>a b. offering_of_vow a = offering_of_vow b \<longrightarrow> a = b"
    by (metis offering_of_vow.simps offering_of_profession.distinct vow_of_profession.exhaust)
  show "\<forall>d. \<exists>v. offering_of_vow v = d"
    by (metis offering_of_vow.simps offering_of_profession.exhaust)
qed

lemma obedience_can_reach_the_will_through_which_other_offerings_are_made:
  fixes offersWill offersExternalGoods ranksPrior :: "'v \<Rightarrow> bool"
    and obedience poverty :: "'v"
  assumes "offersWill obedience"
    "offersExternalGoods poverty"
    "\<forall> v. offersWill v \<longrightarrow> ranksPrior v"
  shows "ranksPrior obedience \<and> offersExternalGoods poverty"
  using assms by blast

lemma the_presence_of_a_practice_in_a_rule_does_not_alone_make_every_lapse_grave:
  fixes inRule expresslyCommanded breachesVow gravelyWrongThroughObedience :: "'a \<Rightarrow> bool"
    and lapse :: "'a"
  assumes "inRule lapse"
    "\<not> expresslyCommanded lapse"
    "\<not> breachesVow lapse"
    "\<forall> a. gravelyWrongThroughObedience a \<longrightarrow> expresslyCommanded a \<or> breachesVow a"
  shows "\<exists> a. inRule a \<and> \<not> gravelyWrongThroughObedience a"
  using assms by blast

lemma violation_of_a_vow_can_add_a_second_ground_of_fault:
  fixes primaryWrong breachesVow additionalFault :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "primaryWrong deed"
    "breachesVow deed"
    "\<forall> a. breachesVow a \<longrightarrow> additionalFault a"
  shows "primaryWrong deed \<and> additionalFault deed"
  using assms by blast

end
