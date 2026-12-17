theory Immediate_Claims_And_The_Reach_Of_Justice_Disputed
  imports Legal_Justice_And_The_Good_Of_The_Community_Disputed
begin

lemma if_general_justice_met_every_interpersonal_need_immediately_a_second_habit_for_that_whole_task_would_be_redundant:
  fixes interpersonal servedImmediately :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. interpersonal a \<longrightarrow> servedImmediately a"
  shows "\<not> (\<exists> a. interpersonal a \<and> \<not> servedImmediately a)"
  using assms by blast

lemma distinguishing_one_person_from_a_community_by_number_alone_would_fail_to_supply_a_new_formal_object:
  fixes formalObject :: "'v \<Rightarrow> 'o"
    and particularJustice legalJustice :: "'v"
  assumes "formalObject particularJustice = formalObject legalJustice"
    "\<forall> x y. formalObject x = formalObject y \<longrightarrow> x = y"
  shows "particularJustice = legalJustice"
  using assms by blast

lemma if_each_social_scale_required_its_own_unqualified_justice_the_household_would_also_require_one:
  fixes scale needsDistinctJustice :: "'s \<Rightarrow> bool"
    and household :: "'s"
  assumes "scale household"
    "\<forall> s. scale s \<longrightarrow> needsDistinctJustice s"
  shows "needsDistinctJustice household"
  using assms by blast

lemma the_commentary_on_the_beatitude_distinguishes_a_particular_justice_contrary_to_avarice_from_universal_virtue:
  fixes possibleReading opposesAvarice :: "'r \<Rightarrow> bool"
    and universalReading particularReading :: "'r"
  assumes "possibleReading universalReading \<and> possibleReading particularReading"
    "opposesAvarice particularReading"
    "universalReading \<noteq> particularReading"
  shows "\<exists> r. possibleReading r \<and> opposesAvarice r \<and> r \<noteq> universalReading"
  using assms by metis

datatype term_of_direction = LegalAct | SharedGood | PersonalGood
fun immediate_direction :: "term_of_direction \<Rightarrow> term_of_direction \<Rightarrow> bool" where
  "immediate_direction LegalAct SharedGood = True"
| "immediate_direction SharedGood PersonalGood = True"
| "immediate_direction _ _ = False"

lemma an_ordering_to_the_community_can_reach_a_person_through_an_intermediate_end:
  "(\<exists>middle. immediate_direction LegalAct middle \<and> immediate_direction middle PersonalGood) \<and>
   \<not> immediate_direction LegalAct PersonalGood"
  by (intro conjI, rule exI[where x=SharedGood]) simp_all

lemma one_common_aim_leaves_undetermined_which_person_holds_an_individual_claim:
  fixes dueTo :: "'a \<Rightarrow> 'p"
    and commonAim :: "'a \<Rightarrow> 'g"
    and first second :: "'a"
  assumes "commonAim first = commonAim second"
    "dueTo first \<noteq> dueTo second"
  shows "\<not> (\<forall> a b. commonAim a = commonAim b \<longrightarrow> dueTo a = dueTo b)"
  using assms by (rule the_good_of_one_other_person_has_a_distinct_relation_to_action)

lemma a_domestic_relation_and_civic_standing_can_be_distinguished_by_the_formal_order_considered:
  fixes orderOf :: "'r \<Rightarrow> 'o"
    and domestic civic :: "'r"
  assumes "orderOf domestic \<noteq> orderOf civic"
  shows "domestic \<noteq> civic"
  using assms by metis

lemma reading_the_euphrates_gloss_as_assigning_justice_to_every_faculty_would_challenge_a_unique_faculty_as_its_subject:
  fixes containsJustice :: "'p \<Rightarrow> bool"
    and first second :: "'p"
  assumes "\<forall> p. containsJustice p"
    "first \<noteq> second"
  shows "\<not> (\<forall> x y. containsJustice x \<longrightarrow> containsJustice y \<longrightarrow> x = y)"
  using assms by blast

lemma augustines_language_about_justice_spreading_through_all_virtues_excludes_special_matter_only_under_a_further_inference:
  fixes diffusesThroughAll hasSpecialMatter :: "'v \<Rightarrow> bool"
    and justice :: "'v"
  assumes "diffusesThroughAll justice"
    "\<forall> v. diffusesThroughAll v \<longrightarrow> \<not> hasSpecialMatter v"
  shows "\<not> hasSpecialMatter justice"
  using assms by blast

lemma ordering_every_matter_of_life_to_others_would_give_particular_justice_universal_scope_if_all_such_ordering_were_immediate:
  fixes matterOfLife referableToOthers particularJustice :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. matterOfLife a \<longrightarrow> referableToOthers a"
    "\<forall> a. referableToOthers a \<longrightarrow> particularJustice a"
  shows "\<forall> a. matterOfLife a \<longrightarrow> particularJustice a"
  using assms by blast

lemma goods_transferred_in_shared_life_supply_the_interpersonal_matter_mentioned_in_the_ethics:
  fixes transfersTo ordersToOther :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and transaction :: "'a"
    and recipient :: "'p"
  assumes "transfersTo transaction recipient"
    "\<forall> a p. transfersTo a p \<longrightarrow> ordersToOther a p"
  shows "\<exists> a. transfersTo a recipient \<and> ordersToOther a recipient"
  using assms by (rule external_operations_can_order_one_person_immediately_to_another)

lemma justice_in_the_will_can_direct_other_powers_without_inhering_in_each_power:
  fixes subjectOfHabit directedByWill :: "'p \<Rightarrow> bool"
    and will sense :: "'p"
  assumes "subjectOfHabit will"
    "directedByWill sense"
    "\<forall> p. subjectOfHabit p \<longrightarrow> p = will"
    "sense \<noteq> will"
  shows "subjectOfHabit will \<and> directedByWill sense \<and> \<not> subjectOfHabit sense"
  using assms by blast

lemma a_general_condition_can_be_shared_by_cardinal_virtues_whose_special_matters_differ:
  fixes firm :: "'h \<Rightarrow> bool"
    and matter :: "'h \<Rightarrow> 'o"
    and courage temperance :: "'h"
  assumes "firm courage"
    "firm temperance"
    "matter courage \<noteq> matter temperance"
  shows "firm courage \<and> firm temperance \<and> courage \<noteq> temperance"
  using assms by (rule special_matter_distinguishes_cardinal_habits)

lemma an_interior_passion_can_have_an_interpersonal_effect_without_itself_constituting_an_external_operation:
  fixes immediatelyInterpersonal :: "'a \<Rightarrow> bool"
    and causes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and passion operation :: "'a"
  assumes "causes passion operation"
    "immediatelyInterpersonal operation"
    "\<not> immediatelyInterpersonal passion"
  shows "causes passion operation \<and> passion \<noteq> operation"
  using assms by metis

end
