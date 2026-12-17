theory Goods_Ordered_To_Ends_And_Virtues_Opposed_To_Faults
  imports Common_Liability_And_Unequal_Disorders
begin

lemma calling_the_object_matter_excludes_its_role_in_gravity_only_if_matter_cannot_also_specify_the_form_of_the_act:
  fixes objectChosen :: "'o"
    and matter specifies affectsGravity :: "'o \<Rightarrow> bool"
  assumes "matter objectChosen"
    "\<forall> x. matter x \<longrightarrow> \<not> specifies x"
    "\<forall> x. affectsGravity x \<longrightarrow> specifies x"
  shows "\<not> affectsGravity objectChosen"
  using assms by blast

lemma one_object_can_be_the_matter_about_which_a_deed_is_done_and_the_intended_end_that_gives_it_its_form:
  fixes act :: "'a"
    and matterAbout intended :: "'a \<Rightarrow> 'o"
    and grade :: "'o \<Rightarrow> 'g"
    and gravity :: "'a \<Rightarrow> 'g"
  assumes "matterAbout act = intended act"
    "\<forall> a. gravity a = grade (intended a)"
  shows "gravity act = grade (matterAbout act)"
  using assms by metis

lemma measuring_the_badness_of_an_act_only_by_aversion_discounts_object_differences_if_they_are_assumed_irrelevant_to_aversion:
  fixes x y :: "'a"
    and objectOf :: "'a \<Rightarrow> 'o"
    and aversion :: "'a \<Rightarrow> 'v"
    and assess :: "'v \<Rightarrow> 'g"
  assumes "objectOf x \<noteq> objectOf y"
    "aversion x = aversion y"
  shows "objectOf x \<noteq> objectOf y \<and> assess (aversion x) = assess (aversion y)"
  using assms by metis

lemma disordered_conversion_can_vary_the_aversion_that_is_measured_even_if_the_object_is_appetible_as_a_good:
  fixes x y :: "'a"
    and choiceDisorder aversion :: "'a \<Rightarrow> nat"
    and appetible :: "'a \<Rightarrow> bool"
  assumes "appetible x \<and> appetible y"
    "choiceDisorder x < choiceDisorder y"
    "\<forall> a b. choiceDisorder a < choiceDisorder b \<longrightarrow> aversion a < aversion b"
  shows "(appetible x \<and> appetible y) \<and> aversion x \<noteq> aversion y"
  using assms by (metis less_irrefl)

lemma mutually_incomparable_genera_would_preclude_ranking_two_faults_if_their_immediate_genera_exhausted_all_possible_measures:
  fixes x y :: "'a"
    and genus :: "'a \<Rightarrow> 'g"
    and comparable :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "genus x \<noteq> genus y"
    "\<forall> a b. comparable a b \<longrightarrow> genus a = genus b"
  shows "\<not> comparable x y"
  using assms by blast

lemma different_immediate_ends_can_be_compared_under_the_one_ultimate_end_to_which_each_is_ordered:
  fixes x y :: "'a"
    and last :: "'g"
    and proximate :: "'a \<Rightarrow> 'g"
    and ordered :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and comparable :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "proximate x \<noteq> proximate y"
    "\<forall> a. ordered (proximate a) last"
    "\<forall> g h. ordered g last \<longrightarrow> ordered h last \<longrightarrow> comparable g h"
  shows "proximate x \<noteq> proximate y \<and> comparable (proximate x) (proximate y)"
  using assms by blast

lemma the_specific_difference_between_an_offense_against_life_and_theft_demonstrates_an_object_based_difference_in_gravity:
  fixes injury theft :: "'a"
    and objectOf :: "'a \<Rightarrow> 'o"
    and gravity :: "'o \<Rightarrow> nat"
  assumes "gravity (objectOf theft) < gravity (objectOf injury)"
  shows "objectOf theft \<noteq> objectOf injury \<and> \<not> (\<forall> x y. gravity (objectOf x) = gravity (objectOf y))"
  using assms by (metis less_irrefl)

lemma goods_of_possession_life_and_worship_give_an_ordered_three_term_comparison_of_faults_when_the_object_alone_is_considered:
  fixes theft injury unbelief :: "'a"
    and harms :: "'a \<Rightarrow> 'g"
    and higher :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "higher (harms injury) (harms theft)"
    "higher (harms unbelief) (harms injury)"
    "\<forall> x y. higher (harms x) (harms y) \<longrightarrow> graver x y"
    "\<forall> x y z. graver x y \<longrightarrow> graver y z \<longrightarrow> graver x z"
  shows "graver injury theft \<and> graver unbelief injury \<and> graver unbelief theft"
proof -
  note first = the_goods_harmed_supply_a_primary_comparison[where harms=harms and morePrincipal=higher and graver=graver and bodilyInjury=injury and theft=theft, OF assms(1,3)]
  have second: "graver unbelief injury" using assms(2,3) by blast
  from first second assms(4) show ?thesis by blast
qed

lemma abundant_justice_restrains_anger_as_well_as_the_graver_external_act_against_which_a_lesser_measure_of_justice_guards:
  fixes abundant lesser :: "'v"
    and anger graveAct :: "'a"
    and restrains :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
    and higher :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and worse :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "higher abundant lesser"
    "restrains abundant anger \<and> restrains lesser graveAct"
    "worse graveAct anger"
    "\<forall> x y. worse x y \<longrightarrow> \<not> worse y x"
  shows "\<not> (\<forall> v w x y. higher v w \<longrightarrow> restrains v x \<longrightarrow> restrains w y \<longrightarrow> worse x y)"
  using assms by blast

lemma what_abundant_justice_prevents_can_include_a_lesser_fault_leading_to_its_principal_contrary:
  fixes justice :: "'v"
    and anger graveAct :: "'a"
    and checks :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
    and leadsTo :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and forestalls :: "'v \<Rightarrow> bool"
  assumes "forestalls justice"
    "leadsTo anger graveAct"
    "\<forall> w x y. forestalls w \<longrightarrow> leadsTo x y \<longrightarrow> checks w x"
    "anger \<noteq> graveAct"
  shows "checks justice anger \<and> anger \<noteq> graveAct"
proof -
  note r = a_greater_virtue_can_exclude_a_lesser_fault[where checks=checks and leadsTo=leadsTo and forestalls=forestalls and v=justice and firstFault=anger and contrary=graveAct, OF assms(1-3)]
  from r assms(4) show ?thesis by (rule conjI)
qed

lemma a_premise_about_lesser_blame_for_failing_a_harder_good_grades_the_failure_under_that_description:
  fixes hard easy :: "'a"
    and difficulty blameForFailure :: "'a \<Rightarrow> nat"
  assumes "difficulty easy < difficulty hard"
    "\<forall> a b. difficulty a < difficulty b \<longrightarrow> blameForFailure b < blameForFailure a"
  shows "blameForFailure hard < blameForFailure easy"
  using assms by blast

lemma failure_to_do_a_difficult_good_and_deliberate_pursuit_of_a_difficult_evil_show_different_dispositions:
  fixes omitted sought :: "'a"
    and difficultyOvercomesAgent agentOvercomesDifficulty deliberate :: "'a \<Rightarrow> bool"
  assumes "difficultyOvercomesAgent omitted \<and> agentOvercomesDifficulty sought"
    "\<forall> a. agentOvercomesDifficulty a \<longrightarrow> deliberate a"
    "\<forall> a. difficultyOvercomesAgent a \<longrightarrow> \<not> agentOvercomesDifficulty a"
  shows "(difficultyOvercomesAgent omitted \<and> deliberate sought) \<and> omitted \<noteq> sought"
  using assms by metis

lemma comparing_every_hatred_with_unbelief_would_require_every_hatred_to_be_the_direct_contrary_of_charity:
  fixes charity faith :: "'v"
    and ordinaryHatred unbelief :: "'a"
    and worth :: "'v \<Rightarrow> nat"
    and blame :: "'a \<Rightarrow> nat"
    and opposed :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "worth faith < worth charity"
    "opposed faith unbelief \<and> opposed charity ordinaryHatred"
    "blame ordinaryHatred < blame unbelief"
  shows "\<not> (\<forall> v w x y. worth v < worth w \<longrightarrow> opposed v x \<longrightarrow> opposed w y \<longrightarrow> blame x < blame y)"
  using assms by (metis less_asym)

lemma hatred_directed_to_something_other_than_god_is_not_directly_opposed_to_charity_simply_by_being_hatred:
  fixes ordinary hatredOfGod :: "'a"
    and god :: "'o"
    and objectOf :: "'a \<Rightarrow> 'o"
    and direct :: "'a \<Rightarrow> bool"
  assumes "objectOf ordinary \<noteq> god \<and> objectOf hatredOfGod = god"
    "\<forall> a. direct a \<longrightarrow> objectOf a = god"
    "direct hatredOfGod"
  shows "(direct hatredOfGod \<and> \<not> direct ordinary) \<and> hatredOfGod \<noteq> ordinary"
  using assms by metis

lemma the_aristotelian_extremes_principle_places_the_direct_contrary_of_the_higher_good_at_the_lower_moral_extreme:
  fixes foremost :: "'v"
    and contrary :: "'v \<Rightarrow> 'a"
    and best :: "'v \<Rightarrow> bool"
    and worst :: "'a \<Rightarrow> bool"
  assumes "best foremost"
    "\<forall> v. best v \<longrightarrow> worst (contrary v)"
  shows "\<exists> a. a = contrary foremost \<and> worst a"
  using assms by blast

lemma a_common_measure_of_objects_preserves_the_rank_of_direct_opposites_even_when_the_greater_virtue_also_prevents_a_lesser_act:
  fixes greater lesser :: "'v"
    and grave light :: "'a"
    and virtueObject :: "'v \<Rightarrow> 'g"
    and faultObject :: "'a \<Rightarrow> 'g"
    and worth :: "'g \<Rightarrow> nat"
    and prevents :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "virtueObject greater = faultObject grave \<and> virtueObject lesser = faultObject light"
    "worth (virtueObject lesser) < worth (virtueObject greater)"
    "prevents greater light"
  shows "(worth (faultObject light) < worth (faultObject grave) \<and> prevents greater light) \<and> faultObject light \<noteq> faultObject grave"
  using assms by (metis less_irrefl)

end
