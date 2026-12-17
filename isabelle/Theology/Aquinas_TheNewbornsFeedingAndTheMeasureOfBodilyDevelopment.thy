theory Aquinas_TheNewbornsFeedingAndTheMeasureOfBodilyDevelopment
  imports Aquinas_TwoReadingsOfTheGardenBlessingAndTheRuleOfBodilyPleasure
begin

lemma a_fit_between_present_mental_and_bodily_weakness_does_not_alone_license_the_converse_in_the_innocent_state:
  fixes present innocent :: "'state"
    and mentallyWeak lacksAdultStrength :: "'state \<Rightarrow> bool"
  assumes "mentallyWeak present \<and> lacksAdultStrength present"
    "\<not> mentallyWeak innocent \<and> lacksAdultStrength innocent"
  shows "(mentallyWeak present \<and> lacksAdultStrength present) \<and> \<not> (\<forall> s. lacksAdultStrength s \<longrightarrow> mentallyWeak s)"
  using assms by blast

lemma smallness_can_coexist_with_immediate_walking_in_some_animals_while_a_higher_rank_does_not_preserve_that_timetable:
  fixes young higher :: "'animal"
    and small walks :: "'animal \<Rightarrow> bool"
    and rank :: "'animal \<Rightarrow> nat"
  assumes "small young"
    "walks young"
    "rank young < rank higher"
    "\<not> walks higher"
  shows "\<not> (\<forall> x. small x \<longrightarrow> \<not> walks x) \<and> \<not> (\<forall> x y. rank x < rank y \<longrightarrow> walks x \<longrightarrow> walks y)"
  using small_newborn_animals_with_immediate_use_of_limbs_defeat_an_inference_from_size_alone[where young=young and small=small and walksAtBirth=walks, OF assms(1,2)] assms by blast

lemma the_absence_of_distress_would_require_access_to_every_act_only_if_every_unavailable_act_were_actually_desired:
  fixes later :: "'act"
    and desired available :: "'act \<Rightarrow> bool"
  assumes "\<forall> x. desired x \<longrightarrow> available x"
    "\<not> available later"
  shows "\<not> desired later \<and> \<not> (\<forall> x. available x)"
  using assms by blast

lemma the_absence_of_decline_from_adult_strength_leaves_open_an_initial_increase_toward_it:
  fixes infant mature later :: "nat"
  assumes "infant < mature"
    "later = mature"
  shows "infant < later \<and> \<not> (later < mature)"
  using assms by arith

lemma a_generated_child_can_begin_with_less_power_than_it_will_have_at_its_perfection:
  fixes birth maturity :: "'stage"
    and strength :: "'stage \<Rightarrow> nat"
  assumes "strength birth < strength maturity"
  shows "birth \<noteq> maturity \<and> \<not> (strength maturity \<le> strength birth)"
  using assms by auto

lemma bodily_obedience_yields_the_movements_due_to_infant_life_without_yielding_the_movements_of_every_age:
  fixes feeding adultTask :: "'act"
    and fitting ordered feasible :: "'act \<Rightarrow> bool"
  assumes "fitting feeding"
    "\<forall> x. fitting x \<longrightarrow> ordered x"
    "\<forall> x. ordered x \<longrightarrow> feasible x"
    "\<not> feasible adultTask"
  shows "(feasible feeding \<and> \<not> feasible adultTask) \<and> feeding \<noteq> adultTask \<and> \<not> (\<forall> x. feasible x)"
  using an_age_appropriate_action_can_be_available_to_a_newborn_without_unrestricted_use_of_its_limbs[where feeding=feeding and adultTask=adultTask and fitting=fitting and ordered=ordered and feasible=feasible, OF assms] by blast

lemma three_hypotheses_about_early_growth_remain_distinct_even_after_the_inference_from_smallness_to_universal_incapacity_has_failed:
  fixes rapid smallActive gradual :: "'course"
    and young :: "'animal"
    and small uses :: "'animal \<Rightarrow> bool"
    and adultSoon functionalSoon :: "'course \<Rightarrow> bool"
  assumes "small young"
    "uses young"
    "adultSoon rapid \<and> functionalSoon rapid"
    "\<not> adultSoon smallActive \<and> functionalSoon smallActive"
    "\<not> adultSoon gradual \<and> \<not> functionalSoon gradual"
  shows "(rapid \<noteq> smallActive \<and> smallActive \<noteq> gradual \<and> rapid \<noteq> gradual) \<and> \<not> (\<forall> x. small x \<longrightarrow> \<not> uses x)"
  using smallness_at_birth_does_not_choose_between_immediate_function_and_later_development[where rapid=rapid and smallActive=smallActive and gradual=gradual and young=young and small=small and uses=uses and adultSoon=adultSoon and functionalSoon=functionalSoon, OF assms] by blast

lemma the_infants_difficulty_with_feeding_falls_within_the_range_of_infant_acts_where_aquinas_places_augustines_comparison:
  fixes feeding adultTask :: "'act"
    and infantAct blocked :: "'act \<Rightarrow> bool"
  assumes "infantAct feeding \<and> blocked feeding"
    "\<not> infantAct adultTask \<and> blocked adultTask"
  shows "feeding \<noteq> adultTask \<and> \<not> (\<forall> t. blocked t \<longrightarrow> infantAct t) \<and> (\<exists> t. infantAct t \<and> blocked t)"
  using assms by blast

lemma the_power_needed_for_a_simple_animal_act_can_be_available_even_where_a_more_demanding_act_exceeds_the_same_power:
  fixes simple available advanced :: "nat"
  assumes "simple \<le> available"
    "available < advanced"
  shows "simple < advanced \<and> \<not> (advanced \<le> available)"
  using assms by arith

lemma if_an_innocent_child_desires_only_fitting_acts_and_the_body_obeys_then_no_desired_act_is_blocked:
  fixes fitting desires canDo :: "'act \<Rightarrow> bool"
    and later :: "'act"
  assumes "\<forall> x. desires x \<longrightarrow> fitting x"
    "\<forall> x. fitting x \<longrightarrow> canDo x"
    "\<not> canDo later"
  shows "(\<forall> x. desires x \<longrightarrow> canDo x) \<and> \<not> desires later \<and> \<not> (\<forall> x. canDo x)"
  using assms by blast

lemma a_limitation_following_generation_can_occur_in_the_absence_of_the_loss_that_would_follow_corruption:
  fixes first :: "'stage"
    and generated decays immature senile :: "'stage \<Rightarrow> bool"
  assumes "generated first \<and> \<not> decays first"
    "\<forall> s. generated s \<longrightarrow> immature s"
    "\<forall> s. senile s \<longrightarrow> decays s"
  shows "(immature first \<and> \<not> senile first) \<and> \<not> (\<forall> s. immature s \<longrightarrow> senile s)"
  using assms by blast

end
