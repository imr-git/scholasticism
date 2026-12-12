theory Aquinas_TwoReadingsOfTheGardenBlessingAndTheRuleOfBodilyPleasure
  imports Aquinas_TheGoodOfMorePersonsAndThePeacefulSharingOfGoods Lombard_Growth_And_Temptation_Arguments
begin

lemma angelic_likeness_of_the_mind_in_the_garden_would_exclude_marriage_only_if_every_such_likeness_extended_to_the_body:
  fixes garden risen :: "'state"
    and spiritualMind spiritualBody marriage :: "'state \<Rightarrow> bool"
  assumes "spiritualMind garden \<and> spiritualMind risen"
    "\<not> spiritualBody garden \<and> spiritualBody risen"
    "\<forall> s. spiritualBody s \<longrightarrow> \<not> marriage s"
  shows "\<not> marriage risen \<and> garden \<noteq> risen \<and> \<not> (\<forall> s. spiritualMind s \<longrightarrow> spiritualBody s)"
  using assms by blast

lemma nonexercise_of_a_mature_power_before_expulsion_excludes_its_exercise_but_does_not_establish_incapacity:
  fixes garden :: "'course"
    and capable used expelled waits :: "'course \<Rightarrow> bool"
  assumes "capable garden"
    "expelled garden \<or> waits garden"
    "\<forall> c. expelled c \<longrightarrow> \<not> used c"
    "\<forall> c. waits c \<longrightarrow> \<not> used c"
  shows "\<not> used garden \<and> \<not> (\<forall> c. capable c \<longrightarrow> used c)"
  using the_unused_power_to_generate_is_compatible_with_either_reason_for_delay[where garden=garden and capable=capable and used=used and expelled=expelled and waits=waits, OF assms] by blast

lemma the_psalms_comparison_to_unreasoning_animals_does_not_by_itself_forbid_every_act_that_humans_and_animals_share:
  fixes deed :: "'act"
    and shared ruled brutish :: "'act \<Rightarrow> bool"
  assumes "shared deed"
    "ruled deed"
    "\<forall> x. brutish x \<longrightarrow> \<not> ruled x"
  shows "(shared deed \<and> \<not> brutish deed) \<and> \<not> (\<forall> x. shared x \<longrightarrow> brutish x)"
  using assms by blast

lemma a_prohibition_of_injury_excludes_every_generative_act_only_under_a_further_universal_that_each_such_act_injures:
  fixes occurs generative injures :: "'act \<Rightarrow> bool"
  assumes "\<forall> x. occurs x \<longrightarrow> \<not> injures x"
  shows "(\<forall> x. generative x \<longrightarrow> injures x) \<longrightarrow> \<not> (\<exists> x. occurs x \<and> generative x)"
  using assms by blast

lemma the_creation_of_a_capacity_for_an_end_requires_an_innocent_use_only_if_its_natural_purpose_is_assigned_to_that_condition:
  fixes original :: "'state"
    and differentiated assigned fruitless union :: "'state \<Rightarrow> bool"
  assumes "differentiated original"
    "assigned original"
    "\<forall> s. differentiated s \<longrightarrow> assigned s \<longrightarrow> \<not> union s \<longrightarrow> fruitless s"
    "\<not> fruitless original"
  shows "union original \<and> \<not> fruitless original"
  using assms by blast

lemma the_help_mentioned_in_genesis_can_name_a_shared_task_without_implying_that_one_partner_has_no_other_operation:
  fixes man woman :: "'person"
    and generation understanding :: "'task"
    and contributes :: "'person \<Rightarrow> 'task \<Rightarrow> bool"
    and shared :: "'task \<Rightarrow> bool"
  assumes "contributes man generation"
    "contributes woman generation"
    "man \<noteq> woman"
    "\<forall> t x y. contributes x t \<longrightarrow> contributes y t \<longrightarrow> x \<noteq> y \<longrightarrow> shared t"
    "contributes woman understanding"
    "understanding \<noteq> generation"
  shows "shared generation \<and> \<not> (\<forall> t. contributes woman t \<longrightarrow> t = generation)"
  using two_distinct_contributors_to_generation_can_share_that_task_while_each_still_has_an_operation_outside_it[where man=man and woman=woman and generation=generation and understanding=understanding and contributes=contributes and shared=shared, OF assms] by blast

lemma gregorys_many_angels_and_aquinass_garden_couple_agree_on_possible_increase_and_disagree_on_its_means:
  fixes gregory aquinas :: "'reading"
    and increases maritalMeans alternateMeans :: "'reading \<Rightarrow> bool"
  assumes "alternateMeans gregory \<and> \<not> maritalMeans gregory"
    "maritalMeans aquinas"
    "\<forall> r. alternateMeans r \<longrightarrow> increases r"
    "\<forall> r. maritalMeans r \<longrightarrow> increases r"
  shows "(increases gregory \<and> increases aquinas) \<and> gregory \<noteq> aquinas \<and> \<not> (\<forall> r. increases r \<longrightarrow> maritalMeans r)"
  using assms by blast

lemma the_power_of_generation_already_present_in_the_body_can_be_exercised_without_the_disorder_that_follows_sin:
  fixes garden :: "'course"
    and generation ordered disordered stain :: "'course \<Rightarrow> bool"
  assumes "generation garden \<and> ordered garden"
    "\<forall> c. ordered c \<longrightarrow> \<not> disordered c"
    "\<forall> c. stain c \<longrightarrow> disordered c"
  shows "(generation garden \<and> \<not> stain garden) \<and> \<not> (\<forall> c. generation c \<longrightarrow> disordered c)"
  using the_objection_to_innocent_generation_requires_that_disorder_accompany_every_possible_exercise_of_the_power[where garden=garden and generation=generation and ordered=ordered and disordered=disordered and stain=stain, OF assms] by blast

lemma a_likeness_shared_by_two_states_in_mind_does_not_carry_over_their_different_bodily_conditions:
  fixes garden risen :: "'state"
    and spiritualMind spiritualBody marriage :: "'state \<Rightarrow> bool"
  assumes "spiritualMind garden \<and> spiritualMind risen"
    "\<not> spiritualBody garden \<and> spiritualBody risen"
    "\<forall> s. spiritualBody s \<longrightarrow> \<not> marriage s"
  shows "(spiritualMind garden \<and> \<not> spiritualBody garden) \<and> \<not> marriage risen \<and> garden \<noteq> risen"
  using angelic_likeness_of_the_mind_in_the_garden_would_exclude_marriage_only_if_every_such_likeness_extended_to_the_body[where garden=garden and risen=risen and spiritualMind=spiritualMind and spiritualBody=spiritualBody and marriage=marriage, OF assms] assms by blast

lemma the_general_blessing_does_not_settle_the_time_of_its_first_exercise:
  fixes garden :: "'course"
    and called capable used expelled waits :: "'course \<Rightarrow> bool"
  assumes "called garden \<and> capable garden"
    "expelled garden \<or> waits garden"
    "\<forall> c. expelled c \<longrightarrow> \<not> used c"
    "\<forall> c. waits c \<longrightarrow> \<not> used c"
  shows "(called garden \<and> \<not> used garden) \<and> \<not> (\<forall> c. called c \<longrightarrow> used c)"
  using nonexercise_of_a_mature_power_before_expulsion_excludes_its_exercise_but_does_not_establish_incapacity[where garden=garden and capable=capable and used=used and expelled=expelled and waits=waits] assms by blast

lemma equal_sensory_pleasure_in_a_moderate_and_a_gluttonous_eater_refutes_measuring_disorder_by_its_intensity_alone:
  fixes moderate glutton :: "'person"
    and intensity :: "'person \<Rightarrow> nat"
    and regulated excessive :: "'person \<Rightarrow> bool"
  assumes "intensity moderate = intensity glutton"
    "regulated moderate \<and> excessive glutton"
    "\<forall> x. regulated x \<longrightarrow> \<not> excessive x"
  shows "(\<not> excessive moderate \<and> excessive glutton) \<and> \<not> (\<forall> x y. intensity x = intensity y \<longrightarrow> (excessive x \<longleftrightarrow> excessive y))"
  using assms by blast

lemma an_observed_passage_compatible_with_integrity_excludes_an_unqualified_impossibility_claim_without_establishing_an_unobserved_history:
  fixes known proposed :: "'event"
    and passage intact possible happened :: "'event \<Rightarrow> bool"
  assumes "passage known \<and> intact known"
    "passage known \<longrightarrow> intact known \<longrightarrow> possible proposed"
    "\<not> happened proposed"
  shows "\<not> (\<forall> e. passage e \<longrightarrow> \<not> intact e) \<and> (possible proposed \<and> \<not> happened proposed)"
  using assms by blast

end
