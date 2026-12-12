theory The_Order_Of_Proclamation_And_The_Ground_Of_Offense
  imports Truth_Stewardship_And_Occasions_Of_Harm_Disputed Aquinas_TertiaTeachingAndSigns The_Fast_And_The_Order_Of_The_Evangelists
begin

lemma isaiahs_universal_horizon_demands_personal_preaching_to_each_people_only_if_mediated_instruction_is_excluded:
  fixes nations :: "'g"
    and receivesLight directlyTaught :: "'g \<Rightarrow> bool"
  assumes "receivesLight nations"
    "\<forall> g. receivesLight g \<longrightarrow> directlyTaught g"
  shows "directlyTaught nations"
  using assms by blast

lemma a_figure_promised_as_light_to_the_nations_can_teach_them_by_sending_disciples:
  fixes christ disciple :: "'p"
    and nations :: "'g"
    and sends :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and addresses teachesThrough :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "sends christ disciple"
    "addresses disciple nations"
    "\<forall> p q g. sends p q \<longrightarrow> addresses q g \<longrightarrow> teachesThrough p g"
    "\<not> addresses christ nations"
  shows "(teachesThrough christ nations \<and> \<not> addresses christ nations) \<and> \<not> (\<forall> p g. teachesThrough p g \<longrightarrow> addresses p g)"
  using assms by blast

lemma pauls_preference_for_an_unreached_field_yields_a_rule_for_every_teacher_only_by_universalizing_his_commission:
  fixes paul christ :: "'p"
    and worksAmongUnreached :: "'p \<Rightarrow> bool"
  assumes "worksAmongUnreached paul"
    "\<forall> p q. worksAmongUnreached p \<longrightarrow> worksAmongUnreached q"
  shows "worksAmongUnreached christ"
  using assms by blast

lemma effective_teaching_by_commissioned_disciples_can_display_the_senders_power_even_to_people_previously_unreached:
  fixes christ disciple :: "'p"
    and nations :: "'g"
    and empowers :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and instructs workManifest :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and previouslyUnreached :: "'g \<Rightarrow> bool"
  assumes "empowers christ disciple"
    "instructs disciple nations"
    "previouslyUnreached nations"
    "\<forall> s p g. empowers s p \<longrightarrow> instructs p g \<longrightarrow> workManifest s g"
  shows "\<exists> g. previouslyUnreached g \<and> workManifest christ g"
  using assms by blast

lemma encounters_with_particular_outsiders_prove_an_instance_of_instruction_without_proving_an_indiscriminate_initial_commission:
  fixes woman other :: "'p"
    and instructed outsider :: "'p \<Rightarrow> bool"
  assumes "outsider woman \<and> instructed woman"
    "outsider other \<and> \<not> instructed other"
  shows "(\<exists> p. outsider p \<and> instructed p) \<and> \<not> (\<forall> p. outsider p \<longrightarrow> instructed p)"
  using assms by blast

lemma particular_admission_can_keep_hope_open_without_cancelling_an_initial_priority_of_mission:
  fixes israel nations :: "'g"
    and woman :: "'p"
    and first later :: "'g \<Rightarrow> bool"
    and admitted :: "'p \<Rightarrow> bool"
  assumes "first israel"
    "later nations"
    "\<not> first nations"
    "admitted woman"
  shows "((\<exists> g. first g) \<and> (\<exists> g. later g \<and> \<not> first g)) \<and> (\<exists> p. admitted p)"
proof -
  have phases: "(\<exists> g. first g) \<and> (\<exists> g. later g \<and> \<not> first g)" by (rule priority_in_the_proclamation_is_compatible_with_a_later_universal_mission[where israel=israel and nations=nations and preachedToInitially=first and preachedToLater=later, OF assms(1-3)])
  with assms(4) show ?thesis by blast
qed

lemma matthews_initial_restriction_and_pauls_principle_of_sending_bound_the_initial_public_commission:
  fixes nations :: "'g"
    and sent initiallyCommissioned :: "'g \<Rightarrow> bool"
  assumes "\<not> sent nations"
    "\<forall> g. initiallyCommissioned g \<longrightarrow> sent g"
  shows "\<not> initiallyCommissioned nations"
  using assms by blast

lemma a_general_duty_to_avoid_offense_would_exclude_teaching_that_provokes_it_if_every_hostile_reaction_were_an_offense_given:
  fixes teaching :: "'a"
    and reaction wrongful suitable :: "'a \<Rightarrow> bool"
  assumes "reaction teaching"
    "\<forall> a. reaction a \<longrightarrow> wrongful a"
    "\<forall> a. suitable a \<longrightarrow> \<not> wrongful a"
  shows "\<not> suitable teaching"
  using assms by blast

lemma gregorys_condition_on_preserving_truth_excludes_a_duty_to_avoid_every_offense_taken:
  fixes withdrawal :: "'a"
    and abandonsTruth preventsOffense mayChoose :: "'a \<Rightarrow> bool"
  assumes "abandonsTruth withdrawal"
    "preventsOffense withdrawal"
    "\<forall> a. abandonsTruth a \<longrightarrow> \<not> mayChoose a"
  shows "(preventsOffense withdrawal \<and> \<not> mayChoose withdrawal) \<and> \<not> (\<forall> a. preventsOffense a \<longrightarrow> mayChoose a)"
proof -
  have exception: "preventsOffense withdrawal \<and> \<not> mayChoose withdrawal" by (rule gregorys_rule_preserves_truth_even_where_a_hearer_takes_offense_at_it[where requiresFalsehood=abandonsTruth and wouldRemoveOffense=preventsOffense and mayChoose=mayChoose and withdrawal=withdrawal, OF assms(1-3)])
  then show ?thesis by blast
qed

lemma opposition_by_some_hearers_defeats_the_whole_work_only_if_their_reaction_fixes_its_effect_for_everyone:
  fixes disputant learner :: "'p"
    and opposes benefits :: "'p \<Rightarrow> bool"
  assumes "opposes disputant"
    "\<forall> p q. opposes p \<longrightarrow> \<not> benefits q"
  shows "\<not> benefits learner"
  using assms by blast

lemma public_correction_can_reduce_the_influence_of_particular_opponents_on_other_hearers:
  fixes opponent hearer :: "'p"
    and objects recognizesFault lessDiverted :: "'p \<Rightarrow> bool"
  assumes "objects opponent"
    "recognizesFault hearer"
    "\<forall> p. recognizesFault p \<longrightarrow> lessDiverted p"
  shows "(objects opponent \<and> lessDiverted hearer) \<and> \<not> (\<forall> p q. objects p \<longrightarrow> \<not> lessDiverted q)"
  using assms by blast

lemma applying_pauls_advice_to_every_elder_without_qualification_would_preclude_a_strong_public_correction:
  fixes elder :: "'p"
    and senior mayRebuke :: "'p \<Rightarrow> bool"
  assumes "senior elder"
    "\<forall> p. senior p \<longrightarrow> \<not> mayRebuke p"
  shows "\<not> mayRebuke elder"
  using assms by blast

lemma office_and_age_alone_do_not_establish_the_moral_seniority_invoked_in_the_ordinary_rule_of_address:
  fixes elder :: "'p"
    and senior abusesOffice publicFault correct :: "'p \<Rightarrow> bool"
  assumes "senior elder"
    "abusesOffice elder \<and> publicFault elder"
    "\<forall> p. abusesOffice p \<longrightarrow> publicFault p \<longrightarrow> correct p"
  shows "(senior elder \<and> correct elder) \<and> \<not> (\<forall> p. senior p \<longrightarrow> \<not> correct p)"
  using assms by blast

lemma the_prophetic_stumbling_stone_reading_allows_a_negative_reception_of_the_same_one_announced:
  fixes christ :: "'p"
    and foretold occasionOfStumbling :: "'p \<Rightarrow> bool"
  assumes "foretold christ \<and> occasionOfStumbling christ"
  shows "(\<exists> p. foretold p \<and> occasionOfStumbling p) \<and> \<not> (\<forall> p. foretold p \<longrightarrow> \<not> occasionOfStumbling p)"
  using assms by blast

end
