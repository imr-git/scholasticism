theory Age_Exceptions_And_The_Two_Crossings
  imports The_Recipient_The_Sanctifier_And_The_Different_Rites
begin

lemma an_example_given_to_recipients_of_many_ages_would_require_the_same_age_only_if_every_detail_of_the_example_were_binding:
  fixes christ infant :: "'p"
    and age :: "'p \<Rightarrow> nat"
    and appropriate :: "'p \<Rightarrow> bool"
  assumes "age infant < age christ"
    "appropriate infant"
  shows "\<not> (\<forall> p. appropriate p \<longrightarrow> age p = age christ)"
  using assms by fastforce

lemma gregorys_distinction_between_christs_sinlessness_and_another_recipients_need_blocks_a_uniform_rule_of_deferral:
  fixes christ other :: "'p"
    and needsGrace delayRisk :: "'p \<Rightarrow> bool"
  assumes "\<not> needsGrace christ \<and> \<not> delayRisk christ"
    "needsGrace other"
    "\<forall> p. needsGrace p \<longrightarrow> delayRisk p"
  shows "(\<not> delayRisk christ \<and> delayRisk other) \<and> \<not> (\<forall> p. \<not> delayRisk p)"
  using assms by blast

lemma an_earlier_start_would_make_the_ministry_strictly_more_useful_if_its_benefit_were_strictly_increasing_with_duration:
  fixes early mature ending :: "nat"
    and benefit :: "nat \<Rightarrow> nat"
  assumes "early < mature"
    "mature \<le> ending"
    "\<forall> a b. a < b \<longrightarrow> benefit a < benefit b"
  shows "benefit (ending - mature) < benefit (ending - early)"
proof -
  from assms(1,2) have length: "ending - mature < ending - early" by arith
  from assms(3) length show ?thesis by blast
qed

lemma an_ordinary_interval_of_bodily_growth_can_itself_serve_the_evidence_for_true_humanity:
  fixes early mature :: "'t"
    and grows displaysHumanity publiclyTeaches :: "'t \<Rightarrow> bool"
  assumes "grows early \<and> \<not> publiclyTeaches early"
    "\<forall> t. grows t \<longrightarrow> displaysHumanity t"
    "publiclyTeaches mature"
  shows "(displaysHumanity early \<and> publiclyTeaches mature) \<and> \<not> (\<forall> t. displaysHumanity t \<longrightarrow> publiclyTeaches t)"
  using assms by blast

lemma an_exceptional_childhood_manifestation_in_daniel_would_impose_an_earlier_manifestation_on_christ_only_if_greater_wisdom_always_meant_earlier_public_display:
  fixes daniel christ :: "'p"
    and greaterWisdom :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and manifestWhenYoung :: "'p \<Rightarrow> bool"
  assumes "manifestWhenYoung daniel"
    "greaterWisdom christ daniel"
    "\<forall> a b. greaterWisdom a b \<longrightarrow> manifestWhenYoung b \<longrightarrow> manifestWhenYoung a"
  shows "manifestWhenYoung christ"
  using assms by blast

lemma an_exception_by_special_dispensation_does_not_make_early_teaching_the_unqualified_rule_for_all:
  fixes daniel ordinary :: "'p"
    and dispensed mayTeachEarly waits :: "'p \<Rightarrow> bool"
  assumes "dispensed daniel"
    "\<forall> p. dispensed p \<longrightarrow> mayTeachEarly p"
    "waits ordinary"
    "\<forall> p. waits p \<longrightarrow> \<not> mayTeachEarly p"
  shows "(\<exists> p. mayTeachEarly p) \<and> \<not> (\<forall> p. mayTeachEarly p)"
  using assms by blast

lemma priority_of_an_end_in_intention_or_its_lateness_in_execution_would_select_an_extreme_position_only_if_either_order_were_the_recipients_sequence:
  fixes intendedFirst executedLast firstRecipient lastRecipient :: "'n \<Rightarrow> bool"
    and christ :: "'n"
  assumes "intendedFirst christ \<and> executedLast christ"
    "\<forall> p. intendedFirst p \<longrightarrow> executedLast p \<longrightarrow> firstRecipient p \<or> lastRecipient p"
  shows "firstRecipient christ \<or> lastRecipient christ"
  using assms by blast

lemma having_both_prior_and_subsequent_recipients_excludes_being_either_first_or_last:
  fixes earlier christ later :: "'p"
    and time :: "'p \<Rightarrow> nat"
  assumes "time earlier < time christ"
    "time christ < time later"
  shows "\<not> (\<forall> p. time christ \<le> time p) \<and> \<not> (\<forall> p. time p \<le> time christ)"
  using assms by (metis not_less)

lemma luke_places_the_baptism_and_the_description_about_thirty_in_the_same_opening_of_the_ministry:
  fixes jesus :: "'p"
    and baptized aboutThirty begins :: "'p \<Rightarrow> bool"
  assumes "baptized jesus"
    "aboutThirty jesus \<and> begins jesus"
  shows "\<exists> p. baptized p \<and> aboutThirty p \<and> begins p"
  using assms by blast

lemma the_red_sea_figure_would_select_the_sea_exclusively_only_if_one_figural_feature_fixed_the_only_fitting_place:
  fixes sea jordan :: "'l"
    and figuresRemission fittingPlace :: "'l \<Rightarrow> bool"
  assumes "figuresRemission sea"
    "\<forall> p. fittingPlace p \<longrightarrow> p = sea"
    "jordan \<noteq> sea"
  shows "figuresRemission sea \<and> \<not> fittingPlace jordan"
  using assms by blast

lemma two_crossings_can_figure_two_effects_of_one_baptism_without_competing_over_an_identical_signification:
  fixes sea jordan :: "'l"
    and remission entry :: "'e"
    and figures :: "'l \<Rightarrow> 'e \<Rightarrow> bool"
    and preferred :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "figures sea remission"
    "figures jordan entry"
    "preferred entry remission"
    "\<forall> a b. preferred a b \<longrightarrow> \<not> preferred b a"
  shows "(figures sea remission \<and> figures jordan entry) \<and> entry \<noteq> remission"
  using assms by auto

lemma reading_jordans_name_as_descent_conflicts_with_ascent_only_if_the_name_and_the_effect_measure_the_same_transition:
  fixes act :: "'e"
    and descends ascends :: "'e \<Rightarrow> bool"
  assumes "descends act"
    "\<forall> e. descends e \<longrightarrow> \<not> ascends e"
  shows "\<not> ascends act"
  using assms by blast

lemma growth_in_grace_and_descent_in_humility_can_belong_to_a_single_person_in_different_respects:
  fixes person :: "'p"
    and humility graceGrowth :: "'p \<Rightarrow> bool"
  assumes "graceGrowth person"
    "\<forall> p. graceGrowth p \<longrightarrow> humility p"
  shows "(humility person \<and> graceGrowth person) \<and> \<not> (\<forall> p. humility p \<longrightarrow> \<not> graceGrowth p)"
  using assms by blast

lemma the_jordans_turning_back_would_imply_regression_in_the_baptized_only_if_the_same_direction_transferred_to_the_person:
  fixes river :: "'e"
    and recipient :: "'p"
    and movesBack :: "'e \<Rightarrow> bool"
    and regresses :: "'p \<Rightarrow> bool"
    and signifies :: "'e \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "movesBack river"
    "signifies river recipient"
    "\<forall> e p. movesBack e \<longrightarrow> signifies e p \<longrightarrow> regresses p"
  shows "regresses recipient"
  using assms by blast

lemma the_returning_waters_can_figure_the_turning_away_of_sins_while_the_person_continues_to_advance:
  fixes jordan :: "'e"
    and sinsTurnBack personAdvances personRegresses :: "'e \<Rightarrow> bool"
  assumes "sinsTurnBack jordan"
    "personAdvances jordan"
    "\<forall> e. personAdvances e \<longrightarrow> \<not> personRegresses e"
  shows "(sinsTurnBack jordan \<and> \<not> personRegresses jordan) \<and> \<not> (\<forall> e. sinsTurnBack e \<longrightarrow> personRegresses e)"
  using assms by blast

lemma mark_identifies_the_jordan_as_the_place_and_john_as_the_baptizer:
  fixes jesus john :: "'p"
    and jordan :: "'l"
    and baptizesAt :: "'p \<Rightarrow> 'p \<Rightarrow> 'l \<Rightarrow> bool"
  assumes "baptizesAt john jesus jordan"
  shows "(\<exists> p. baptizesAt p jesus jordan) \<and> (\<exists> place. baptizesAt john jesus place)"
  using assms by blast

end
