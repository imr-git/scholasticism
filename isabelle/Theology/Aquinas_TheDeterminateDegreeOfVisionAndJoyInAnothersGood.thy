theory Aquinas_TheDeterminateDegreeOfVisionAndJoyInAnothersGood
  imports Aquinas_VisionOfGoodnessChoiceAmongMeansAndTheFreedomOfTheBlessed Passions_In_Christ
begin

lemma the_presence_of_perfect_charity_would_increase_the_essential_reward_only_if_its_exercise_still_counted_as_new_merit:
  fixes angel :: "'person"
    and fullCharity newMerit higherReward :: "'person \<Rightarrow> bool"
  assumes "fullCharity angel"
    "\<forall> x. fullCharity x \<longrightarrow> newMerit x"
    "\<forall> x. newMerit x \<longrightarrow> higherReward x"
  shows "newMerit angel \<and> higherReward angel"
  using assms by blast

lemma useful_angelic_service_further_increases_essential_beatitude_only_if_every_benefit_to_the_minister_is_a_new_essential_reward:
  fixes angel heir :: "'person"
    and serves :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and benefits increases :: "'person \<Rightarrow> bool"
  assumes "serves angel heir"
    "\<forall> x y. serves x y \<longrightarrow> benefits x"
    "\<forall> x. benefits x \<longrightarrow> increases x"
  shows "benefits angel \<and> increases angel"
  using assms by blast

lemma a_grade_below_another_grade_yields_further_progress_only_if_every_difference_from_the_absolute_maximum_is_a_defect:
  fixes angel :: "'person"
    and lessThanMaximum canAdvance defective :: "'person \<Rightarrow> bool"
  assumes "lessThanMaximum angel"
    "\<not> defective angel"
    "\<forall> x. lessThanMaximum x \<longrightarrow> \<not> canAdvance x \<longrightarrow> defective x"
  shows "canAdvance angel"
  using assms by blast

lemma merit_as_a_way_to_an_unpossessed_end_excludes_further_progress_in_that_end_for_one_wholly_at_the_terminus:
  fixes angel :: "'person"
    and glory :: "'kind"
    and merits progresses onWay whollyAtEnd :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "whollyAtEnd angel glory"
    "\<forall> x g. whollyAtEnd x g \<longrightarrow> \<not> onWay x g"
    "\<forall> x g. merits x g \<longrightarrow> onWay x g"
    "\<forall> x g. progresses x g \<longrightarrow> onWay x g"
  shows "\<not> merits angel glory \<and> \<not> progresses angel glory"
  using assms by blast

lemma one_supreme_truth_can_be_seen_by_two_angels_in_distinct_modes_so_that_the_determinate_term_concerns_the_grade_of_seeing:
  fixes first second :: "'person"
    and god :: "'kind"
    and objectOf :: "'person \<Rightarrow> 'kind"
    and clarity :: "'person \<Rightarrow> nat"
  assumes "\<forall> p. objectOf p = god"
    "clarity first < clarity second"
  shows "(objectOf first = objectOf second \<and> clarity first \<noteq> clarity second) \<and> \<not> (\<forall> p q. objectOf p = objectOf q \<longrightarrow> clarity p = clarity q)"
  using lombards_one_denarius_distinguishes_the_common_object_from_its_clarity_for_johns_two_seers[where first=first and second=second and god=god and objectOf=objectOf and clarity=clarity, OF assms] assms(2) by auto

lemma an_unbounded_family_of_finite_grades_can_have_a_determinate_attained_grade_for_a_particular_seer:
  fixes angel :: "'person"
    and reached assigned :: "'person \<Rightarrow> nat"
  assumes "reached angel = assigned angel"
  shows "(\<forall> n. (\<exists> m. reached angel + n < m \<and> m = reached angel + n + 1)) \<and> reached angel = assigned angel \<and> \<not> assigned angel < reached angel"
  using assms by auto

lemma reaching_the_assigned_grade_excludes_a_higher_terminal_grade_for_that_subject_without_excluding_higher_grades_for_others:
  fixes angel other :: "'person"
    and reached assigned :: "'person \<Rightarrow> nat"
    and advances :: "'person \<Rightarrow> bool"
  assumes "reached angel = assigned angel"
    "advances angel \<longrightarrow> (\<exists> g. reached angel < g \<and> g = assigned angel)"
    "assigned angel < assigned other"
  shows "\<not> advances angel \<and> (assigned angel < assigned other \<and> angel \<noteq> other)"
  proof -
    have s: "\<forall>g. assigned angel < g \<longrightarrow> \<not> g = assigned angel" by auto
    have f: "\<not> advances angel" using attained_grade_is_the_determinate_end[where a=angel and granted=assigned and reached=reached and higher="\<lambda>x y. y < x" and canAdvance=advances, OF assms(1) s assms(2)] .
    show ?thesis using f assms(3) by auto
  qed

lemma the_same_practice_can_acquire_a_habit_on_the_way_and_express_it_with_delight_after_attainment_without_acquiring_it_again:
  fixes learning accomplished :: "'kind"
    and active hasHabit acquires enjoys :: "'kind \<Rightarrow> bool"
  assumes "active learning \<and> acquires learning"
    "active accomplished \<and> hasHabit accomplished \<and> enjoys accomplished"
    "\<forall> t. hasHabit t \<longrightarrow> \<not> acquires t"
  shows "(acquires learning \<and> enjoys accomplished) \<and> \<not> (\<forall> t. active t \<longrightarrow> acquires t)"
  using assms by blast

lemma service_can_be_useful_as_a_component_of_an_already_possessed_perfection_without_being_a_means_to_a_further_grade:
  fixes wall service :: "'kind"
    and partOfWhole useful earnsMore :: "'kind \<Rightarrow> bool"
  assumes "partOfWhole wall \<and> partOfWhole service"
    "\<forall> a. partOfWhole a \<longrightarrow> useful a"
    "\<not> earnsMore service"
  shows "(useful wall \<and> useful service) \<and> \<not> (\<forall> a. useful a \<longrightarrow> earnsMore a)"
  using assms by blast

lemma joy_over_a_repentant_person_can_increase_while_the_angels_assigned_clarity_of_vision_stays_fixed:
  fixes before after :: "'kind"
    and clarity joy :: "'kind \<Rightarrow> nat"
  assumes "clarity before = clarity after"
    "joy before < joy after"
  shows "before \<noteq> after \<and> \<not> (\<forall> s t. joy s < joy t \<longrightarrow> clarity s < clarity t)"
  using assms by (metis less_irrefl)

lemma the_summa_can_retain_an_increase_of_incidental_joy_while_declining_to_call_it_merit_in_an_angel_already_at_its_end:
  fixes ministry :: "'person"
    and essential addedJoy :: "'kind"
    and possessedBefore master early acquired matureMerit :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "possessedBefore ministry essential"
    "master ministry essential"
    "\<forall> x g. possessedBefore x g \<longrightarrow> g = essential \<longrightarrow> \<not> early x g"
    "early ministry addedJoy"
    "acquired ministry addedJoy \<and> \<not> matureMerit ministry addedJoy"
  shows "(master ministry essential \<and> \<not> early ministry essential) \<and> (addedJoy \<noteq> essential \<and> early ministry addedJoy) \<and> (acquired ministry addedJoy \<and> \<not> matureMerit ministry addedJoy)"
  using the_soldiers_later_service_and_the_angels_later_joy_give_different_objects_to_the_two_accounts_of_reward[where ministry=ministry and essential=essential and addedJoy=addedJoy and possessedBefore=possessedBefore and earnedInPreferred=master and earnedInCommentary=early, OF assms(1,2,3,4)] assms(4,5) by blast

lemma christs_possession_of_fruition_and_expectation_of_bodily_glory_provide_the_two_distinct_respects_required_for_the_exception:
  fixes vision bodilyGlory :: "'kind"
    and enjoys possesses tends :: "'kind \<Rightarrow> bool"
  assumes "enjoys vision"
    "\<forall> g. enjoys g \<longrightarrow> possesses g"
    "tends bodilyGlory"
    "\<forall> g. tends g \<longrightarrow> \<not> possesses g"
  shows "(possesses vision \<and> \<not> possesses bodilyGlory) \<and> (tends bodilyGlory \<and> vision \<noteq> bodilyGlory)"
  proof -
    have p: "\<And>g. enjoys g \<Longrightarrow> possesses g" using assms(2) by blast
    have future: "\<And>g. tends g \<Longrightarrow> \<not> possesses g" using assms(4) by blast
    have s: "possesses vision \<and> tends bodilyGlory \<and> vision \<noteq> bodilyGlory" using attained_vision_and_bodily_glory_still_to_come[where vision=vision and glory=bodilyGlory and enjoys=enjoys and possesses=possesses and tends=tends, OF assms(1) p assms(3) future] .
    show ?thesis using s future by blast
  qed

end
