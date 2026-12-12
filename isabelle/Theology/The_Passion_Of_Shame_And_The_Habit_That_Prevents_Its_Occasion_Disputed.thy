theory The_Passion_Of_Shame_And_The_Habit_That_Prevents_Its_Occasion_Disputed
  imports Moral_Virtue_Passion Voluntariness_Of_Particular_Choices_And_The_Distinction_From_Public_Reproach_Disputed
begin

lemma the_rational_intermediate_entails_a_virtue_only_if_that_clause_of_the_definition_is_sufficient:
  fixes mean abiding virtue :: "'a \<Rightarrow> bool"
    and movement :: "'a"
  assumes "mean movement"
    "\<not> abiding movement"
    "\<forall> a. virtue a \<longrightarrow> abiding a"
  shows "\<not> (\<forall> a. mean a \<longrightarrow> virtue a)"
  using assms by blast

lemma excluding_every_connection_to_an_existing_virtue_would_turn_the_praiseworthiness_of_shame_into_an_argument_for_an_independent_virtue:
  fixes praised virtue connected :: "'a \<Rightarrow> bool"
    and shame :: "'a"
  assumes "praised shame"
    "\<forall> a. praised a \<longrightarrow> virtue a \<or> connected a"
    "\<not> connected shame"
  shows "virtue shame"
  using assms by blast

lemma ambroses_description_of_shame_as_cherishing_moral_beauty_requires_a_further_step_to_identify_it_as_a_virtue:
  fixes supportsBeauty possessesBeauty virtue :: "'a \<Rightarrow> bool"
    and shame :: "'a"
  assumes "supportsBeauty shame"
    "\<forall> a. supportsBeauty a \<longrightarrow> possessesBeauty a"
    "\<forall> a. possessesBeauty a \<longrightarrow> virtue a"
  shows "virtue shame"
  using assms by blast

lemma opposition_to_a_vice_establishes_virtue_only_if_the_specific_opposite_is_the_virtue_to_which_that_vice_is_contrary:
  fixes opposed :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and virtue :: "'a \<Rightarrow> bool"
    and vice shame :: "'a"
  assumes "opposed vice shame"
    "\<exists> v. opposed vice v \<and> virtue v"
    "\<forall> x y. opposed vice x \<longrightarrow> opposed vice y \<longrightarrow> x = y"
  shows "virtue shame"
  using assms by blast

lemma the_acquisition_of_a_habit_by_repetition_does_not_identify_the_habit_with_the_passion_preceding_it:
  fixes moved repeated disposed acquiredDisposition :: "'a \<Rightarrow> bool"
    and appetite :: "'a"
  assumes "moved appetite"
    "repeated appetite"
    "\<forall> a. moved a \<longrightarrow> repeated a \<longrightarrow> disposed a"
    "\<forall> a. disposed a \<longrightarrow> repeated a \<longrightarrow> acquiredDisposition a"
  shows "acquiredDisposition appetite"
  by (rule repeated_acts_dispose_the_recipient[where appetite=appetite and moved=moved and repeated=repeated and disposed=disposed and stableHabit=acquiredDisposition]) (use assms in auto)+

lemma the_aristotelian_denial_of_strict_virtue_is_compatible_with_praising_shame_under_conditions_of_moral_development:
  fixes praised unsettled perfectedVirtue :: "'a \<Rightarrow> bool"
    and shame :: "'a"
  assumes "praised shame"
    "unsettled shame"
    "\<forall> a. perfectedVirtue a \<longrightarrow> \<not> unsettled a"
  shows "\<exists> a. praised a \<and> \<not> perfectedVirtue a"
  by (rule a_praiseworthy_fear_need_not_be_a_perfected_virtue[where shame=shame and praiseworthy=praised and presupposesUnsettledDisposition=unsettled and perfectedVirtue=perfectedVirtue]) (use assms in auto)+

lemma the_earlier_distinction_between_an_episodic_passion_and_an_abiding_habit_excludes_this_fear_from_virtue_strictly_so_called:
  fixes passion episode abiding electiveVirtue :: "'a \<Rightarrow> bool"
    and shame :: "'a"
  assumes "passion shame"
    "\<forall> a. passion a \<longrightarrow> episode a"
    "\<forall> a. electiveVirtue a \<longrightarrow> abiding a"
    "\<forall> a. episode a \<longrightarrow> \<not> abiding a"
  shows "\<not> electiveVirtue shame"
  by (rule passion_as_movement_differs_from_the_habit[where x=shame and passion=passion and episode=episode and abiding=abiding and virtue=electiveVirtue]) (use assms in auto)+

lemma the_motive_of_avoiding_reproach_explains_why_shame_relates_especially_to_temperance_despite_being_a_fear:
  fixes obscuresMeasure lacksBeauty reproachable motiveOfShame :: "'a \<Rightarrow> bool"
    and intemperance :: "'a"
  assumes "obscuresMeasure intemperance"
    "\<forall> a. obscuresMeasure a \<longrightarrow> lacksBeauty a"
    "\<forall> a. lacksBeauty a \<longrightarrow> reproachable a"
    "\<forall> a. reproachable a \<longrightarrow> motiveOfShame a"
  shows "motiveOfShame intemperance"
proof -
  have reason: "reproachable intemperance"
    by (rule the_loss_of_rational_measure_explains_a_ground_of_reproach[where obscuresRationalMeasure=obscuresMeasure and lacksMoralBeauty=lacksBeauty]) (use assms in auto)+
  show ?thesis using reason assms(4) by blast
qed

lemma removing_obstacles_to_moral_beauty_affords_support_without_itself_establishing_perfect_beauty:
  fixes removesObstacle supportsBeauty possessesPerfectBeauty :: "'a \<Rightarrow> bool"
    and shame :: "'a"
  assumes "removesObstacle shame"
    "\<forall> a. removesObstacle a \<longrightarrow> supportsBeauty a"
    "\<not> possessesPerfectBeauty shame"
  shows "\<exists> a. supportsBeauty a \<and> \<not> possessesPerfectBeauty a"
  using assms by blast

lemma a_vice_can_impede_one_disposition_directly_while_its_root_opposes_the_virtue_of_temperance:
  fixes directlyImpedes rootedIn contraryTo :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and shamelessness shame excessiveLove temperance :: "'a"
  assumes "directlyImpedes shamelessness shame"
    "rootedIn shamelessness excessiveLove"
    "contraryTo excessiveLove temperance"
  shows "directlyImpedes shamelessness shame \<and> (\<exists> r. rootedIn shamelessness r \<and> contraryTo r temperance)"
  using assms by blast

lemma acquired_avoidance_can_reduce_the_occasions_for_felt_shame_while_preserving_the_conditional_response:
  fixes avoidsOccasion liableNow wouldFeelOnOccasion :: "'p \<Rightarrow> bool"
    and formed :: "'p"
  assumes "avoidsOccasion formed"
    "\<forall> p. avoidsOccasion p \<longrightarrow> \<not> liableNow p"
    "wouldFeelOnOccasion formed"
  shows "wouldFeelOnOccasion formed \<and> \<not> liableNow formed"
  using assms by blast

end
