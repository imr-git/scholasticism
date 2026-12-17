theory Aquinas_ThePlaceOfTheAngelsAndTheScopeOfTheirGovernance
  imports Aquinas_AngelicAndBodilyOriginsAndTheLimitsOfDoctrinalAgreement Creation_And_Angelic_Time
begin

lemma independence_from_a_bodily_cause_excludes_creation_in_a_bodily_place_only_if_location_requires_that_kind_of_dependence:
  fixes angel :: "'person"
    and heaven :: "'kind"
    and dependsInBeing dependsInBecoming locatedAt :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> dependsInBeing angel heaven"
    "\<forall> a p. dependsInBecoming a p \<longrightarrow> dependsInBeing a p"
    "\<forall> a p. locatedAt a p \<longrightarrow> dependsInBecoming a p"
  shows "\<not> dependsInBecoming angel heaven \<and> \<not> locatedAt angel heaven"
  using assms by blast

lemma augustines_conditional_about_the_transgressors_in_the_upper_air_does_not_locate_every_angel_there_at_creation:
  fixes fallen other :: "'person"
    and angel transgressor upperAir :: "'person \<Rightarrow> bool"
  assumes "angel fallen \<and> angel other"
    "transgressor fallen"
    "\<forall> x. transgressor x \<longrightarrow> upperAir x"
    "\<not> upperAir other"
  shows "(upperAir fallen \<and> \<not> upperAir other) \<and> \<not> (\<forall> x. angel x \<longrightarrow> upperAir x)"
  using assms by blast

lemma an_ascent_from_the_highest_bodily_heaven_is_impossible_when_the_ascent_and_the_height_belong_to_the_same_spatial_order:
  fixes highest :: "'kind"
    and higher :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and spatialAscent :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> q. \<not> higher q highest"
    "\<forall> p q. spatialAscent p q \<longrightarrow> higher q p"
  shows "\<not> (\<exists> q. spatialAscent highest q)"
  using assms by blast

lemma the_empyrean_of_the_initial_gloss_and_the_firmament_of_the_second_day_are_distinguished_by_their_different_beginnings:
  fixes upper firmament :: "'person"
    and first second :: "'kind"
    and starts :: "'person \<Rightarrow> 'kind"
    and filled :: "'person \<Rightarrow> bool"
  assumes "first \<noteq> second"
    "starts upper = first"
    "starts firmament = second"
    "filled upper"
  shows "(upper \<noteq> firmament \<and> filled upper) \<and> starts upper \<noteq> starts firmament"
  using the_heaven_at_the_beginning_is_distinct_from_the_second_day_firmament[where first=first and second=second and empyrean=upper and firmament=firmament and begins=starts] assms by metis

lemma the_spirits_governance_can_explain_the_fitness_of_the_highest_place_independently_of_its_name:
  fixes angel :: "'person"
    and summit namedPlace :: "'kind"
    and presides :: "'person \<Rightarrow> bool"
    and appropriate :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and signifies :: "'kind \<Rightarrow> bool"
  assumes "presides angel"
    "signifies summit"
    "\<forall> a p. presides a \<longrightarrow> signifies p \<longrightarrow> appropriate a p"
    "namedPlace = summit"
  shows "appropriate angel summit \<and> appropriate angel namedPlace"
  using the_highest_place_as_a_sign_of_governance[where angel=angel and highest=summit and presides=presides and appropriateAt=appropriate and signOfAuthority=signifies] assms by metis

lemma the_seventh_heaven_belongs_to_the_angelic_heavens_under_the_sevenfold_gloss_without_making_seven_a_consequence_of_deuteronomys_wording:
  fixes threefold sevenfold :: "'kind"
    and count :: "'kind \<Rightarrow> nat"
    and readsVerse angelsHighest :: "'kind \<Rightarrow> bool"
  assumes "readsVerse threefold \<and> readsVerse sevenfold"
    "count threefold = 3 \<and> count sevenfold = 7"
    "angelsHighest sevenfold"
  shows "(readsVerse sevenfold \<and> angelsHighest sevenfold) \<and> \<not> (\<forall> scheme. readsVerse scheme \<longrightarrow> count scheme = 7)"
  using assms by auto

lemma presence_by_application_of_power_and_independence_in_being_are_compatible_for_the_same_created_angel:
  fixes angel :: "'person"
    and place :: "'kind"
    and applies presentAt measured depends :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and magnitude :: "'person \<Rightarrow> bool"
  assumes "applies angel place"
    "\<forall> a l. applies a l \<longrightarrow> presentAt a l"
    "\<forall> a l. measured a l \<longrightarrow> magnitude a"
    "\<not> magnitude angel"
    "\<not> depends angel place"
  shows "(presentAt angel place \<and> \<not> measured angel place) \<and> \<not> (\<forall> a l. presentAt a l \<longrightarrow> depends a l)"
  using presence_by_power_without_dimensional_contact[where angel=angel and place=place and applies=applies and presentAt=presentAt and commensurate=measured and hasMagnitude=magnitude] assms by blast

lemma two_names_may_pick_out_one_upper_region_and_two_grades_of_spirits_may_instead_have_different_fields:
  fixes high lesser :: "'person"
    and air heaven upper lower :: "'kind"
    and assigned :: "'person \<Rightarrow> 'kind"
  assumes "air = heaven"
    "assigned high = upper \<and> assigned lesser = lower"
    "upper \<noteq> lower"
  shows "(air = heaven \<and> assigned high \<noteq> assigned lesser) \<and> \<not> (\<forall> x y. assigned x = assigned y)"
  using assms by metis

lemma the_aspiration_to_divine_likeness_in_isaiah_can_be_attributed_to_the_angel_without_raising_its_bodily_location:
  fixes angel :: "'person"
    and summit :: "'kind"
    and seeksLikeness :: "'person \<Rightarrow> bool"
    and higher :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and rises :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "seeksLikeness angel"
    "\<forall> p. \<not> higher p summit"
    "\<forall> p. rises angel p \<longrightarrow> higher p summit"
  shows "seeksLikeness angel \<and> \<not> (\<exists> p. rises angel p)"
  using assms by blast

end
