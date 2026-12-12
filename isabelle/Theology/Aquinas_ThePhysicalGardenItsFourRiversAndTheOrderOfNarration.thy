theory Aquinas_ThePhysicalGardenItsFourRiversAndTheOrderOfNarration
  imports Aquinas_SensoryMaturityTheFleeingLambAndTheFledglingsLesson
begin

lemma a_flood_argument_from_lunar_height_needs_a_vertical_premise_beyond_the_direction_of_the_garden:
  fixes garden lowEast :: "'site"
    and eastern lunar aboveFlood flooded :: "'site \<Rightarrow> bool"
  assumes "eastern garden"
    "lunar garden \<longrightarrow> aboveFlood garden"
    "\<forall> p. aboveFlood p \<longrightarrow> \<not> flooded p"
    "eastern lowEast \<and> flooded lowEast"
  shows "(lunar garden \<longrightarrow> \<not> flooded garden) \<and> \<not> (\<forall> p. eastern p \<longrightarrow> aboveFlood p) \<and> \<not> (\<forall> p. eastern p \<longrightarrow> \<not> flooded p)"
  using the_direction_in_the_old_translation_does_not_supply_the_height_needed_in_the_glosss_flood_argument[where garden=garden and lowEast=lowEast and eastern=eastern and atLunarHeight=lunar and aboveFlood=aboveFlood and flooded=flooded, OF assms] by blast

lemma the_two_physical_objections_attack_a_lunar_elevation_and_not_every_bodily_place:
  fixes garden :: "'site"
    and bodily lunar stable crossesFire :: "'site \<Rightarrow> bool"
  assumes "bodily garden \<and> stable garden"
    "\<forall> p. bodily p \<longrightarrow> lunar p \<longrightarrow> \<not> stable p"
    "\<forall> p. lunar p \<longrightarrow> crossesFire p"
    "\<forall> p. crossesFire p \<longrightarrow> \<not> stable p"
  shows "(\<not> lunar garden \<and> bodily garden) \<and> \<not> (\<forall> p. bodily p \<longrightarrow> lunar p) \<and> \<not> crossesFire garden \<and> (lunar garden \<longrightarrow> \<not> stable garden)"
  using assms by blast

lemma an_observed_spring_elsewhere_excludes_an_earlier_source_only_under_a_rule_identifying_every_known_spring_with_the_first_source:
  fixes head spring :: "'site"
    and first seen :: "'site \<Rightarrow> bool"
  assumes "first head"
    "seen spring"
    "\<forall> p. first p \<longrightarrow> p = head"
    "spring \<noteq> head"
  shows "(first head \<and> seen spring \<and> \<not> first spring) \<and> \<not> (\<forall> p. seen p \<longrightarrow> first p)"
  using assms by blast

lemma a_geographer_who_reports_every_reached_place_need_not_report_a_place_outside_the_survey:
  fixes garden :: "'site"
    and existsSite reached reported :: "'site \<Rightarrow> bool"
  assumes "\<forall> p. reached p \<longrightarrow> reported p"
    "\<not> reported garden"
    "existsSite garden"
  shows "\<not> reached garden \<and> \<not> (\<forall> p. existsSite p \<longrightarrow> reached p)"
  using assms by blast

lemma calling_wisdom_a_tree_of_life_does_not_make_wisdom_the_only_possible_bearer_of_the_expression:
  fixes wisdom tree :: "'thing"
    and named corporeal :: "'thing \<Rightarrow> bool"
  assumes "named wisdom \<and> \<not> corporeal wisdom"
    "named tree \<and> corporeal tree"
  shows "wisdom \<noteq> tree \<and> \<not> (\<forall> x. named x \<longrightarrow> \<not> corporeal x) \<and> \<not> (\<forall> x. named x \<longrightarrow> corporeal x)"
  using assms by blast

lemma a_later_position_in_the_narrative_excludes_an_earlier_planting_only_if_the_narrator_never_recalls_an_earlier_event:
  fixes third sixth plantReport sixthReport :: "nat"
  assumes "third < sixth"
    "sixthReport < plantReport"
  shows "third \<noteq> sixth \<and> plantReport \<noteq> sixthReport \<and> \<not> ((third < sixth) \<longleftrightarrow> (plantReport < sixthReport))"
  using assms by arith

lemma augustines_adam_who_both_lived_and_signified_christ_supplies_the_parallel_for_both_senses_of_the_garden:
  fixes adam christ garden church :: "'subjectdomain"
    and lived historical placeOfAdam :: "'subjectdomain \<Rightarrow> bool"
    and figures :: "'subjectdomain \<Rightarrow> 'subjectdomain \<Rightarrow> bool"
  assumes "lived adam"
    "\<forall> x. lived x \<longrightarrow> historical x"
    "figures adam christ"
    "placeOfAdam garden"
    "figures garden church"
  shows "(historical adam \<and> figures adam christ) \<and> \<not> (\<forall> x y. figures x y \<longrightarrow> \<not> historical x) \<and> \<not> (\<forall> p. figures p church \<longrightarrow> \<not> placeOfAdam p)"
  using the_history_and_typology_of_adam_defeat_a_rule_excluding_figures_from_the_history_of_paradise[where adam=adam and christ=christ and garden=garden and church=church and narratedAsLived=lived and historical=historical and placeOfAdam=placeOfAdam and figures=figures, OF assms] by blast

lemma the_historical_narration_supports_a_bodily_place_and_a_spiritual_reading_can_then_have_that_place_as_its_subject:
  fixes garden :: "'site"
    and narrated bodily signifies located :: "'site \<Rightarrow> bool"
  assumes "narrated garden"
    "\<forall> p. narrated p \<longrightarrow> bodily p"
    "signifies garden"
    "\<not> located garden"
  shows "(bodily garden \<and> signifies garden) \<and> \<not> (\<forall> p. narrated p \<longrightarrow> located p)"
  using the_spiritual_reading_preserves_the_literal_garden[where paradise=garden and historicalNarrative=narrated and bodilyPlace=bodily and signifiesSpiritual=signifies, OF assms(1,2,3)] assms(1,4) by blast

lemma the_argument_for_the_fitness_of_an_eastern_location_adds_an_ancient_cosmological_ordering_to_the_description_of_the_garden:
  fixes east elsewhere :: "'site"
    and gardenName onRight noble fitting :: "'site \<Rightarrow> bool"
  assumes "gardenName east \<and> gardenName elsewhere"
    "onRight east \<and> \<not> onRight elsewhere"
    "\<forall> p. onRight p \<longrightarrow> noble p"
    "\<forall> p. noble p \<longrightarrow> fitting p"
  shows "fitting east \<and> \<not> (\<forall> p. gardenName p \<longrightarrow> onRight p)"
  using assms by blast

lemma the_likeness_of_an_even_climate_to_the_heavens_survives_the_rejection_of_both_lunar_height_and_the_middle_air:
  fixes garden church :: "'subjectdomain"
    and dwelling :: "'subjectdomain \<Rightarrow> bool"
    and figures :: "'subjectdomain \<Rightarrow> 'subjectdomain \<Rightarrow> bool"
    and lunar crosses evenAir likeHeaven middle :: "'subjectdomain \<Rightarrow> bool"
  assumes "dwelling garden"
    "figures garden church"
    "\<forall> p. lunar p \<longrightarrow> crosses p"
    "\<forall> p. crosses p \<longrightarrow> \<not> dwelling p"
    "evenAir garden"
    "\<forall> p. evenAir p \<longrightarrow> likeHeaven p"
    "\<forall> p. middle p \<longrightarrow> \<not> dwelling p"
  shows "(likeHeaven garden \<and> \<not> lunar garden \<and> \<not> middle garden) \<and> \<not> (\<forall> p. likeHeaven p \<longrightarrow> lunar p)"
  using a_real_place_of_habitation_can_share_a_quality_of_the_heavens_without_extending_to_the_lunar_sphere[where garden=garden and church=church and dwelling=dwelling and figures=figures and reachesMoon=lunar and crossesFire=crosses and evenAir=evenAir and likeHeaven=likeHeaven and middleAir=middle, OF assms] by blast

lemma a_hidden_interval_followed_by_reemergence_is_compatible_with_the_identity_of_the_river_at_both_visible_ends:
  fixes source hidden spring :: "'site"
    and stream :: "'river"
    and course :: "'site \<Rightarrow> 'river"
    and visible :: "'site \<Rightarrow> bool"
  assumes "course source = stream \<and> course hidden = stream \<and> course spring = stream"
    "visible source \<and> \<not> visible hidden \<and> visible spring"
    "source \<noteq> spring"
  shows "(course source = course spring \<and> course hidden = course spring) \<and> hidden \<noteq> spring \<and> \<not> (\<forall> p q. course p = course q \<longrightarrow> p = q)"
  using assms by auto

lemma knowledge_of_a_visible_spring_and_denial_that_a_source_exists_have_opposite_implications_for_the_objection_from_known_origins:
  fixes knownSpring unlocated :: "'site"
    and existsAt knownAt emerged :: "'site \<Rightarrow> bool"
  assumes "knownAt knownSpring"
    "\<forall> s. knownAt s \<longrightarrow> existsAt s"
    "emerged unlocated \<and> \<not> knownAt unlocated"
  shows "(knownAt knownSpring \<and> existsAt knownSpring) \<and> \<not> (knownAt knownSpring \<and> \<not> existsAt knownSpring) \<and> \<not> (\<forall> s. emerged s \<longrightarrow> knownAt s)"
  using assms by blast

lemma the_presence_of_a_barrier_distinguishes_a_failure_to_report_a_site_from_a_survey_of_that_site_with_a_negative_result:
  fixes garden :: "'site"
    and blocked accessible surveyed :: "'site \<Rightarrow> bool"
  assumes "blocked garden"
    "\<forall> p. blocked p \<longrightarrow> \<not> accessible p"
    "\<forall> p. surveyed p \<longrightarrow> accessible p"
  shows "\<not> surveyed garden \<and> \<not> (\<forall> p. surveyed p)"
  using assms by blast

lemma a_bodily_tree_can_have_a_gift_for_preserving_life_and_a_spiritual_significance_at_the_same_time:
  fixes tree :: "'tree"
    and granted preserves figures named bodily :: "'tree \<Rightarrow> bool"
  assumes "granted tree"
    "\<forall> t. granted t \<longrightarrow> preserves t"
    "\<forall> t. preserves t \<longrightarrow> named t"
    "figures tree"
    "bodily tree"
  shows "(preserves tree \<and> figures tree \<and> bodily tree) \<and> \<not> (\<forall> t. figures t \<longrightarrow> \<not> bodily t)"
  using the_name_of_the_tree_of_life_can_designate_a_bodily_benefit_whose_power_is_received_as_a_gift[where life=tree and granted=granted and preservesBody=preserves and signifiesLife=figures and namedForBenefit=named, OF assms(1,2,3,4)] assms(4,5) by blast

lemma experiencing_the_penalty_of_disobedience_adds_a_mode_of_knowledge_even_when_the_difference_between_good_and_evil_was_already_understood:
  fixes innocent later :: "'stage"
    and discerns undergoes knowsLife understandsLoss :: "'stage \<Rightarrow> bool"
  assumes "knowsLife innocent"
    "\<forall> t. knowsLife t \<longrightarrow> understandsLoss t"
    "\<forall> t. understandsLoss t \<longrightarrow> discerns t"
    "\<not> undergoes innocent"
    "undergoes later"
  shows "(discerns innocent \<and> \<not> undergoes innocent) \<and> undergoes later \<and> innocent \<noteq> later \<and> \<not> (\<forall> t. discerns t \<longrightarrow> undergoes t)"
  using understanding_a_loss_through_its_known_opposite_does_not_require_having_undergone_the_loss[where before=innocent and after=later and discerns=discerns and experienced=undergoes and knowsLife=knowsLife and graspsLoss=understandsLoss, OF assms] assms(3,5) by blast

lemma the_initial_provision_for_plants_and_their_later_actual_growth_can_be_assigned_different_times_under_augustines_reading:
  fixes third sixth actualFirst actualSecond :: "nat"
  assumes "third < sixth"
    "sixth < actualFirst"
    "actualSecond = third"
  shows "(third < actualFirst \<and> actualSecond < sixth) \<and> actualFirst \<noteq> actualSecond"
  using assms by arith

lemma a_third_day_planting_recalled_when_adam_is_placed_in_the_garden_differs_from_a_planting_prior_to_heaven_and_earth:
  fixes earth vegetation planting placement :: "'event"
    and prior :: "'event \<Rightarrow> 'event \<Rightarrow> bool"
  assumes "\<forall> x y z. prior x y \<longrightarrow> prior y z \<longrightarrow> prior x z"
    "\<forall> t. \<not> prior t t"
    "prior earth vegetation"
    "prior vegetation placement"
    "planting = vegetation"
  shows "(prior earth planting \<and> prior planting placement) \<and> \<not> prior planting earth \<and> planting \<noteq> placement"
  using identifying_the_planting_with_the_day_of_vegetation_does_not_put_it_before_the_creation_of_the_earth[where earth=earth and vegetation=vegetation and planting=planting and placement=placement and before=prior, OF assms] by blast

end
