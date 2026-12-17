theory Aquinas_TheEmpyreanArgumentsFromGenesisAndTheOrderOfGlory
  imports Aquinas_ThePotenciesOfElementalAndHeavenlyMatterInAncientPhysics
begin

lemma the_absence_of_an_observed_motion_rules_out_a_sensible_heaven_only_if_its_existence_entails_an_observable_effect:
  fixes heaven :: "'kind"
    and existsInOrder sensible moving detected :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. existsInOrder x \<longrightarrow> sensible x"
    "\<forall> x. sensible x \<longrightarrow> moving x"
    "\<forall> x. moving x \<longrightarrow> detected x"
    "\<not> detected heaven"
  shows "\<not> moving heaven \<and> \<not> existsInOrder heaven"
  using assms by blast

lemma unmovedness_excludes_the_highest_bodily_governor_under_the_premise_that_every_bodily_influence_requires_motion_in_its_source:
  fixes heaven :: "'kind"
    and highest influences moves :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. highest x \<longrightarrow> influences x"
    "\<forall> x. influences x \<longrightarrow> moves x"
    "\<not> moves heaven"
  shows "\<not> influences heaven \<and> \<not> highest heaven"
  using assms by blast

lemma intellectual_attainment_of_an_eternal_object_excludes_a_designated_bodily_place_only_if_designation_means_necessity:
  fixes mind :: "'person"
    and region :: "'kind"
    and knowsEternal :: "'person \<Rightarrow> bool"
    and necessaryPlace appropriate :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "knowsEternal mind"
    "\<forall> p l. knowsEternal p \<longrightarrow> \<not> necessaryPlace p l"
    "\<forall> p l. appropriate p l \<longrightarrow> necessaryPlace p l"
  shows "\<not> necessaryPlace mind region \<and> \<not> appropriate mind region"
  using assms by blast

lemma a_totally_luminous_heaven_would_exclude_night_if_its_brightness_always_illuminated_the_lower_air:
  fixes night :: "'kind"
    and admitsEmpyrean :: "bool"
    and airLit :: "'kind \<Rightarrow> bool"
  assumes "admitsEmpyrean \<longrightarrow> (\<forall> t. airLit t)"
    "\<not> airLit night"
  shows "\<not> admitsEmpyrean \<and> \<not> (\<forall> t. airLit t)"
  using assms by blast

lemma the_initial_heaven_identified_by_the_gloss_cannot_be_the_second_day_firmament_and_is_named_fiery_on_account_of_brightness:
  fixes upper firmament :: "'person"
    and first second :: "'kind"
    and starts :: "'person \<Rightarrow> 'kind"
    and filled calledFiery bright :: "'person \<Rightarrow> bool"
  assumes "first \<noteq> second"
    "starts upper = first"
    "starts firmament = second"
    "filled upper"
    "calledFiery upper"
    "\<forall> x. calledFiery x \<longrightarrow> bright x"
  shows "(upper \<noteq> firmament \<and> filled upper) \<and> bright upper"
  using the_empyrean_of_the_initial_gloss_and_the_firmament_of_the_second_day_are_distinguished_by_their_different_beginnings[where upper=upper and firmament=firmament and first=first and second=second and starts=starts and filled=filled, OF assms(1,2,3,4)] assms(5,6) by blast

lemma the_firmament_reading_and_basils_rejection_of_primordial_darkness_offer_independent_reasons_for_an_abode_of_light:
  fixes dayReading basil :: "'kind"
    and arguesFromFirmament arguesFromOuterLight acceptsDwelling :: "'kind \<Rightarrow> bool"
  assumes "arguesFromFirmament dayReading \<and> \<not> arguesFromOuterLight dayReading"
    "arguesFromOuterLight basil"
    "\<forall> r. arguesFromFirmament r \<or> arguesFromOuterLight r \<longrightarrow> acceptsDwelling r"
  shows "(acceptsDwelling dayReading \<and> acceptsDwelling basil) \<and> dayReading \<noteq> basil"
  using assms by blast

lemma a_reading_of_darkness_as_a_privation_in_a_deliberate_order_does_not_require_a_created_dark_substance_or_an_exterior_source_of_light:
  fixes stage :: "'kind"
    and unlit hasDarkSubstance beforeLight :: "'kind \<Rightarrow> bool"
  assumes "unlit stage \<and> beforeLight stage"
    "\<forall> t. unlit t \<longrightarrow> \<not> hasDarkSubstance t"
  shows "(beforeLight stage \<and> \<not> hasDarkSubstance stage) \<and> \<not> (\<forall> t. beforeLight t \<longrightarrow> hasDarkSubstance t)"
  using assms by blast

lemma spiritual_glory_in_the_angels_and_the_promised_renewal_of_bodies_give_a_reason_of_fittingness_for_an_initial_bodily_sign:
  fixes spiritual bodily :: "'kind"
    and futureGlory initialGlory fittingSign actualSign :: "'kind \<Rightarrow> bool"
  assumes "futureGlory spiritual \<and> futureGlory bodily"
    "initialGlory spiritual"
    "\<forall> x y. futureGlory x \<longrightarrow> initialGlory x \<longrightarrow> futureGlory y \<longrightarrow> fittingSign y"
  shows "fittingSign bodily \<and> ((\<forall> x. fittingSign x \<longrightarrow> actualSign x) \<longrightarrow> actualSign bodily)"
  using assms by blast

lemma porphyrys_empyrean_and_the_later_glosss_empyrean_do_not_refer_to_the_same_heaven_on_aquinass_interpretation:
  fixes report later star upper :: "'kind"
    and signifies :: "'kind \<Rightarrow> 'kind"
    and usesName :: "'kind \<Rightarrow> bool"
  assumes "usesName report \<and> signifies report = star"
    "usesName later \<and> signifies later = upper"
    "star \<noteq> upper"
  shows "(usesName report \<and> usesName later \<and> signifies report \<noteq> signifies later) \<and> \<not> (\<forall> x y. usesName x \<longrightarrow> usesName y \<longrightarrow> signifies x = signifies y)"
  using assms by metis

lemma a_rule_connecting_sensible_bodies_to_motion_in_the_present_order_does_not_cover_a_bodily_sign_of_the_final_order:
  fixes now glory :: "'kind"
    and ordinary inMotion sensible :: "'kind \<Rightarrow> bool"
  assumes "ordinary now \<and> sensible now"
    "\<forall> s. ordinary s \<longrightarrow> sensible s \<longrightarrow> inMotion s"
    "sensible glory \<and> \<not> inMotion glory"
  shows "(inMotion now \<and> sensible glory \<and> \<not> inMotion glory) \<and> \<not> (\<forall> s. sensible s \<longrightarrow> inMotion s)"
  using assms by blast

lemma imparting_a_stable_causal_capacity_to_a_moving_body_need_not_be_a_successive_change_in_the_giver:
  fixes upper lower :: "'kind"
    and fixedGift influences :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and moves :: "'kind \<Rightarrow> bool"
  assumes "fixedGift upper lower"
    "\<not> moves upper"
    "moves lower"
    "\<forall> a b. fixedGift a b \<longrightarrow> influences a b"
  shows "(influences upper lower \<and> moves lower \<and> \<not> moves upper) \<and> \<not> (\<forall> a b. influences a b \<longrightarrow> moves a)"
  using assms by blast

lemma the_fitness_of_a_bright_place_for_contemplation_can_hold_without_making_that_place_a_prerequisite_for_the_intellectual_act:
  fixes mind :: "'person"
    and heaven :: "'kind"
    and inward :: "'person \<Rightarrow> bool"
    and bright :: "'kind \<Rightarrow> bool"
    and fitting needs :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "inward mind"
    "bright heaven"
    "\<forall> p l. inward p \<longrightarrow> bright l \<longrightarrow> fitting p l"
    "\<not> needs mind heaven"
  shows "(fitting mind heaven \<and> \<not> needs mind heaven) \<and> \<not> (\<forall> p l. fitting p l \<longrightarrow> needs p l)"
  using assms by blast

lemma seeing_stars_through_intervening_heavens_excludes_universal_opacity_but_does_not_make_every_kind_of_splendor_illuminate_the_air:
  fixes star upper :: "'kind"
    and visibleBeyond bright illuminesAir :: "'kind \<Rightarrow> bool"
  assumes "visibleBeyond star"
    "bright upper"
    "\<not> illuminesAir upper"
  shows "\<not> (\<forall> x. \<not> visibleBeyond x) \<and> (bright upper \<and> \<not> illuminesAir upper) \<and> \<not> (\<forall> x. bright x \<longrightarrow> illuminesAir x)"
  using assms by blast

end
