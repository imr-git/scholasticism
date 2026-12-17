theory Passibility_The_Mode_Of_Presence_And_The_Triduum
  imports The_Institutor_At_The_Supper_And_The_Two_Occasions_Of_Judass_Bread
begin

lemma the_gloss_on_the_cross_would_entail_impassibility_at_the_supper_only_if_fitness_for_eating_required_the_postpassion_state:
  fixes gift :: "'b"
    and fitForMeal postPassion impassible :: "'b \<Rightarrow> bool"
  assumes "fitForMeal gift"
    "\<forall> b. fitForMeal b \<longrightarrow> postPassion b"
    "\<forall> b. postPassion b \<longrightarrow> impassible b"
  shows "impassible gift"
  using assms by blast

lemma the_passion_can_make_the_flesh_fit_as_the_object_of_a_memorial_without_specifying_an_impassible_state_of_the_body_at_institution:
  fixes gift :: "'b"
    and representsPassion fitForMeal intrinsicallyImpassible :: "'b \<Rightarrow> bool"
  assumes "representsPassion gift"
    "\<forall> b. representsPassion b \<longrightarrow> fitForMeal b"
    "\<not> intrinsicallyImpassible gift"
  shows "fitForMeal gift \<and> \<not> (\<forall> b. fitForMeal b \<longrightarrow> intrinsicallyImpassible b)"
  using assms by blast

lemma inferring_injury_to_the_passible_body_from_eating_requires_contact_in_the_mode_proper_to_that_body:
  fixes meal :: "'e"
    and reachesSpecies reachesBody affects :: "'e \<Rightarrow> bool"
  assumes "reachesSpecies meal"
    "\<forall> e. reachesSpecies e \<longrightarrow> reachesBody e"
    "\<forall> e. reachesBody e \<longrightarrow> affects e"
  shows "affects meal"
  using assms by blast

lemma contact_in_eating_that_terminates_at_the_species_does_not_immediately_act_on_christs_own_dimensions:
  fixes meal :: "'e"
    and reachesSpecies reachesBody affects :: "'e \<Rightarrow> bool"
  assumes "reachesSpecies meal"
    "\<not> reachesBody meal"
    "\<forall> e. affects e \<longrightarrow> reachesBody e"
  shows "reachesSpecies meal \<and> \<not> affects meal"
  by (rule external_contact_with_the_eucharistic_species_does_not_imply_contact_with_christs_own_dimensions[where contactAtSupper=meal and reachesSpecies=reachesSpecies and reachesProperDimensions=reachesBody and immediatelyAffectsBody=affects, OF assms(1-3)])

lemma the_equal_power_of_consecration_fixes_the_bodys_accidental_state_at_both_times_only_if_that_state_follows_directly_from_the_words:
  fixes supper present :: "'t"
    and equalPower :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and impassible :: "'t \<Rightarrow> bool"
  assumes "equalPower present supper"
    "impassible present"
    "\<forall> t u. equalPower t u \<longrightarrow> impassible t \<longrightarrow> impassible u"
  shows "impassible supper"
  using assms by blast

lemma equal_power_of_the_words_can_make_the_same_body_present_while_different_accidental_conditions_follow_the_body_at_different_times:
  fixes supper risen :: "'t"
    and body :: "'b"
    and direct :: "'t \<Rightarrow> 'b"
    and intrinsicallyImpassible presentImpassible :: "'t \<Rightarrow> bool"
  assumes "direct supper = body \<and> direct risen = body"
    "\<not> intrinsicallyImpassible supper \<and> intrinsicallyImpassible risen"
    "\<forall> t. presentImpassible t \<longleftrightarrow> intrinsicallyImpassible t"
  shows "direct supper = direct risen \<and> \<not> presentImpassible supper \<and> presentImpassible risen"
  using assms by metis

lemma the_identification_of_the_body_given_with_the_body_then_possessed_transfers_its_passibility_to_the_gift:
  fixes given possessed :: "'b"
    and mortal passible :: "'b \<Rightarrow> bool"
  assumes "given = possessed"
    "mortal possessed \<and> passible possessed"
  shows "mortal given \<and> passible given"
  using assms by blast

lemma one_passible_body_can_have_two_modes_of_spatial_relation_and_only_one_need_permit_direct_local_injury:
  fixes ordinary sacramental :: "'m"
    and christ :: "'b"
    and referent :: "'m \<Rightarrow> 'b"
    and passible :: "'b \<Rightarrow> bool"
    and sensitiveContact :: "'m \<Rightarrow> bool"
  assumes "referent ordinary = christ \<and> referent sacramental = christ"
    "passible christ"
    "sensitiveContact ordinary \<and> \<not> sensitiveContact sacramental"
  shows "(passible (referent ordinary) \<and> passible (referent sacramental)) \<and> \<not> (\<forall> m. passible (referent m) \<longrightarrow> sensitiveContact m)"
  using assms by metis

lemma the_exclusion_of_local_suffering_under_the_species_would_exclude_death_there_only_if_the_local_agency_and_intrinsic_outcome_had_to_coincide:
  fixes sacramental :: "'m"
    and causalContact deathPredicable :: "'m \<Rightarrow> bool"
  assumes "\<not> causalContact sacramental"
    "\<forall> m. deathPredicable m \<longrightarrow> causalContact m"
  shows "\<not> deathPredicable sacramental"
  using assms by blast

lemma the_impossibility_of_local_causal_contact_leaves_open_death_as_a_predicate_of_the_one_body_under_the_sign:
  fixes sacramental :: "'m"
    and body :: "'b"
    and referent :: "'m \<Rightarrow> 'b"
    and dies :: "'b \<Rightarrow> bool"
    and contacted :: "'m \<Rightarrow> bool"
  assumes "referent sacramental = body"
    "dies body"
    "\<not> contacted sacramental"
  shows "dies (referent sacramental) \<and> \<not> contacted sacramental"
  using assms by blast

lemma the_objection_from_blood_and_body_requires_that_their_joint_presence_hold_even_at_the_time_of_actual_separation:
  fixes passion :: "'t"
    and together death :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. together t"
    "\<forall> t. death t \<longrightarrow> \<not> together t"
  shows "\<not> death passion"
  using assms by blast

lemma the_continuing_direct_terms_of_bread_and_wine_are_compatible_with_the_loss_of_cross_presence_when_body_and_blood_are_separate:
  fixes separation risen :: "'t"
    and breadBody wineBlood joined breadBlood wineBody :: "'t \<Rightarrow> bool"
  assumes "breadBody separation \<and> wineBlood separation"
    "\<not> joined separation \<and> joined risen"
    "\<forall> t. breadBlood t \<longleftrightarrow> joined t"
    "\<forall> t. wineBody t \<longleftrightarrow> joined t"
  shows "(breadBody separation \<and> wineBlood separation \<and> \<not> breadBlood separation \<and> \<not> wineBody separation) \<and> (breadBlood risen \<and> wineBody risen)"
  using assms by blast

lemma presence_of_the_soul_would_exclude_death_if_the_soul_were_unconditionally_present_with_the_body:
  fixes deathTime :: "'t"
    and soulPresent separated :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. soulPresent t"
    "\<forall> t. separated t \<longrightarrow> \<not> soulPresent t"
  shows "\<not> separated deathTime"
  using assms by blast

lemma the_souls_absence_by_concomitance_during_the_triduum_is_compatible_with_the_divine_word_retaining_both_assumed_parts:
  fixes risen triduum :: "'t"
    and soul flesh :: "'p"
    and held :: "'t \<Rightarrow> 'p \<Rightarrow> bool"
    and informs presentWithBody :: "'t \<Rightarrow> bool"
  assumes "held risen soul \<and> held risen flesh"
    "\<forall> p. held risen p \<longrightarrow> held triduum p"
    "informs risen"
    "\<not> informs triduum"
    "\<forall> t. presentWithBody t \<longleftrightarrow> informs t"
  shows "(held triduum soul \<and> held triduum flesh) \<and> \<not> presentWithBody triduum \<and> presentWithBody risen"
  by (rule the_retention_of_both_parts_by_the_word_during_death_does_not_entail_the_souls_presence_through_its_union_with_the_body[where risen=risen and triduum=triduum and soul=soul and flesh=flesh and held=held and informs=informs and presentWithBody=presentWithBody, OF assms(1-5)])

lemma the_counterauthority_transfers_death_by_identity_of_the_subject_of_the_two_modes_of_presence:
  fixes onCross underSign :: "'b"
    and dies :: "'b \<Rightarrow> bool"
  assumes "onCross = underSign"
    "dies onCross"
  shows "dies underSign"
  using assms by blast

lemma intrinsic_death_of_the_referent_and_extrinsic_acts_located_at_the_cross_can_have_different_attribution_conditions:
  fixes cross sign :: "'m"
    and christ :: "'b"
    and person :: "'m \<Rightarrow> 'b"
    and dead :: "'b \<Rightarrow> bool"
    and mockedHere :: "'m \<Rightarrow> bool"
  assumes "person cross = christ \<and> person sign = christ"
    "dead christ"
    "mockedHere cross \<and> \<not> mockedHere sign"
  shows "(dead (person cross) \<and> dead (person sign)) \<and> \<not> (\<forall> a b. person a = person b \<longrightarrow> mockedHere a \<longrightarrow> mockedHere b)"
  using assms by metis

end
