theory The_Gravity_Of_Avarice_And_The_Kind_Of_Pleasure_Sought_Disputed
  imports Possession_As_A_Means_And_Two_Senses_Of_Avarice_Disputed
begin

lemma the_universal_inference_from_romans_requires_the_list_of_grave_faults_to_classify_every_instance_of_avarice:
  fixes avaricious underJudgment grave :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. avaricious a \<longrightarrow> underJudgment a"
    "\<forall> a. underJudgment a \<longrightarrow> grave a"
  shows "\<forall> a. avaricious a \<longrightarrow> grave a"
  using assms by blast

lemma basils_judgment_about_retaining_goods_reaches_the_argument_only_where_another_is_injured:
  fixes retention wrongsNeighbor grave :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. retention a \<longrightarrow> wrongsNeighbor a"
    "\<forall> a. wrongsNeighbor a \<longrightarrow> grave a"
  shows "\<forall> a. retention a \<longrightarrow> grave a"
  using assms by blast

lemma chrysostoms_image_of_darkness_implies_grave_fault_under_the_reading_that_it_entails_loss_of_grace:
  fixes desiresWealth spiritualDarkness mortal :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. desiresWealth a \<longrightarrow> spiritualDarkness a"
    "\<forall> a. spiritualDarkness a \<longrightarrow> mortal a"
  shows "\<forall> a. desiresWealth a \<longrightarrow> mortal a"
  using assms by blast

lemma the_gloss_on_pauls_wood_hay_and_stubble_supplies_a_case_of_worldliness_that_retains_the_foundation:
  fixes worldlyAttachment retainsFoundation mortal :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "worldlyAttachment act \<and> retainsFoundation act"
    "\<forall> a. retainsFoundation a \<longrightarrow> \<not> mortal a"
  shows "\<exists> a. worldlyAttachment a \<and> \<not> mortal a"
  using assms by blast

lemma a_grave_example_in_pauls_list_does_not_assign_the_same_gravity_to_every_instance_of_a_name:
  fixes avarice preservesCharity mortal :: "'a \<Rightarrow> bool"
    and lesser :: "'a"
  assumes "avarice lesser"
    "preservesCharity lesser"
    "\<forall> a. mortal a \<longrightarrow> \<not> preservesCharity a"
  shows "\<not> (\<forall> a. avarice a \<longrightarrow> mortal a)"
  using assms by blast

lemma basils_case_can_involve_an_obligation_where_goods_are_available_and_the_needy_person_lacks_other_aid:
  fixes urgent lacksOtherAid :: "'p \<Rightarrow> bool"
    and surplus :: "'g \<Rightarrow> bool"
    and dutyToGive :: "'g \<Rightarrow> 'p \<Rightarrow> bool"
    and person :: "'p"
    and goods :: "'g"
  assumes "urgent person"
    "lacksOtherAid person"
    "surplus goods"
    "\<forall> g p. surplus g \<longrightarrow> urgent p \<longrightarrow> lacksOtherAid p \<longrightarrow> dutyToGive g p"
  shows "\<exists> g. surplus g \<and> dutyToGive g person"
  by (rule an_unmet_extreme_need_can_make_assistance_obligatory[where urgent=urgent and lacksOtherAid=lacksOtherAid and goods=goods]) (use assms in auto)+

lemma the_strong_reading_of_spiritual_darkness_applies_when_the_love_of_wealth_displaces_charity:
  fixes wealthPreferred willingToWrong grave :: "'a \<Rightarrow> bool"
    and desire :: "'a"
  assumes "wealthPreferred desire"
    "\<forall> a. wealthPreferred a \<longrightarrow> willingToWrong a"
    "\<forall> a. willingToWrong a \<longrightarrow> grave a"
  shows "grave desire"
  by (rule preference_for_wealth_over_charity_grounds_gravity_in_the_case_of_attachment[where prefersWealthToCharity=wealthPreferred and willingToWrong=willingToWrong]) (use assms in auto)+

lemma the_superlatives_in_sirach_and_cicero_would_rank_avarice_highest_only_if_the_measure_of_baseness_were_the_measure_of_gravity:
  fixes basestOrientation gravestFault :: "'a \<Rightarrow> bool"
    and avarice :: "'a"
  assumes "basestOrientation avarice"
    "\<forall> a. basestOrientation a \<longrightarrow> gravestFault a"
  shows "gravestFault avarice"
  using assms by blast

lemma the_appeal_to_augustines_poison_of_charity_requires_taking_cupidity_in_its_special_sense:
  fixes cupidity mostOpposedToCharity gravest :: "'a \<Rightarrow> bool"
    and avarice :: "'a"
  assumes "cupidity avarice"
    "\<forall> a. cupidity a \<longrightarrow> mostOpposedToCharity a"
    "\<forall> a. mostOpposedToCharity a \<longrightarrow> gravest a"
  shows "gravest avarice"
  using assms by blast

lemma the_argument_from_difficulty_of_cure_identifies_two_different_explanations_of_resistance_to_a_remedy:
  fixes difficultToCure maximalGravity :: "'a \<Rightarrow> bool"
    and avarice :: "'a"
  assumes "difficultToCure avarice"
    "\<forall> a. difficultToCure a \<longrightarrow> maximalGravity a"
  shows "maximalGravity avarice"
  using assms by blast

lemma the_argument_from_ephesians_requires_a_comparison_with_idolatry_to_preserve_its_gravity:
  fixes likeInService :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and gravity :: "'a \<Rightarrow> nat"
    and avarice idolatry :: "'a"
  assumes "likeInService avarice idolatry"
    "\<forall> a b. likeInService a b \<longrightarrow> gravity a = gravity b"
  shows "gravity avarice = gravity idolatry"
  using assms by blast

lemma the_comparison_in_proverbs_supplies_a_fault_graver_than_the_specified_avaricious_act:
  fixes avaricious :: "'a \<Rightarrow> bool"
    and graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and theft adultery :: "'a"
  assumes "avaricious theft"
    "graver adultery theft"
  shows "\<not> (\<forall> a b. avaricious a \<longrightarrow> \<not> graver b a)"
  using assms by blast

lemma the_lowliness_of_the_good_pursued_and_the_greatness_of_the_good_lost_can_rank_cases_differently:
  fixes lowerEnd damagesGreaterGood :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and avarice other :: "'a"
  assumes "lowerEnd avarice other"
    "damagesGreaterGood other avarice"
    "\<forall> a b. damagesGreaterGood a b \<longrightarrow> \<not> damagesGreaterGood b a"
  shows "\<not> (\<forall> a b. lowerEnd a b \<longrightarrow> damagesGreaterGood a b)"
  by (rule lowliness_of_the_good_desired_does_not_rank_every_sin_by_gravity[where avarice=avarice and other=other]) (use assms in auto)+

lemma augustines_general_cupidity_can_include_a_temporal_attachment_outside_strict_love_of_wealth:
  fixes inordinateTemporal seeksWealth strictAvarice :: "'a \<Rightarrow> bool"
    and attachment :: "'a"
  assumes "inordinateTemporal attachment"
    "\<not> seeksWealth attachment"
    "\<forall> a. strictAvarice a \<longrightarrow> seeksWealth a"
  shows "\<exists> a. inordinateTemporal a \<and> \<not> strictAvarice a"
  by (rule something_purchasable_can_be_desired_for_honor_or_pleasure_without_being_desired_as_wealth[where seeksWealth=seeksWealth and ambition=attachment]) (use assms in auto)+

lemma difficulty_of_cure_arising_from_need_does_not_establish_contempt_for_the_remedy:
  fixes difficultToCure fromVulnerability rejectsRemedy :: "'a \<Rightarrow> bool"
    and desire :: "'a"
  assumes "fromVulnerability desire"
    "\<forall> a. fromVulnerability a \<longrightarrow> difficultToCure a"
    "\<not> rejectsRemedy desire"
  shows "\<not> (\<forall> a. difficultToCure a \<longrightarrow> rejectsRemedy a)"
  using assms by blast

lemma attachment_to_a_created_good_for_use_and_offering_it_divine_worship_are_different_relations:
  fixes submitsToCreature worshipsCreature :: "'a \<Rightarrow> bool"
    and avarice idolatry :: "'a"
  assumes "submitsToCreature avarice"
    "submitsToCreature idolatry \<and> worshipsCreature idolatry"
    "\<not> worshipsCreature avarice"
  shows "(\<exists> a. submitsToCreature a \<and> worshipsCreature a) \<and> (\<exists> a. submitsToCreature a \<and> \<not> worshipsCreature a)"
  using assms by blast

lemma an_external_corporeal_object_excludes_a_spiritual_fault_only_if_the_material_object_fixes_the_kind_of_pleasure:
  fixes bodilyObject spiritualFault :: "'a \<Rightarrow> bool"
    and desire :: "'a"
  assumes "bodilyObject desire"
    "\<forall> a. spiritualFault a \<longrightarrow> \<not> bodilyObject a"
  shows "\<not> spiritualFault desire"
  using assms by blast

lemma the_argument_from_a_bodily_origin_requires_the_starting_point_to_determine_the_kind_of_the_act:
  fixes bodilyOrigin carnal :: "'a \<Rightarrow> bool"
    and desire :: "'a"
  assumes "bodilyOrigin desire"
    "\<forall> a. bodilyOrigin a \<longrightarrow> carnal a"
  shows "carnal desire"
  using assms by blast

lemma the_comparison_in_chrysostom_would_classify_the_fault_by_bodily_distress_only_under_a_particular_reading:
  fixes comparedWithAfflicted bodilyDistress carnal :: "'a \<Rightarrow> bool"
    and avarice :: "'a"
  assumes "comparedWithAfflicted avarice"
    "\<forall> a. comparedWithAfflicted a \<longrightarrow> bodilyDistress a"
    "\<forall> a. bodilyDistress a \<longrightarrow> carnal a"
  shows "carnal avarice"
  using assms by blast

lemma gregorys_list_classifies_avarice_under_spiritual_vices:
  fixes inSpiritualList treatedAsSpiritual :: "'v \<Rightarrow> bool"
    and avarice :: "'v"
  assumes "inSpiritualList avarice"
    "\<forall> v. inSpiritualList v \<longrightarrow> treatedAsSpiritual v"
  shows "treatedAsSpiritual avarice"
  using assms by blast

lemma delight_in_the_knowledge_of_ownership_can_be_spiritual_in_its_term_while_the_thing_owned_is_bodily:
  fixes bodilyObject awareness cognitionTerm spiritual :: "'a \<Rightarrow> bool"
    and delight :: "'a"
  assumes "bodilyObject delight"
    "awareness delight"
    "\<forall> a. awareness a \<longrightarrow> cognitionTerm a"
    "\<forall> a. cognitionTerm a \<longrightarrow> spiritual a"
  shows "bodilyObject delight \<and> spiritual delight"

proof
  show "bodilyObject delight" using assms by simp
  show "spiritual delight"
    by (rule delight_in_knowing_oneself_a_possessor_is_intellectual_in_its_term[where delightsInAwareness=awareness and terminatesInApprehension=cognitionTerm]) (use assms in auto)+
qed

lemma two_motions_with_a_common_origin_can_be_specified_by_different_termini:
  fixes origin :: "'a \<Rightarrow> 'o"
    and terminus :: "'a \<Rightarrow> 't"
    and classify :: "'t \<Rightarrow> 'k"
    and first second :: "'a"
  assumes "origin first = origin second"
    "classify (terminus first) \<noteq> classify (terminus second)"
  shows "\<not> (\<forall> a b. origin a = origin b \<longrightarrow> classify (terminus a) = classify (terminus b))"
  using assms by blast

lemma chrysostoms_comparison_can_run_by_contrast_between_divesting_and_overburdening:
  fixes divests burdens :: "'a \<Rightarrow> bool"
    and gospel avaricious :: "'a"
  assumes "divests gospel"
    "\<not> divests avaricious"
    "burdens avaricious"
  shows "divests gospel \<and> burdens avaricious \<and> gospel \<noteq> avaricious"
  using assms by metis

end
