theory Aquinas_SupplementPossibleAndImmediateVision
  imports Aquinas_SupplementKindsOfIncorruptibility Aquinas_Vision Lombard_First_Creation_Arguments
begin

lemma an_angelic_upper_bound_rules_out_human_vision_if_john_is_read_to_exclude_vision_by_every_angel:
  fixes saint angel :: "'kind"
    and sees :: "'kind \<Rightarrow> bool"
  assumes "\<not> sees angel"
    "sees saint \<longrightarrow> sees angel"
  shows "\<not> sees saint"
  using assms by auto

lemma excluding_the_infinite_from_knowledge_follows_if_every_known_object_is_bounded_by_a_genus:
  fixes god :: "'kind"
    and known inGenus bounded :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. known k \<longrightarrow> inGenus k"
    "\<forall> k. inGenus k \<longrightarrow> bounded k"
    "\<not> bounded god"
  shows "\<not> known god"
  using assms by auto

lemma an_essential_vision_would_contradict_union_as_unknown_if_the_restriction_covered_every_state:
  fixes blessed :: "'kind"
    and sees known :: "'kind \<Rightarrow> bool"
  assumes "\<not> known blessed"
    "\<forall> k. sees k \<longrightarrow> known k"
  shows "\<not> sees blessed"
  using assms by auto

lemma a_conception_restricted_to_divine_effects_cannot_itself_be_direct_apprehension_of_its_cause:
  fixes candidate effectOnly direct :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. candidate k \<longrightarrow> effectOnly k"
    "\<forall> k. effectOnly k \<longrightarrow> \<not> direct k"
  shows "\<forall> k. candidate k \<longrightarrow> \<not> direct k"
  using assms by auto

lemma excessive_brightness_in_both_states_excludes_vision_only_if_its_effect_is_identical_in_both:
  fixes now thenState :: "nat"
    and exceeds sees :: "nat \<Rightarrow> bool"
  assumes "exceeds now \<and> exceeds thenState"
    "\<forall> n. exceeds n \<longrightarrow> \<not> sees n"
  shows "\<not> sees now \<and> \<not> sees thenState"
  using assms by auto

lemma no_fixed_ratio_between_finite_and_infinite_rules_out_vision_if_every_vision_requires_that_ratio:
  fixes hasRatio sees :: "bool"
  assumes "\<not> hasRatio"
    "sees \<longrightarrow> hasRatio"
  shows "\<not> sees"
  using assms by auto

lemma inability_to_cross_a_distance_in_nature_transfers_only_when_that_metric_orders_epistemic_aptitude:
  fixes intellectDistance senseDistance :: "nat"
    and intellectSees senseSees :: "bool"
  assumes "senseDistance < intellectDistance"
    "senseDistance < intellectDistance \<longrightarrow> intellectSees \<longrightarrow> senseSees"
    "\<not> senseSees"
  shows "\<not> intellectSees"
  using assms by auto

lemma eliminating_both_a_substantial_union_and_an_adequate_created_image_appears_to_exhaust_the_means_only_under_the_initial_dichotomy:
  fixes direct substantialUnion adequateImpression effectOnly :: "bool"
  assumes "direct \<longrightarrow> substantialUnion \<or> adequateImpression"
    "\<not> substantialUnion"
    "adequateImpression \<longrightarrow> effectOnly"
    "direct \<longrightarrow> \<not> effectOnly"
  shows "\<not> direct"
  using assms by auto

lemma an_impression_that_fails_to_preserve_specific_content_cannot_be_the_medium_of_direct_vision_under_the_objects_identity_condition:
  fixes impressed adequate mediates :: "'kind \<Rightarrow> bool"
    and direct :: "bool"
  assumes "direct \<longrightarrow> (\<exists> k. impressed k \<and> mediates k)"
    "\<forall> k. impressed k \<longrightarrow> \<not> adequate k"
    "\<forall> k. mediates k \<longrightarrow> adequate k"
  shows "\<not> direct"
  using assms by auto

lemma reading_unity_between_knower_and_object_as_identity_of_substance_excludes_a_created_intellect:
  fixes subject god :: "'kind"
    and understands :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "subject \<noteq> god"
    "\<forall> x y. understands x y \<longrightarrow> x = y"
  shows "\<not> understands subject god"
  using assms by auto

lemma a_universal_negation_of_whatness_knowledge_excludes_essential_vision:
  fixes essentialVision knowsWhat :: "bool"
  assumes "\<not> knowsWhat"
    "essentialVision \<longrightarrow> knowsWhat"
  shows "\<not> essentialVision"
  using assms by auto

lemma treating_all_infinity_as_indeterminacy_would_make_an_infinite_object_unknowable:
  fixes god :: "'kind"
    and infinite determinate known :: "'kind \<Rightarrow> bool"
  assumes "infinite god"
    "\<forall> k. infinite k \<longrightarrow> \<not> determinate k"
    "\<forall> k. known k \<longrightarrow> determinate k"
  shows "\<not> known god"
  using assms by auto

lemma the_immutability_of_an_intrinsic_attribute_excludes_future_sight_if_invisibility_is_intrinsic_in_that_same_unrestricted_sense:
  fixes future :: "'kind"
    and intrinsicallyInvisible sees :: "'kind \<Rightarrow> bool"
  assumes "intrinsicallyInvisible future"
    "\<forall> k. intrinsicallyInvisible k \<longrightarrow> \<not> sees k"
  shows "\<not> sees future"
  using assms by auto

lemma an_inequality_of_the_knowers_mode_and_the_things_mode_excludes_vision_only_if_the_two_must_coincide:
  fixes divineMode finiteMode :: "'kind"
    and seesAsItIs :: "bool"
  assumes "finiteMode \<noteq> divineMode"
    "seesAsItIs \<longrightarrow> finiteMode = divineMode"
  shows "\<not> seesAsItIs"
  using assms by auto

lemma the_light_of_glory_excludes_immediacy_only_if_an_enabling_light_is_an_intervening_representation:
  fixes light representation immediate :: "bool"
  assumes "light"
    "light \<longrightarrow> representation"
    "representation \<longrightarrow> \<not> immediate"
  shows "\<not> immediate"
  using assms by auto

lemma the_face_to_face_analogy_transfers_a_created_likeness_only_if_bodily_and_divine_objects_share_the_same_means_of_presence:
  fixes humanFace divineFace byImage direct :: "bool"
  assumes "humanFace"
    "divineFace"
    "humanFace \<longrightarrow> divineFace \<longrightarrow> byImage"
    "byImage \<longrightarrow> \<not> direct"
  shows "\<not> direct"
  using assms by auto

lemma pauls_promise_of_face_to_face_vision_implies_essential_vision_under_the_articles_reading_of_the_contrast:
  fixes saint :: "'kind"
    and faceToFace essential :: "'kind \<Rightarrow> bool"
  assumes "faceToFace saint"
    "\<forall> k. faceToFace k \<longrightarrow> essential k"
  shows "\<exists> k. essential k"
  using assms by auto

lemma the_promise_of_seeing_him_as_he_is_gives_more_than_an_inference_from_an_external_effect:
  fixes act :: "'kind"
    and asHeIs effectAlone :: "'kind \<Rightarrow> bool"
  assumes "asHeIs act"
    "\<forall> k. asHeIs k \<longrightarrow> \<not> effectAlone k"
  shows "asHeIs act \<and> \<not> effectAlone act"
  using assms by auto

lemma the_gloss_on_delivery_of_the_kingdom_connects_purity_beatitude_and_sight_of_the_trinity:
  fixes blessed :: "'kind"
    and receives seesTrinity pure :: "'kind \<Rightarrow> bool"
  assumes "receives blessed"
    "\<forall> k. receives k \<longrightarrow> seesTrinity k"
    "\<forall> k. receives k \<longrightarrow> pure k"
  shows "seesTrinity blessed \<and> pure blessed"
  using assms by auto

lemma the_object_of_the_promised_self_manifestation_is_the_one_who_makes_the_promise:
  fixes saint christ :: "'person"
    and loves manifests sees :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "loves saint christ"
    "\<forall> p. loves p christ \<longrightarrow> manifests christ p"
    "\<forall> p q. manifests p q \<longrightarrow> sees q p"
  shows "sees saint christ"
  using assms(1) assms(2)[rule_format, where p=saint] assms(3)[rule_format, where p=christ and q=saint] by blast

lemma the_identity_of_divine_splendor_and_nature_defeats_the_proposed_exclusion_of_nature_from_vision:
  fixes splendor nature :: "'kind"
    and seen :: "'kind \<Rightarrow> bool"
  assumes "splendor = nature"
    "seen splendor"
  shows "seen nature"
  using assms by auto

lemma a_common_desire_that_cannot_be_wholly_frustrated_has_at_least_one_fulfilled_instance:
  fixes saint desires sees :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. saint p \<longrightarrow> desires p"
    "\<not> (\<forall> p. saint p \<longrightarrow> \<not> sees p)"
  shows "\<exists> p. saint p \<and> desires p \<and> sees p"
  using assms by blast

lemma the_object_perfecting_final_intellectual_activity_is_god_under_the_principle_joining_final_perfection_to_first_cause:
  fixes god object :: "'kind"
    and perfects firstCause seen :: "'kind \<Rightarrow> bool"
  assumes "perfects object \<and> seen object"
    "\<forall> k. perfects k \<longrightarrow> firstCause k"
    "\<forall> k. firstCause k \<longrightarrow> k = god"
  shows "seen god"
  using assms by auto

lemma removing_imaginative_individuation_does_not_identify_an_abstracted_nature_with_a_separate_nature:
  fixes abstracted separated :: "'kind"
    and specific :: "'kind \<Rightarrow> nat"
    and shared terminal :: "'kind \<Rightarrow> bool"
  assumes "shared abstracted \<and> terminal abstracted"
    "specific abstracted \<noteq> specific separated"
  shows "shared abstracted \<and> terminal abstracted \<and> abstracted \<noteq> separated"
  using assms by auto

lemma agreement_in_a_remote_genus_does_not_identify_the_specific_nature_of_the_separate_object:
  fixes first second :: "'kind"
    and genus species :: "'kind \<Rightarrow> nat"
  assumes "genus first = genus second"
    "species first \<noteq> species second"
  shows "\<not> (\<forall> x y. genus x = genus y \<longrightarrow> species x = species y)"
  using assms by blast

lemma a_created_impression_lacking_specific_adequacy_cannot_mediate_the_vision_of_divine_essence:
  fixes image :: "'kind"
    and created represents finiteMode visionsThrough :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. created k \<longrightarrow> finiteMode k"
    "\<forall> k. finiteMode k \<longrightarrow> \<not> represents k"
    "\<forall> k. visionsThrough k \<longrightarrow> represents k"
    "created image"
  shows "\<not> visionsThrough image"
  using no_created_species_suffices_for_vision[where created=created and represents=represents and finiteMode=finiteMode and visionsThrough=visionsThrough, OF assms(1,2,3)] assms(4) by blast

lemma the_immediate_intellectual_form_is_identified_with_the_essence_when_every_alternative_is_an_inadequate_representation:
  fixes essence :: "'kind"
    and determines adequate :: "'kind \<Rightarrow> bool"
  assumes "\<exists> k. determines k"
    "\<forall> k. determines k \<longrightarrow> adequate k"
    "\<forall> k. k \<noteq> essence \<longrightarrow> \<not> adequate k"
  shows "determines essence"
  using assms by metis

lemma lombards_body_soul_example_refutes_an_objection_from_disparity_alone_to_beatific_union:
  fixes soul body :: "'kind"
    and unequal united :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "unequal soul body"
    "united soul body"
  shows "\<not> (\<forall> x y. unequal x y \<longrightarrow> \<not> united x y)"
  using a_union_of_unequal_natures_defeats_inequality_as_a_bar_to_all_union[where soul=soul and body=body and unequal=unequal and united=united, OF assms] .

lemma a_blessed_created_knower_can_see_without_the_comprehension_excluded_by_chrysostoms_reading:
  fixes saint :: "'person"
    and created comprehends unlimitedLight sees :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. created p \<longrightarrow> \<not> unlimitedLight p"
    "\<forall> p. comprehends p \<longrightarrow> unlimitedLight p"
    "created saint \<and> sees saint"
  shows "sees saint \<and> \<not> comprehends saint"
  using vision_falls_short_of_comprehension[where created=created and comprehends=comprehends and unlimitedLight=unlimitedLight, OF assms(1,2)] assms(3) by blast

lemma two_knowers_can_share_an_intelligible_object_and_differ_in_the_efficacy_of_their_knowledge:
  fixes god blessed :: "'person"
    and essence :: "'kind"
    and objectOf :: "'person \<Rightarrow> 'kind"
    and acuity :: "'person \<Rightarrow> nat"
  assumes "objectOf god = essence \<and> objectOf blessed = essence"
    "acuity blessed < acuity god"
  shows "objectOf blessed = objectOf god \<and> acuity blessed \<noteq> acuity god"
  using assms by auto

lemma a_limit_on_every_created_form_in_the_present_state_does_not_extend_to_the_uncreated_form_of_future_vision:
  fixes essence :: "'kind"
    and created adequate :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. created k \<longrightarrow> \<not> adequate k"
    "adequate essence"
  shows "\<not> created essence \<and> (\<exists> k. adequate k)"
  using assms by auto

lemma an_impression_of_light_can_reveal_an_effect_without_identifying_the_impression_with_its_source:
  fixes impression essence :: "'kind"
    and effect :: "'kind \<Rightarrow> bool"
  assumes "effect impression"
    "\<not> effect essence"
  shows "impression \<noteq> essence"
  using assms by auto

lemma the_essence_cannot_exceed_itself_as_the_form_of_vision_in_the_same_strict_order:
  fixes essence futureForm :: "'kind"
    and rank :: "'kind \<Rightarrow> nat"
  assumes "futureForm = essence"
  shows "\<not> rank futureForm < rank essence"
  using assms by simp

lemma equal_cognitive_measure_is_stronger_than_the_relation_needed_for_apprehension:
  fixes power intelligibility :: "nat"
    and fit sees comprehends :: "bool"
  assumes "power < intelligibility"
    "fit \<and> sees"
    "comprehends \<longrightarrow> power = intelligibility"
  shows "(fit \<and> sees) \<and> \<not> comprehends"
  using assms by auto

lemma visual_indistinguishability_of_red_objects_can_cut_across_different_tastes:
  fixes honey gall :: "'kind"
    and red sweet :: "'kind \<Rightarrow> bool"
  assumes "red honey \<and> red gall"
    "sweet honey \<and> \<not> sweet gall"
  shows "(\<exists> x y. red x \<and> red y \<and> sweet x \<and> \<not> sweet y) \<and> honey \<noteq> gall"
  using assms by auto

lemma a_form_common_to_one_act_of_understanding_does_not_require_identity_of_the_substantial_subjects:
  fixes mind essence :: "'kind"
    and joinedInAct :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "joinedInAct mind essence"
    "mind \<noteq> essence"
  shows "\<not> (\<forall> x y. joinedInAct x y \<longrightarrow> x = y)"
  using assms by blast

lemma calling_the_act_of_speculative_knowledge_an_accident_does_not_make_its_object_or_determining_form_an_accident:
  fixes act essence :: "'kind"
    and accidental determines :: "'kind \<Rightarrow> bool"
  assumes "accidental act"
    "determines essence \<and> \<not> accidental essence"
  shows "act \<noteq> essence \<and> \<not> (\<forall> k. determines k \<longrightarrow> accidental k)"
  using assms by auto

lemma a_subject_remaining_identical_through_two_intelligible_contents_cannot_be_substantially_identical_with_each_content:
  fixes subject first second :: "'kind"
  assumes "first \<noteq> second"
  shows "\<not> (subject = first \<and> subject = second)"
  using assms by auto

lemma the_ignorance_of_whatness_in_the_way_does_not_exclude_knowing_in_a_different_state:
  shows "\<exists>knows::nat \<Rightarrow> bool. \<not> knows 0 \<and> knows 1"
  by (rule exI[where x="\<lambda>n::nat. n=1"], simp)

lemma infinity_by_lack_of_determination_and_infinity_by_freedom_from_material_limitation_have_different_consequences:
  fixes god matter :: "'kind"
    and lacksCompletion lacksLimit intelligible :: "'kind \<Rightarrow> bool"
  assumes "lacksCompletion matter \<and> \<not> intelligible matter"
    "lacksLimit god \<and> intelligible god"
  shows "\<not> (\<forall> k. lacksLimit k \<longrightarrow> \<not> intelligible k) \<and> matter \<noteq> god"
  using assms by auto

lemma a_change_in_the_knower_can_change_sight_without_altering_the_object:
  fixes now later :: "nat"
    and god :: "'kind"
    and objectAt :: "nat \<Rightarrow> 'kind"
    and sees :: "nat \<Rightarrow> bool"
  assumes "objectAt now = god \<and> objectAt later = god"
    "\<not> sees now \<and> sees later"
  shows "objectAt now = objectAt later \<and> now \<noteq> later"
  using assms by auto

lemma truth_about_the_objects_mode_does_not_equate_the_knowers_grasp_with_the_objects_knowability:
  fixes apprehended actual :: "'kind"
    and power knowability :: "nat"
  assumes "apprehended = actual"
    "power < knowability"
  shows "apprehended = actual \<and> power \<noteq> knowability"
  using assms by auto

lemma the_light_enabling_a_direct_act_can_be_present_without_a_created_image_interposed_between_knower_and_object:
  fixes saint :: "'person"
    and created sees beyond :: "'person \<Rightarrow> bool"
    and gift light :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and interposed :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p. created p \<longrightarrow> beyond p"
    "\<forall> p. sees p \<longrightarrow> beyond p \<longrightarrow> (\<exists> k. gift p k)"
    "\<forall> p k. gift p k \<longrightarrow> light p k"
    "created saint \<and> sees saint"
    "\<forall> k. light saint k \<longrightarrow> \<not> interposed k"
  shows "\<exists> k. gift saint k \<and> light saint k \<and> \<not> interposed k"
  using vision_requires_superadded_light[where created=created and sees=sees and beyond=beyond and gift=gift and light=light, OF assms(1,2,3)] assms(4,5) by blast

lemma directness_is_relative_to_what_can_be_joined_to_the_power_for_the_object_in_question:
  fixes face god :: "'kind"
    and immediate byLikeness :: "'kind \<Rightarrow> bool"
  assumes "immediate face \<and> byLikeness face"
    "immediate god \<and> \<not> byLikeness god"
  shows "(\<exists> k. immediate k \<and> byLikeness k) \<and> \<not> (\<forall> k. immediate k \<longrightarrow> byLikeness k)"
  using assms by auto

end
