theory The_Profession_Of_Abraham_And_The_Interpretation_Of_Its_Sign
  imports Moral_Law Opening_The_Kingdom_And_Receiving_Baptism_Without_Insincerity
begin

lemma denying_every_relevant_resemblance_would_exclude_a_figural_relation_between_the_rites:
  fixes old newRite :: "'r"
    and figure resembles :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "\<forall> x y. figure x y \<longrightarrow> resembles x y"
    "\<not> resembles old newRite"
  shows "\<not> figure old newRite"
  using assms by blast

lemma the_figural_resemblance_can_concern_a_spiritual_effect_even_when_the_outward_forms_differ:
  fixes old newRite :: "'r"
    and outward bodilyFiguresSpiritual similarMeaning :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "\<not> outward old newRite"
    "bodilyFiguresSpiritual old newRite"
    "\<forall> x y. bodilyFiguresSpiritual x y \<longrightarrow> similarMeaning x y"
  shows "similarMeaning old newRite \<and> \<not> (\<forall> x y. similarMeaning x y \<longrightarrow> outward x y)"
  using assms by blast

lemma pauls_choice_of_the_sea_and_cloud_does_not_exclude_another_figure_unless_his_list_is_exhaustive:
  fixes sign :: "'e"
    and named figure :: "'e \<Rightarrow> bool"
  assumes "\<not> named sign"
    "\<forall> e. figure e \<longrightarrow> named e"
  shows "\<not> figure sign"
  using assms by blast

lemma the_cloud_and_sea_supply_a_figure_of_spirit_and_water_without_the_profession_characteristic_of_the_abrahamic_rite:
  fixes cloud sea covenant :: "'e"
    and figures professes :: "'e \<Rightarrow> bool"
  assumes "figures cloud \<and> figures sea"
    "\<not> professes cloud"
    "professes covenant"
  shows "(figures cloud \<and> figures sea \<and> professes covenant) \<and> \<not> (\<forall> x. figures x \<longrightarrow> professes x)"
  using assms by blast

lemma two_preparations_would_make_the_second_redundant_only_if_they_prepared_in_the_same_exhaustive_respect:
  fixes circumcision john :: "'r"
    and prepares redundant :: "'r \<Rightarrow> bool"
  assumes "prepares circumcision"
    "prepares john"
    "\<forall> x y. prepares x \<longrightarrow> prepares y \<longrightarrow> x \<noteq> y \<longrightarrow> redundant y"
    "circumcision \<noteq> john"
  shows "redundant john"
  using assms by blast

lemma preparation_by_profession_and_by_practice_supply_distinct_reasons_for_two_earlier_rites:
  fixes old john :: "'r"
    and remedial solelyPreparatory :: "'r \<Rightarrow> bool"
    and resembles :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "remedial old"
    "solelyPreparatory john"
    "\<forall> r. solelyPreparatory r \<longrightarrow> \<not> remedial r"
    "resembles john old"
  shows "(remedial old \<and> \<not> remedial john) \<and> \<not> (\<forall> r s. resembles r s \<longrightarrow> remedial s \<longrightarrow> remedial r)"
  by (rule distinguishing_the_instituted_ends_of_circumcision_and_johns_rite_blocks_an_inference_from_resemblance_to_a_common_effect[where law=old and john=john and institutedAsRemedy=remedial and solelyPreparatory=solelyPreparatory and similar=resembles, OF assms(1-4)])

lemma colossians_associates_the_earlier_sign_and_burial_in_baptism_with_a_common_christological_object:
  fixes old later christ :: "'e"
    and anticipates confesses :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "anticipates old christ"
    "confesses later christ"
  shows "\<exists> x. anticipates old x \<and> confesses later x"
  by (rule a_prospective_sign_of_faith_and_a_later_sacrament_can_have_one_object[where circumcision=old and baptism=later and christ=christ and anticipates=anticipates and confesses=confesses, OF assms(1,2)])

lemma a_permanent_need_for_faith_does_not_date_the_institution_of_one_determinate_public_sign_without_an_additional_premise:
  fixes earlier :: "'t"
    and faithRequired riteRequired :: "'t \<Rightarrow> bool"
  assumes "faithRequired earlier"
    "\<forall> t. faithRequired t \<longrightarrow> riteRequired t"
  shows "riteRequired earlier"
  using assms by blast

lemma the_earlier_faith_can_be_professed_without_the_later_fixed_sign_on_aquinass_account_of_the_ages:
  fixes earlier :: "'p"
    and hasRemedy circumcised instituted :: "'p \<Rightarrow> bool"
  assumes "hasRemedy earlier"
    "\<not> instituted earlier"
    "\<forall> p. circumcised p \<longrightarrow> instituted p"
  shows "\<exists> p. hasRemedy p \<and> \<not> circumcised p"
  by (rule a_remedy_before_circumcision_exceeds_the_later_rite[where early=earlier and hasRemedy=hasRemedy and circumcised=circumcised and riteInstituted=instituted, OF assms(1-3)])

lemma the_obligation_to_observe_the_law_in_galatians_fixes_the_date_of_the_sign_only_if_its_earlier_uses_are_excluded:
  fixes abraham :: "'t"
    and lawDelivered signInstituted :: "'t \<Rightarrow> bool"
  assumes "\<not> lawDelivered abraham"
    "\<forall> t. signInstituted t \<longrightarrow> lawDelivered t"
  shows "\<not> signInstituted abraham"
  using assms by blast

lemma the_common_end_of_public_law_and_augustines_visible_bonds_explain_a_sign_gathering_the_people_before_mosaic_legislation:
  fixes law :: "'l"
    and stage :: "'t"
    and precept sharedEnd publicGood :: "'l \<Rightarrow> bool"
    and promulgated gathered alreadyJoinedBySign :: "'t \<Rightarrow> bool"
  assumes "precept law"
    "\<forall> l. precept l \<longrightarrow> sharedEnd l"
    "\<forall> l. sharedEnd l \<longrightarrow> publicGood l"
    "promulgated stage"
    "publicGood law \<longrightarrow> (\<forall> t. promulgated t \<longrightarrow> gathered t)"
    "\<forall> t. gathered t \<longrightarrow> alreadyJoinedBySign t"
  shows "publicGood law \<and> alreadyJoinedBySign stage"
proof -
  have good: "publicGood law" by (rule particular_laws_receive_their_character_from_the_common_good[where l=law and particularLaw=precept and participatesInCommonEnd=sharedEnd and commonGood=publicGood, OF assms(1-3)])
  have prior: "\<forall>t. promulgated t \<longrightarrow> gathered t" using assms(5) good by blast
  have bond: "\<forall>t. promulgated t \<longrightarrow> alreadyJoinedBySign t" by (rule augustines_account_of_visible_signs_in_a_religious_community_yields_a_condition_on_membership[where inCommunity=gathered and joinedBySigns=alreadyJoinedBySign and savedInOrder=promulgated, OF prior assms(6)])
  show ?thesis using good bond assms(4) by blast
qed

lemma a_universal_mission_implies_a_universal_range_for_its_figure_only_on_a_scope_preservation_premise:
  fixes newMission oldSign :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. newMission p"
    "\<forall> p. newMission p \<longrightarrow> oldSign p"
  shows "\<forall> p. oldSign p"
  using assms by blast

lemma a_figure_assigned_to_the_people_of_the_promised_line_can_signify_a_fulfillment_offered_to_other_peoples:
  fixes another :: "'p"
    and ancestral assignedOld offeredNew :: "'p \<Rightarrow> bool"
  assumes "\<not> ancestral another"
    "\<forall> p. assignedOld p \<longrightarrow> ancestral p"
    "\<forall> p. offeredNew p"
  shows "offeredNew another \<and> \<not> assignedOld another"
  using assms by blast

lemma the_inclusion_of_both_sexes_in_christ_requires_identical_recipients_of_the_figure_only_if_the_figure_matches_the_fulfillment_in_every_respect:
  fixes woman :: "'p"
    and sharesSpiritual assignedFigure :: "'p \<Rightarrow> bool"
  assumes "sharesSpiritual woman"
    "\<forall> p. sharesSpiritual p \<longrightarrow> assignedFigure p"
  shows "assignedFigure woman"
  using assms by blast

lemma women_and_children_outside_the_earlier_personal_rite_show_that_its_range_does_not_exhaust_participation_in_the_remedy:
  fixes child woman :: "'p"
    and instituted circumcised ownFaith parentalFaith remedy :: "'p \<Rightarrow> bool"
  assumes "\<not> instituted child \<and> parentalFaith child"
    "ownFaith woman \<and> \<not> circumcised woman"
    "\<forall> p. parentalFaith p \<longrightarrow> remedy p"
    "\<forall> p. ownFaith p \<longrightarrow> remedy p"
    "\<forall> p. circumcised p \<longrightarrow> instituted p"
  shows "(parentalFaith child \<and> remedy child \<and> \<not> circumcised child) \<and> (ownFaith woman \<and> remedy woman \<and> \<not> circumcised woman) \<and> (\<exists> p. remedy p \<and> \<not> circumcised p)"
  by (rule the_earlier_child_and_the_adult_woman_distinguish_parental_faith_and_ones_own_faith_from_personal_circumcision[where child=child and adult=woman and priorInstitution=instituted and circumcised=circumcised and ownFaithWork=ownFaith and parentalFaith=parentalFaith and remedy=remedy, OF assms(1-5)])

lemma the_revealed_institution_and_the_identification_of_abraham_as_recipient_supply_distinct_premises_of_fittingness:
  fixes abraham :: "'p"
    and faith promise fitting :: "'p \<Rightarrow> bool"
  assumes "faith abraham"
    "promise abraham"
    "\<forall> p. faith p \<longrightarrow> promise p \<longrightarrow> fitting p"
  shows "fitting abraham"
  by (rule a_sign_of_faith_can_be_assigned_to_the_patron_of_the_promised_line[where abraham=abraham and exemplarOfFaith=faith and receivesPromise=promise and fittingRecipientOfSign=fitting, OF assms(1-3)])

lemma the_objectors_placement_deduction_presupposes_that_a_sign_must_indicate_the_faculty_by_which_faith_is_exercised:
  fixes mental generative :: "'s"
    and fitting :: "'s \<Rightarrow> bool"
  assumes "generative \<noteq> mental"
    "\<forall> s. fitting s \<longrightarrow> s = mental"
  shows "\<not> fitting generative"
  using assms by blast

lemma the_promised_lineage_and_the_inherited_condition_give_two_grounds_for_the_meaning_of_the_covenantal_sign:
  fixes sign :: "'s"
    and recallsPromise representsInheritance aptForFaith aptForRemedy :: "'s \<Rightarrow> bool"
  assumes "recallsPromise sign \<and> representsInheritance sign"
    "\<forall> s. recallsPromise s \<longrightarrow> aptForFaith s"
    "\<forall> s. representsInheritance s \<longrightarrow> aptForRemedy s"
  shows "aptForFaith sign \<and> aptForRemedy sign"
  using assms by blast

lemma common_usage_decides_a_ritual_requirement_only_if_the_most_common_feature_is_required:
  fixes cited ordinary :: "'f"
    and required :: "'f \<Rightarrow> bool"
  assumes "cited \<noteq> ordinary"
    "\<forall> f. required f \<longrightarrow> f = ordinary"
  shows "\<not> required cited"
  using assms by blast

lemma a_feature_attested_in_scriptural_examples_cannot_be_inferred_to_be_a_universal_precept:
  fixes feature :: "'f"
    and attested typological commanded :: "'f \<Rightarrow> bool"
  assumes "attested feature \<and> typological feature"
    "\<not> commanded feature"
  shows "(attested feature \<and> typological feature) \<and> \<not> (\<forall> f. attested f \<longrightarrow> commanded f)"
  using assms by blast

lemma the_same_remedial_purpose_would_transfer_a_later_calendrical_rule_only_if_purpose_fixed_timing:
  fixes old baptism :: "'r"
    and commonPurpose :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and fixedDay :: "'r \<Rightarrow> bool"
  assumes "commonPurpose old baptism"
    "\<not> fixedDay baptism"
    "\<forall> x y. commonPurpose x y \<longrightarrow> fixedDay x \<longrightarrow> fixedDay y"
  shows "\<not> fixedDay old"
  using assms by blast

lemma the_eighth_day_can_be_obligatory_under_the_precept_without_its_observance_being_necessary_to_later_validity:
  fixes delayed :: "'e"
    and timely valid missed :: "'e \<Rightarrow> bool"
  assumes "missed delayed \<and> valid delayed"
    "\<forall> e. missed e \<longrightarrow> \<not> timely e"
  shows "(valid delayed \<and> \<not> timely delayed) \<and> \<not> (\<forall> e. valid e \<longrightarrow> timely e)"
  using assms by blast

lemma the_gloss_describes_an_established_rite_while_its_fittingness_depends_upon_institution_by_wisdom:
  fixes rite :: "'e"
    and instituted chosen fitting :: "'e \<Rightarrow> bool"
  assumes "instituted rite"
    "chosen rite"
    "\<forall> r. instituted r \<longrightarrow> chosen r \<longrightarrow> fitting r"
  shows "fitting rite"
  by (rule the_general_argument_for_the_rites_fittingness_depends_on_divine_institution[where rite=rite and institutedByWisdom=instituted and chosenAsSign=chosen and fitting=fitting, OF assms(1-3)])

lemma the_same_abrahamic_sign_can_refer_to_the_current_removal_of_guilt_and_future_restoration_from_bodily_penalties:
  fixes rite :: "'s"
    and present future :: "'r"
    and signifies :: "'s \<Rightarrow> 'r \<Rightarrow> bool"
    and nowGiven :: "'r \<Rightarrow> bool"
  assumes "signifies rite present"
    "signifies rite future"
    "nowGiven present"
    "\<not> nowGiven future"
  shows "\<exists> x y. x \<noteq> y \<and> signifies rite x \<and> signifies rite y"
  by (rule one_circumcision_can_figure_present_spiritual_and_future_bodily_healing[where rite=rite and present=present and future=future and signifies=signifies and accomplishedNow=nowGiven, OF assms(1-4)])

end
