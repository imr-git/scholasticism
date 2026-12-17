theory The_Roman_Tunic_The_Liturgical_Vestment_And_The_Work_Of_The_Artisan_Disputed
  imports Dress_And_Intention The_Signs_Of_Character_The_Measure_Of_Play_And_The_Performers_Need_Disputed
begin

datatype roman_period = Earlier_Rome | Later_Rome
datatype tunic_choice = Wears_Long_Sleeves | Omits_Long_Sleeves

fun fits_reported_custom where
 "fits_reported_custom Earlier_Rome Omits_Long_Sleeves = True"
| "fits_reported_custom Later_Rome Wears_Long_Sleeves = True"
| "fits_reported_custom _ _ = False"

lemma augustines_two_roman_customs_admit_no_single_choice_of_tunic_that_fits_both:
 "(\<forall>t. \<exists>c. fits_reported_custom t c) \<and> \<not>(\<exists>c. \<forall>t. fits_reported_custom t c)"
proof
 show "\<forall>t. \<exists>c. fits_reported_custom t c"
   by (metis fits_reported_custom.simps(1,2) roman_period.exhaust)
 show "\<not>(\<exists>c. \<forall>t. fits_reported_custom t c)"
   by (metis fits_reported_custom.simps(3,4) tunic_choice.exhaust)
qed

lemma rich_vestments_and_the_prophets_skins_do_not_measure_the_motives_for_wearing_them:
  fixes plain seeksNotice freeOfVanity :: "'a \<Rightarrow> bool"
    and display :: "'a"
  assumes "plain display"
    "seeksNotice display"
    "\<forall> a. seeksNotice a \<longrightarrow> \<not> freeOfVanity a"
  shows "\<not> (\<forall> a. plain a \<longrightarrow> freeOfVanity a)"
  by (rule plain_appearance_alone_does_not_exclude_vainglory[where plainAppearance=plain and seeksRecognition=seeksNotice and freeOfVainglory=freeOfVanity and display=display, OF assms])

lemma the_absence_of_a_separate_named_virtue_of_dress_does_not_exclude_its_relation_to_truthfulness:
  fixes attire expressesStatus truthConcern :: "'a \<Rightarrow> bool"
    and vestment :: "'a"
  assumes "attire vestment \<and> expressesStatus vestment"
    "\<forall> a. expressesStatus a \<longrightarrow> truthConcern a"
  shows "\<exists> a. attire a \<and> truthConcern a"
  using assms by blast

lemma ambroses_rule_about_ordinary_clothes_places_an_outward_use_under_the_judgment_of_honorableness:
  fixes outward honorable moral :: "'a \<Rightarrow> bool"
    and dress :: "'a"
  assumes "outward dress"
    "honorable dress"
    "\<forall> a. honorable a \<longrightarrow> moral a"
  shows "\<exists> a. outward a \<and> moral a"
  by (rule ambroses_becoming_conduct_supplies_an_outward_case_relevant_to_moral_beauty[where bodily=outward and honorable=honorable and judgedByVirtue=moral and gesture=dress, OF assms])

lemma a_common_rational_capacity_to_select_fitting_dress_does_not_require_one_garment_to_fit_all_times:
 "(\<forall>t. \<exists>c. fits_reported_custom t c) \<and> (\<forall>c. \<not>(\<forall>t. fits_reported_custom t c))"
 using augustines_two_roman_customs_admit_no_single_choice_of_tunic_that_fits_both by blast

lemma a_prophets_plain_dress_can_signify_penance_while_the_same_kind_of_plainness_serves_display:
  fixes plain seeksNotice freeOfVanity signifiesPenance :: "'a \<Rightarrow> bool"
    and display prophet :: "'a"
  assumes "plain display"
    "seeksNotice display"
    "\<forall> a. seeksNotice a \<longrightarrow> \<not> freeOfVanity a"
    "plain prophet \<and> signifiesPenance prophet"
  shows "(\<exists> a. plain a \<and> signifiesPenance a) \<and> \<not> (\<forall> a. plain a \<longrightarrow> freeOfVanity a)"
proof
 from assms(4) show "\<exists>a. plain a \<and> signifiesPenance a" by blast
 show "\<not>(\<forall>a. plain a \<longrightarrow> freeOfVanity a)"
  by (rule rich_vestments_and_the_prophets_skins_do_not_measure_the_motives_for_wearing_them[where plain=plain and seeksNotice=seeksNotice and freeOfVanity=freeOfVanity and display=display, OF assms(1-3)])
qed

lemma clothing_that_bears_witness_to_a_persons_condition_can_be_appraised_as_a_sign:
  fixes apparel represents truthConcern :: "'a \<Rightarrow> bool"
    and garment :: "'a"
  assumes "apparel garment \<and> represents garment"
    "\<forall> a. represents a \<longrightarrow> truthConcern a"
  shows "\<exists> a. apparel a \<and> truthConcern a"
  by (rule the_absence_of_a_separate_named_virtue_of_dress_does_not_exclude_its_relation_to_truthfulness[where attire=apparel and expressesStatus=represents and truthConcern=truthConcern and vestment=garment, OF assms])

lemma the_reading_of_first_peter_as_prohibiting_every_adornment_requires_an_unrestricted_scope:
  fixes adorns fittingMaritalEnd deceptiveEnd :: "'a \<Rightarrow> bool"
    and garment :: "'a"
  assumes "adorns garment"
    "fittingMaritalEnd garment"
    "\<not> deceptiveEnd garment"
  shows "\<exists> a. adorns a \<and> fittingMaritalEnd a \<and> \<not> deceptiveEnd a"
  by (rule desire_to_please_a_spouse_and_an_intention_to_deceive_differ[where outwardAdornment=adorns and fittingMaritalEnd=fittingMaritalEnd and deceptiveEnd=deceptiveEnd and clothing=garment, OF assms])

lemma cyprians_condemnation_of_falsifying_the_divine_work_requires_a_further_step_to_reach_every_change_in_appearance:
  fixes changesAppearance falsifies protectedUse :: "'a \<Rightarrow> bool"
    and caseOfIllness :: "'a"
  assumes "changesAppearance caseOfIllness \<and> protectedUse caseOfIllness"
    "\<forall> a. protectedUse a \<longrightarrow> \<not> falsifies a"
  shows "\<not> (\<forall> a. changesAppearance a \<longrightarrow> falsifies a)"
  using assms by blast

lemma deuteronomys_prohibition_does_not_by_itself_identify_every_other_departure_from_a_custom_of_dress:
  fixes departs necessary permitted :: "'a \<Rightarrow> bool"
    and caseOfNeed :: "'a"
  assumes "departs caseOfNeed \<and> necessary caseOfNeed"
    "\<forall> a. necessary a \<longrightarrow> permitted a"
  shows "\<not> (\<forall> a. departs a \<longrightarrow> \<not> permitted a)"
  using assms by blast

lemma a_lawful_possible_use_of_an_ornament_refutes_the_claim_that_every_use_of_the_artisans_work_is_wrong:
  fixes possible :: "'g \<Rightarrow> 'u \<Rightarrow> bool"
    and permitted :: "'u \<Rightarrow> bool"
    and ornament :: "'g"
    and use :: "'u"
  assumes "possible ornament use"
    "permitted use"
  shows "\<not> (\<forall> u. possible ornament u \<longrightarrow> \<not> permitted u)"
  using assms by blast

lemma the_gloss_to_first_peter_distinguishes_the_intended_recipient_and_first_timothy_adds_a_measure:
  fixes adorns excessive permitted :: "'a \<Rightarrow> bool"
    and measured immoderate :: "'a"
  assumes "adorns measured \<and> permitted measured"
    "adorns immoderate \<and> excessive immoderate"
    "\<forall> a. excessive a \<longrightarrow> \<not> permitted a"
  shows "(\<exists> a. adorns a \<and> \<not> permitted a) \<and> \<not> (\<forall> a. adorns a \<longrightarrow> \<not> permitted a)"
  using assms by blast

lemma covering_a_change_caused_by_illness_does_not_entail_the_fiction_that_a_person_naturally_has_a_further_beauty:
  fixes changesAppearance inventsBeauty protectsAfterIllness :: "'a \<Rightarrow> bool"
    and relief :: "'a"
  assumes "changesAppearance relief \<and> protectsAfterIllness relief"
    "\<forall> a. protectsAfterIllness a \<longrightarrow> \<not> inventsBeauty a"
  shows "\<not> (\<forall> a. changesAppearance a \<longrightarrow> inventsBeauty a)"
  by (rule cyprians_condemnation_of_falsifying_the_divine_work_requires_a_further_step_to_reach_every_change_in_appearance[where changesAppearance=changesAppearance and falsifies=inventsBeauty and protectedUse=protectsAfterIllness and caseOfIllness=relief, OF assms])

lemma lack_of_other_clothing_supplies_a_case_of_necessity_within_the_historical_rule_on_dress:
  fixes departs need allowed :: "'a \<Rightarrow> bool"
    and availableGarment :: "'a"
  assumes "departs availableGarment \<and> need availableGarment"
    "\<forall> a. need a \<longrightarrow> allowed a"
  shows "\<not> (\<forall> a. departs a \<longrightarrow> \<not> allowed a)"
  by (rule deuteronomys_prohibition_does_not_by_itself_identify_every_other_departure_from_a_custom_of_dress[where departs=departs and necessary=need and permitted=allowed and caseOfNeed=availableGarment, OF assms])

lemma the_availability_of_a_lawful_use_and_the_frequency_of_misuse_ask_different_questions_about_a_craft:
  fixes possible :: "'g \<Rightarrow> 'u \<Rightarrow> bool"
    and permitted :: "'u \<Rightarrow> bool"
    and oftenMisused underCivicReview :: "'g \<Rightarrow> bool"
    and ornament :: "'g"
    and use :: "'u"
  assumes "possible ornament use"
    "permitted use"
    "oftenMisused ornament"
    "\<forall> g. oftenMisused g \<longrightarrow> underCivicReview g"
  shows "\<not> (\<forall> u. possible ornament u \<longrightarrow> \<not> permitted u) \<and> underCivicReview ornament"
proof
 show "\<not>(\<forall>u. possible ornament u \<longrightarrow> \<not> permitted u)"
  by (rule a_lawful_possible_use_of_an_ornament_refutes_the_claim_that_every_use_of_the_artisans_work_is_wrong[where possible=possible and permitted=permitted and ornament=ornament and use=use, OF assms(1,2)])
 from assms(3,4) show "underCivicReview ornament" by blast
qed

end
