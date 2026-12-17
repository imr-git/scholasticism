theory Alms_Requests_And_The_Interpretation_Of_An_Outward_Sign_Disputed
  imports A_Delegated_Ministry_Business_For_A_Neighbor_And_Work_For_Support_Disputed
begin

lemma when_others_cannot_be_supported_in_any_other_way_a_person_with_means_may_have_both_to_refrain_from_receiving_and_to_give:
  fixes hasMeans mustGive mustRefrain :: "'p \<Rightarrow> bool"
    and person :: "'p"
    and noOtherRelief :: "bool"
  assumes "hasMeans person"
    "noOtherRelief"
    "noOtherRelief \<longrightarrow> (\<forall> p. hasMeans p \<longrightarrow> mustRefrain p \<and> mustGive p)"
  shows "mustRefrain person \<and> mustGive person"
  using assms by blast

lemma the_emergency_scope_of_the_widows_example_entails_both_priority_for_the_poor_and_help_from_available_means:
  fixes hasMeans mustGive mustRefrain :: "'p \<Rightarrow> bool"
    and person :: "'p"
    and noOtherRelief :: "bool"
  assumes "hasMeans person"
    "noOtherRelief"
    "noOtherRelief \<longrightarrow> (\<forall> p. hasMeans p \<longrightarrow> mustRefrain p \<and> mustGive p)"
  shows "mustRefrain person \<and> mustGive person"
  by (rule when_others_cannot_be_supported_in_any_other_way_a_person_with_means_may_have_both_to_refrain_from_receiving_and_to_give[where hasMeans=hasMeans and mustGive=mustGive and mustRefrain=mustRefrain and person=person and noOtherRelief=noOtherRelief, OF assms])

lemma a_commissioned_religious_can_fall_within_the_class_whose_labors_the_faithful_support:
  fixes professed commissioned authorized entitled :: "'p \<Rightarrow> bool"
    and preacher :: "'p"
  assumes "professed preacher"
    "commissioned preacher"
    "\<forall> p. commissioned p \<longrightarrow> authorized p"
    "\<forall> p. authorized p \<longrightarrow> entitled p"
  shows "\<exists> p. professed p \<and> entitled p"
proof -
  have worker: "\<exists>p. professed p \<and> authorized p"
    by (rule profession_leaves_the_question_of_jurisdiction_to_a_further_authorization[where professed=professed and commissioned=commissioned and authorized=authorized and minister=preacher, OF assms(1-3)])
  from worker assms(4) show ?thesis by blast
qed

lemma serving_those_who_preach_and_preaching_by_commission_can_supply_two_distinct_cases_of_support:
  fixes commissioned assists entitled :: "'p \<Rightarrow> bool"
    and preacher helper :: "'p"
  assumes "commissioned preacher"
    "assists helper \<and> \<not> commissioned helper"
    "\<forall> p. commissioned p \<longrightarrow> entitled p"
    "\<forall> p. assists p \<longrightarrow> entitled p"
  shows "entitled preacher \<and> entitled helper \<and> \<not> (\<forall> p. entitled p \<longrightarrow> commissioned p)"
  using assms by blast

lemma a_ceteris_paribus_comparison_of_giving_and_receiving_does_not_rank_two_whole_lives_with_different_gifts:
  fixes outcome :: "'a \<Rightarrow> nat"
    and relinquishesAll givesPart :: "'a"
  assumes "outcome relinquishesAll = 10 - 1"
    "outcome givesPart = 3"
  shows "outcome givesPart < outcome relinquishesAll"
  using assms by simp

lemma a_small_reception_after_a_large_gift_can_leave_a_larger_net_gift_than_an_unaccompanied_smaller_donation:
  fixes outcome :: "'a \<Rightarrow> nat"
    and relinquishesAll givesPart :: "'a"
  assumes "outcome relinquishesAll = 10 - 1"
    "outcome givesPart = 3"
  shows "outcome givesPart < outcome relinquishesAll"
  by (rule a_ceteris_paribus_comparison_of_giving_and_receiving_does_not_rank_two_whole_lives_with_different_gifts[where outcome=outcome and relinquishesAll=relinquishesAll and givesPart=givesPart, OF assms])

lemma warnings_about_gifts_for_gain_do_not_extend_without_a_further_premise_to_every_gift_of_support:
  fixes enrich owed useful gratuitousRisk :: "'a \<Rightarrow> bool"
    and support :: "'a"
  assumes "\<not> enrich support \<and> owed support"
    "\<forall> a. gratuitousRisk a \<longrightarrow> enrich a \<or> (\<not> owed a \<and> \<not> useful a)"
  shows "\<not> gratuitousRisk support"
  using assms by blast

lemma being_entitled_to_the_gift_and_seeking_no_enrichment_excludes_the_two_stated_grounds_of_the_warning:
  fixes enrich owed useful gratuitousRisk :: "'a \<Rightarrow> bool"
    and support :: "'a"
  assumes "\<not> enrich support \<and> owed support"
    "\<forall> a. gratuitousRisk a \<longrightarrow> enrich a \<or> (\<not> owed a \<and> \<not> useful a)"
  shows "\<not> gratuitousRisk support"
  by (rule warnings_about_gifts_for_gain_do_not_extend_without_a_further_premise_to_every_gift_of_support[where enrich=enrich and owed=owed and useful=useful and gratuitousRisk=gratuitousRisk and support=support, OF assms])

lemma pauls_waiver_to_spare_the_weak_requires_a_distinction_between_scandal_from_weakness_and_hostility_to_a_manifest_good:
  fixes evident weakOffense hostility :: "'a \<Rightarrow> bool"
    and evidentCase obscureCase :: "'a"
  assumes "evident evidentCase"
    "hostility evidentCase"
    "weakOffense obscureCase"
    "\<forall> a. evident a \<longrightarrow> \<not> weakOffense a"
  shows "hostility evidentCase \<and> \<not> weakOffense evidentCase \<and> weakOffense obscureCase"
  using assms by blast

lemma manifest_need_and_utility_change_the_relevance_of_the_weak_observers_offense_to_the_reception_of_alms:
  fixes evident weakOffense hostility :: "'a \<Rightarrow> bool"
    and evidentCase obscureCase :: "'a"
  assumes "evident evidentCase"
    "hostility evidentCase"
    "weakOffense obscureCase"
    "\<forall> a. evident a \<longrightarrow> \<not> weakOffense a"
  shows "hostility evidentCase \<and> \<not> weakOffense evidentCase \<and> weakOffense obscureCase"
  by (rule pauls_waiver_to_spare_the_weak_requires_a_distinction_between_scandal_from_weakness_and_hostility_to_a_manifest_good[where evident=evident and weakOffense=weakOffense and hostility=hostility and evidentCase=evidentCase and obscureCase=obscureCase, OF assms])

lemma gregorys_account_of_benedict_being_supported_by_romanus_supplies_a_case_outside_the_proposed_universal_prohibition:
  fixes able receives supportedLawfully :: "'p \<Rightarrow> bool"
    and benedict :: "'p"
  assumes "able benedict \<and> receives benedict"
    "supportedLawfully benedict"
  shows "\<not> (\<forall> p. able p \<longrightarrow> receives p \<longrightarrow> \<not> supportedLawfully p)"
  using assms by blast

lemma augustines_case_of_feigned_holiness_for_gain_does_not_classify_every_request_for_assistance:
  fixes asks forGain condemnedForGain :: "'a \<Rightarrow> bool"
    and sham studyGrant :: "'a"
  assumes "asks sham \<and> forGain sham"
    "asks studyGrant \<and> \<not> forGain studyGrant"
    "\<forall> a. condemnedForGain a \<longleftrightarrow> asks a \<and> forGain a"
  shows "condemnedForGain sham \<and> \<not> condemnedForGain studyGrant"
  using assms by blast

lemma a_request_for_a_useful_work_can_lie_outside_augustines_specific_condemnation_of_gainful_hypocrisy:
  fixes asks forGain condemnedForGain :: "'a \<Rightarrow> bool"
    and sham studyGrant :: "'a"
  assumes "asks sham \<and> forGain sham"
    "asks studyGrant \<and> \<not> forGain studyGrant"
    "\<forall> a. condemnedForGain a \<longleftrightarrow> asks a \<and> forGain a"
  shows "condemnedForGain sham \<and> \<not> condemnedForGain studyGrant"
  by (rule augustines_case_of_feigned_holiness_for_gain_does_not_classify_every_request_for_assistance[where asks=asks and forGain=forGain and condemnedForGain=condemnedForGain and sham=sham and studyGrant=studyGrant, OF assms])

lemma the_two_thessalonian_glosses_address_covetous_requesting_and_idleness_under_different_conditions:
  fixes covets useful idle censured :: "'a \<Rightarrow> bool"
    and work :: "'a"
  assumes "useful work \<and> \<not> covets work"
    "\<forall> a. useful a \<longrightarrow> \<not> idle a"
    "\<forall> a. censured a \<longrightarrow> covets a \<or> idle a"
  shows "\<not> idle work \<and> \<not> censured work"
  using assms by blast

lemma a_useful_and_uncovetous_request_falls_outside_both_the_cited_grounds_of_blame:
  fixes covets useful idle censured :: "'a \<Rightarrow> bool"
    and work :: "'a"
  assumes "useful work \<and> \<not> covets work"
    "\<forall> a. useful a \<longrightarrow> \<not> idle a"
    "\<forall> a. censured a \<longrightarrow> covets a \<or> idle a"
  shows "\<not> idle work \<and> \<not> censured work"
  by (rule the_two_thessalonian_glosses_address_covetous_requesting_and_idleness_under_different_conditions[where covets=covets and useful=useful and idle=idle and censured=censured and work=work, OF assms])

lemma a_command_to_the_rich_to_prevent_destitution_has_a_different_subject_from_a_prohibition_addressed_to_the_person_in_need:
  fixes mustRelieve permittedToAsk :: "'p \<Rightarrow> bool"
    and donor recipient :: "'p"
  assumes "mustRelieve donor"
    "permittedToAsk recipient"
  shows "mustRelieve donor \<and> \<not> (\<forall> p. \<not> permittedToAsk p)"
  using assms by blast

lemma deuteronomys_rule_about_preventing_destitution_can_bind_a_donor_while_the_person_in_need_may_request_assistance:
  fixes mustRelieve permittedToAsk :: "'p \<Rightarrow> bool"
    and donor recipient :: "'p"
  assumes "mustRelieve donor"
    "permittedToAsk recipient"
  shows "mustRelieve donor \<and> \<not> (\<forall> p. \<not> permittedToAsk p)"
  by (rule a_command_to_the_rich_to_prevent_destitution_has_a_different_subject_from_a_prohibition_addressed_to_the_person_in_need[where mustRelieve=mustRelieve and permittedToAsk=permittedToAsk and donor=donor and recipient=recipient, OF assms])

lemma the_shame_associated_with_an_external_lack_does_not_prove_that_the_request_is_dishonest:
  fixes humble supportsStudy permissible :: "'a \<Rightarrow> bool"
    and request :: "'a"
  assumes "humble request"
    "supportsStudy request"
    "\<forall> a. supportsStudy a \<longrightarrow> permissible a"
  shows "\<exists> a. humble a \<and> permissible a"
  by (rule the_humiliation_of_asking_does_not_exclude_a_lawful_purpose[where humbleExterior=humble and supportsNecessaryStudy=supportsStudy and permissible=permissible and request=request, OF assms])

lemma a_lawful_request_for_study_supplies_a_case_of_exterior_humiliation_without_moral_dishonor:
  fixes humble supportsStudy permissible :: "'a \<Rightarrow> bool"
    and request :: "'a"
  assumes "humble request"
    "supportsStudy request"
    "\<forall> a. supportsStudy a \<longrightarrow> permissible a"
  shows "\<exists> a. humble a \<and> permissible a"
  by (rule the_shame_associated_with_an_external_lack_does_not_prove_that_the_request_is_dishonest[where humble=humble and supportsStudy=supportsStudy and permissible=permissible and request=request, OF assms])

lemma having_a_right_to_support_does_not_prevent_requesting_the_same_good_as_a_free_gift:
  fixes entitled gratuitousRequest insists :: "'p \<Rightarrow> bool"
    and preacher :: "'p"
  assumes "entitled preacher"
    "gratuitousRequest preacher"
    "\<forall> p. gratuitousRequest p \<longrightarrow> \<not> insists p"
  shows "entitled preacher \<and> \<not> (\<forall> p. entitled p \<longrightarrow> insists p)"
  using assms by blast

lemma the_preachers_choice_to_ask_gratuitously_can_leave_the_underlying_right_to_support_intact:
  fixes entitled gratuitousRequest insists :: "'p \<Rightarrow> bool"
    and preacher :: "'p"
  assumes "entitled preacher"
    "gratuitousRequest preacher"
    "\<forall> p. gratuitousRequest p \<longrightarrow> \<not> insists p"
  shows "entitled preacher \<and> \<not> (\<forall> p. entitled p \<longrightarrow> insists p)"
  by (rule having_a_right_to_support_does_not_prevent_requesting_the_same_good_as_a_free_gift[where entitled=entitled and gratuitousRequest=gratuitousRequest and insists=insists and preacher=preacher, OF assms])

lemma the_two_psalm_glosses_supply_different_predicates_for_the_poor_speaker_who_asks:
  fixes asks lacks calledMendicant calledPoor :: "'p \<Rightarrow> bool"
    and speaker silentPoor :: "'p"
  assumes "asks speaker \<and> lacks speaker"
    "lacks silentPoor \<and> \<not> asks silentPoor"
    "\<forall> p. calledMendicant p \<longleftrightarrow> asks p"
    "\<forall> p. calledPoor p \<longleftrightarrow> lacks p"
  shows "(calledMendicant speaker \<and> calledPoor speaker) \<and> \<not> (\<forall> p. calledPoor p \<longrightarrow> calledMendicant p)"
  using assms by blast

lemma a_false_professors_use_of_an_outward_sign_does_not_make_every_use_of_that_sign_false:
  fixes sign sincere :: "'p \<Rightarrow> bool"
    and trueBearer falseBearer :: "'p"
  assumes "sign trueBearer \<and> sincere trueBearer"
    "sign falseBearer \<and> \<not> sincere falseBearer"
  shows "\<not> (\<forall> p. sign p \<longrightarrow> sincere p) \<and> \<not> (\<forall> p. sign p \<longrightarrow> \<not> sincere p)"
  using assms by blast

lemma augustines_comparison_requires_preserving_both_the_genuine_bearer_of_the_sign_and_the_false_one:
  fixes sign sincere :: "'p \<Rightarrow> bool"
    and trueBearer falseBearer :: "'p"
  assumes "sign trueBearer \<and> sincere trueBearer"
    "sign falseBearer \<and> \<not> sincere falseBearer"
  shows "\<not> (\<forall> p. sign p \<longrightarrow> sincere p) \<and> \<not> (\<forall> p. sign p \<longrightarrow> \<not> sincere p)"
  by (rule a_false_professors_use_of_an_outward_sign_does_not_make_every_use_of_that_sign_false[where sign=sign and sincere=sincere and trueBearer=trueBearer and falseBearer=falseBearer, OF assms])

lemma jeromes_warning_about_rough_dress_for_human_glory_cannot_be_applied_from_the_cloth_alone:
  fixes plain seeksPraise withinWarning :: "'p \<Rightarrow> bool"
    and humble vain :: "'p"
  assumes "plain humble \<and> \<not> seeksPraise humble"
    "plain vain \<and> seeksPraise vain"
    "\<forall> p. withinWarning p \<longleftrightarrow> plain p \<and> seeksPraise p"
  shows "withinWarning vain \<and> \<not> withinWarning humble"
  using assms by blast

lemma seeking_human_glory_is_the_condition_distinguishing_the_case_addressed_to_nepotian:
  fixes plain seeksPraise withinWarning :: "'p \<Rightarrow> bool"
    and humble vain :: "'p"
  assumes "plain humble \<and> \<not> seeksPraise humble"
    "plain vain \<and> seeksPraise vain"
    "\<forall> p. withinWarning p \<longleftrightarrow> plain p \<and> seeksPraise p"
  shows "withinWarning vain \<and> \<not> withinWarning humble"
  by (rule jeromes_warning_about_rough_dress_for_human_glory_cannot_be_applied_from_the_cloth_alone[where plain=plain and seeksPraise=seeksPraise and withinWarning=withinWarning and humble=humble and vain=vain, OF assms])

lemma being_seen_and_acting_in_order_to_be_seen_have_different_truth_conditions:
  fixes conspicuous seeksNotice signOfProfession :: "'a \<Rightarrow> bool"
    and habit :: "'a"
  assumes "conspicuous habit"
    "signOfProfession habit \<and> \<not> seeksNotice habit"
  shows "signOfProfession habit \<and> \<not> (\<forall> a. conspicuous a \<longrightarrow> seeksNotice a)"
  using assms by blast

lemma a_public_sign_of_profession_can_attract_attention_while_the_person_has_another_end_in_wearing_it:
  fixes conspicuous seeksNotice signOfProfession :: "'a \<Rightarrow> bool"
    and habit :: "'a"
  assumes "conspicuous habit"
    "signOfProfession habit \<and> \<not> seeksNotice habit"
  shows "signOfProfession habit \<and> \<not> (\<forall> a. conspicuous a \<longrightarrow> seeksNotice a)"
  by (rule being_seen_and_acting_in_order_to_be_seen_have_different_truth_conditions[where conspicuous=conspicuous and seeksNotice=seeksNotice and signOfProfession=signOfProfession and habit=habit, OF assms])

lemma hebrews_and_the_canon_on_mockery_of_plain_dress_present_a_wearer_whom_it_is_wrong_to_ridicule:
  fixes plainlyDressed exemplar mayMock :: "'p \<Rightarrow> bool"
    and witness :: "'p"
  assumes "plainlyDressed witness \<and> exemplar witness"
    "\<forall> p. plainlyDressed p \<longrightarrow> exemplar p \<longrightarrow> \<not> mayMock p"
  shows "plainlyDressed witness \<and> \<not> mayMock witness"
  using assms by blast

end
