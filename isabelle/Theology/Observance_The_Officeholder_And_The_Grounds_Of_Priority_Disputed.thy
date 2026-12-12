theory Observance_The_Officeholder_And_The_Grounds_Of_Priority_Disputed
  imports Two_Grounds_Of_Honor_And_Discerning_A_Parents_Need_Disputed Observance_And_Office
begin

lemma overlapping_recipients_of_piety_and_observance_do_not_by_themselves_identify_the_two_virtues:
  fixes honors :: "'v \<Rightarrow> 'r \<Rightarrow> bool"
    and piety observance :: "'v"
    and parent :: "'r"
  assumes "honors piety parent"
    "honors observance parent"
    "\<forall> v w r. honors v r \<longrightarrow> honors w r \<longrightarrow> v = w"
  shows "piety = observance"
  using assms by blast

lemma the_comparison_of_office_with_learning_assumes_the_same_ground_of_personal_excellence_and_governance:
  fixes supportsDistinctVirtue :: "'g \<Rightarrow> bool"
    and knowledge office :: "'g"
  assumes "\<not> supportsDistinctVirtue knowledge"
    "supportsDistinctVirtue office \<longrightarrow> supportsDistinctVirtue knowledge"
  shows "\<not> supportsDistinctVirtue office"
  using assms by blast

lemma some_official_dues_are_enforceable_but_the_objection_needs_all_the_debts_of_observance_to_be_enforceable:
  fixes owedToOffice legallyDue :: "'a \<Rightarrow> bool"
    and tribute moralRecognition :: "'a"
  assumes "owedToOffice tribute \<and> legallyDue tribute"
    "owedToOffice moralRecognition \<and> \<not> legallyDue moralRecognition"
  shows "(\<exists> a. owedToOffice a \<and> legallyDue a) \<and> \<not> (\<forall> a. owedToOffice a \<longrightarrow> legallyDue a)"
  using assms by blast

lemma ciceros_coordinate_listing_classifies_observance_among_distinct_parts_of_justice:
  fixes listedAmongParts specialVirtue :: "'v \<Rightarrow> bool"
    and observance :: "'v"
  assumes "listedAmongParts observance"
    "\<forall> v. listedAmongParts v \<longrightarrow> specialVirtue v"
  shows "specialVirtue observance"
  using assms by blast

lemma the_higher_use_of_the_name_does_not_identify_the_distinct_virtues_of_religion_and_piety:
  fixes formalGround :: "'v \<Rightarrow> 'g"
    and religion piety :: "'v"
    and transcendent proximate :: "'g"
  assumes "formalGround religion = transcendent"
    "formalGround piety = proximate"
    "transcendent \<noteq> proximate"
  shows "religion \<noteq> piety"
  by (rule divine_and_familial_origins_can_ground_different_virtues_even_where_both_are_called_piety[where formalGround=formalGround and transcendent=transcendent and proximate=proximate]) (use assms in auto)+

lemma being_learned_can_make_someone_fit_for_office_without_conferring_authority_over_others:
  fixes learned fitForOffice governs :: "'p \<Rightarrow> bool"
    and scholar :: "'p"
  assumes "learned scholar"
    "\<forall> p. learned p \<longrightarrow> fitForOffice p"
    "\<not> governs scholar"
  shows "fitForOffice scholar \<and> \<not> governs scholar"
  using assms by blast

lemma an_officeholders_unrepayable_service_can_be_owed_to_another_without_meeting_strict_repayment:
  assumes "toward_another officeDebt" "\<not> equivalent_return officeDebt"
    "toward_another courtesy" "\<not> legally_due courtesy"
  shows "(toward_another officeDebt \<and> \<not> strict_justice officeDebt) \<and>
    (toward_another courtesy \<and> \<not> strict_justice courtesy)"
  by (rule an_obligation_to_another_can_fall_short_of_strict_repayment_in_two_ways[OF assms])

lemma augustines_reference_to_honor_makes_the_second_term_redundant_only_on_an_exhaustive_definition:
  fixes cultus honor :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. cultus a \<longrightarrow> honor a"
    "\<forall> a. honor a \<longrightarrow> cultus a"
  shows "\<forall> a. cultus a \<longleftrightarrow> honor a"
  using assms by blast

lemma the_objection_limits_what_is_due_to_officeholders_to_a_relation_of_subjection:
  fixes hasJurisdiction recognitionDue :: "'p \<Rightarrow> bool"
    and foreignOfficial :: "'p"
  assumes "\<not> hasJurisdiction foreignOfficial"
    "\<forall> p. recognitionDue p \<longrightarrow> hasJurisdiction p"
  shows "\<not> recognitionDue foreignOfficial"
  using assms by blast

lemma the_list_in_romans_and_hebrews_challenges_an_exhaustive_narrow_reading_of_honor_and_service:
  fixes due includedUnderHonorOrService :: "'d \<Rightarrow> bool"
    and tribute :: "'d"
  assumes "due tribute"
    "\<not> includedUnderHonorOrService tribute"
  shows "\<not> (\<forall> d. due d \<longrightarrow> includedUnderHonorOrService d)"
  using assms by blast

lemma ciceros_account_assigns_honor_and_cultus_to_people_of_rank:
  fixes dignity owedHonor owedCultus :: "'p \<Rightarrow> bool"
    and official :: "'p"
  assumes "dignity official"
    "\<forall> p. dignity p \<longrightarrow> owedHonor p \<and> owedCultus p"
  shows "owedHonor official \<and> owedCultus official"
  using assms by blast

lemma cultus_includes_appropriate_service_in_addition_to_expressions_of_honor:
  fixes fittingService cultus outwardHonor :: "'a \<Rightarrow> bool"
    and assistance :: "'a"
  assumes "fittingService assistance"
    "\<forall> a. fittingService a \<longrightarrow> cultus a"
    "\<not> outwardHonor assistance"
  shows "\<not> (\<forall> a. cultus a \<longrightarrow> outwardHonor a)"
  using assms by blast

lemma the_moral_debt_of_recognizing_an_office_can_extend_beyond_its_legal_jurisdiction:
  fixes recognitionDue legallySubject :: "'p \<Rightarrow> bool"
    and official :: "'p"
  assumes "recognitionDue official"
    "\<not> legallySubject official"
  shows "\<not> (\<forall> p. recognitionDue p \<longrightarrow> legallySubject p)"
  using assms by blast

lemma rank_power_and_the_work_of_governing_supply_different_reasons_within_the_list_of_dues:
  fixes groundOfHonor groundOfFear groundOfTribute :: "'g \<Rightarrow> bool"
    and rank authority work :: "'g"
  assumes "groundOfHonor rank"
    "groundOfFear authority"
    "groundOfTribute work"
  shows "(\<exists> g. groundOfHonor g) \<and> (\<exists> g. groundOfFear g) \<and> (\<exists> g. groundOfTribute g)"
  using assms by blast

lemma a_princes_wider_public_jurisdiction_outranks_a_household_only_in_the_order_of_government:
  fixes widerGovernment priorInEveryRespect :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and prince parent :: "'p"
  assumes "widerGovernment prince parent"
    "\<forall> p q. widerGovernment p q \<longrightarrow> priorInEveryRespect p q"
  shows "priorInEveryRespect prince parent"
  using assms by blast

lemma the_objection_about_the_common_good_assigns_all_civic_service_to_observance:
  fixes servesPublicGood exemplifiesObservance :: "'a \<Rightarrow> bool"
    and publicWork :: "'a"
  assumes "servesPublicGood publicWork"
    "\<forall> a. servesPublicGood a \<longrightarrow> exemplifiesObservance a"
  shows "exemplifiesObservance publicWork"
  using assms by blast

lemma the_argument_from_the_excellence_of_a_virtuous_person_needs_that_measure_to_exhaust_a_childs_own_debt:
  fixes worthierAbsolutely owesMoreTo :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and virtuousStranger parent :: "'p"
  assumes "worthierAbsolutely virtuousStranger parent"
    "\<forall> p q. worthierAbsolutely p q \<longrightarrow> owesMoreTo p q"
  shows "owesMoreTo virtuousStranger parent"
  using assms by blast

lemma the_place_of_parental_honor_after_the_first_table_supports_the_contrarys_ranking_on_its_reading_of_order:
  fixes followsInPrecepts followsInDignity :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and piety religion :: "'v"
  assumes "followsInPrecepts piety religion"
    "\<forall> a b. followsInPrecepts a b \<longrightarrow> followsInDignity a b"
  shows "followsInDignity piety religion"
  using assms by blast

lemma universal_external_governance_does_not_make_the_prince_the_principle_of_the_childs_generation:
  fixes widerGovernment universalSourceOfBeing :: "'p \<Rightarrow> bool"
    and prince god :: "'p"
  assumes "widerGovernment prince"
    "\<not> universalSourceOfBeing prince"
    "universalSourceOfBeing god"
  shows "(\<not> (\<forall> p. widerGovernment p \<longrightarrow> universalSourceOfBeing p)) \<and> universalSourceOfBeing god"
  using assms by blast

lemma an_act_serving_the_common_good_through_an_official_can_belong_to_civic_piety:
  fixes servesOfficial :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and promotesCommonGood belongsToCivicPiety :: "'a \<Rightarrow> bool"
    and work :: "'a"
    and officer :: "'p"
  assumes "servesOfficial work officer"
    "promotesCommonGood work"
    "\<forall> a. promotesCommonGood a \<longrightarrow> belongsToCivicPiety a"
  shows "\<exists> a. servesOfficial a officer \<and> belongsToCivicPiety a"
  by (rule serving_an_official_for_the_country_can_belong_to_piety[where promotesCommonGood=promotesCommonGood and work=work]) (use assms in auto)+

lemma absolute_dignity_and_a_particular_childs_debt_can_rank_the_same_two_recipients_differently:
  fixes worthierAbsolutely priorForChild :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and virtuousStranger parent :: "'p"
  assumes "worthierAbsolutely virtuousStranger parent"
    "priorForChild parent virtuousStranger"
    "\<forall> p q. priorForChild p q \<longrightarrow> \<not> priorForChild q p"
  shows "\<not> (\<forall> p q. worthierAbsolutely p q \<longrightarrow> priorForChild p q)"
  using assms by blast

end
