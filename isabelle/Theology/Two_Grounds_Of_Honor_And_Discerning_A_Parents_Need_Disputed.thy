theory Two_Grounds_Of_Honor_And_Discerning_A_Parents_Need_Disputed
  imports The_Uses_Of_Piety_And_The_Needs_Of_Parents_Disputed
begin

lemma derivation_from_charity_identifies_piety_with_charity_only_on_a_stronger_premise_about_virtues:
  fixes expresses :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and piety charity :: "'v"
  assumes "expresses piety charity"
    "\<forall> v w. expresses v w \<longrightarrow> v = w"
  shows "piety = charity"
  using assms by blast

lemma divine_worship_as_a_shared_usage_would_identify_religion_with_piety_only_if_one_application_fixed_the_identity_of_a_virtue:
  fixes namedInRelationTo :: "'v \<Rightarrow> 'r \<Rightarrow> bool"
    and piety religion :: "'v"
    and god :: "'r"
  assumes "namedInRelationTo piety god \<and> namedInRelationTo religion god"
    "\<forall> v w r. namedInRelationTo v r \<longrightarrow> namedInRelationTo w r \<longrightarrow> v = w"
  shows "piety = religion"
  using assms by blast

lemma the_same_country_appearing_in_two_duties_does_not_determine_their_formal_ground:
  fixes recipient :: "'d \<Rightarrow> 'r"
    and ground :: "'d \<Rightarrow> 'g"
    and civicPiety legalJustice :: "'d"
  assumes "recipient civicPiety = recipient legalJustice"
    "\<forall> a b. recipient a = recipient b \<longrightarrow> ground a = ground b"
  shows "ground civicPiety = ground legalJustice"
  using assms by blast

lemma ciceros_enumeration_places_piety_among_the_parts_of_justice:
  fixes listedPartOfJustice recognizedPart :: "'v \<Rightarrow> bool"
    and piety :: "'v"
  assumes "listedPartOfJustice piety"
    "\<forall> v. listedPartOfJustice v \<longrightarrow> recognizedPart v"
  shows "recognizedPart piety"
  using assms by blast

lemma an_act_of_piety_can_express_charity_while_having_a_specific_debt_as_its_object:
  fixes expressesCharity dischargesSpecificDebt :: "'a \<Rightarrow> bool"
    and filialService :: "'a"
  assumes "expressesCharity filialService"
    "dischargesSpecificDebt filialService"
  shows "\<not> (\<forall> a. expressesCharity a \<longrightarrow> \<not> dischargesSpecificDebt a)"
  using assms by blast

lemma divine_and_familial_origins_can_ground_different_virtues_even_where_both_are_called_piety:
  fixes formalGround :: "'v \<Rightarrow> 'g"
    and religion piety :: "'v"
    and transcendent proximate :: "'g"
  assumes "formalGround religion = transcendent"
    "formalGround piety = proximate"
    "transcendent \<noteq> proximate"
  shows "religion \<noteq> piety"
  using assms by metis

lemma country_as_a_principle_of_ones_life_and_country_as_common_good_supply_two_distinct_descriptions:
  fixes recipient :: "'d \<Rightarrow> 'r"
    and ground :: "'d \<Rightarrow> 'g"
    and civicPiety legalJustice :: "'d"
  assumes "recipient civicPiety = recipient legalJustice"
    "ground civicPiety \<noteq> ground legalJustice"
  shows "\<not> (\<forall> a b. recipient a = recipient b \<longrightarrow> ground a = ground b)"
  using assms by blast

lemma the_call_to_leave_ones_family_entails_abandonment_of_all_filial_duty_only_on_a_universal_reading:
  fixes leavesFamilyCalled neglectsEveryDuty :: "'a \<Rightarrow> bool"
    and discipleship :: "'a"
  assumes "leavesFamilyCalled discipleship"
    "\<forall> a. leavesFamilyCalled a \<longrightarrow> neglectsEveryDuty a"
  shows "neglectsEveryDuty discipleship"
  using assms by blast

lemma the_call_to_preach_in_place_of_performing_a_burial_gives_a_particular_case_of_precedence:
  fixes filialService displacedForPreaching :: "'a \<Rightarrow> bool"
    and burial :: "'a"
  assumes "filialService burial"
    "displacedForPreaching burial"
  shows "\<exists> a. filialService a \<and> displacedForPreaching a"
  using assms by blast

lemma superior_rank_implies_abandonment_of_the_lesser_duty_only_if_the_duties_conflict:
  fixes prior incompatible :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
    and mustYield :: "'d \<Rightarrow> bool"
    and divine filial :: "'d"
  assumes "prior divine filial"
    "incompatible divine filial"
    "\<forall> d f. prior d f \<longrightarrow> incompatible d f \<longrightarrow> mustYield f"
  shows "mustYield filial"
  using assms by blast

lemma the_objection_from_religious_vows_constrains_particular_means_a_professed_person_can_use:
  fixes permitted :: "'m \<Rightarrow> bool"
    and ownProperty unauthorizedDeparture :: "'m"
  assumes "\<not> permitted ownProperty"
    "\<not> permitted unauthorizedDeparture"
  shows "\<not> (permitted ownProperty \<or> permitted unauthorizedDeparture)"
  using assms by blast

lemma the_criticism_in_matthew_excludes_using_religion_as_a_blanket_release_from_parental_honor:
  fixes claimsReligiousPurpose permittedToWithhold :: "'a \<Rightarrow> bool"
    and withholding :: "'a"
  assumes "claimsReligiousPurpose withholding"
    "\<not> permittedToWithhold withholding"
  shows "\<not> (\<forall> a. claimsReligiousPurpose a \<longrightarrow> permittedToWithhold a)"
  using assms by blast

lemma the_departure_of_james_and_john_does_not_require_ascribing_wrongful_pressure_to_their_father:
  fixes departurePermitted parentUrgesWrong :: "'a \<Rightarrow> bool"
    and sonsOfZebedee :: "'a"
  assumes "departurePermitted sonsOfZebedee"
    "\<not> parentUrgesWrong sonsOfZebedee"
  shows "\<not> (\<forall> a. departurePermitted a \<longrightarrow> parentUrgesWrong a)"
  using assms by blast

lemma chrysostom_and_cyril_read_the_burial_request_differently_while_both_allow_others_to_help:
  fixes fatherAlreadyDead othersCanHelp :: "'i \<Rightarrow> bool"
    and chrysostom cyril :: "'i"
  assumes "fatherAlreadyDead chrysostom \<and> othersCanHelp chrysostom"
    "\<not> fatherAlreadyDead cyril \<and> othersCanHelp cyril"
  shows "(\<exists> i. othersCanHelp i \<and> fatherAlreadyDead i) \<and> (\<exists> i. othersCanHelp i \<and> \<not> fatherAlreadyDead i)"
  using assms by blast

lemma service_necessary_to_a_parent_can_itself_be_referred_to_god_under_the_reading_of_matthew_twenty_five:
  fixes necessaryToParent contraryToGod referredToGod shouldGive :: "'a \<Rightarrow> bool"
    and familySupport :: "'a"
  assumes "necessaryToParent familySupport"
    "\<not> contraryToGod familySupport"
    "referredToGod familySupport"
    "\<forall> a. necessaryToParent a \<longrightarrow> \<not> contraryToGod a \<longrightarrow> shouldGive a"
  shows "referredToGod familySupport \<and> shouldGive familySupport"
  using assms by blast

lemma the_prior_argument_about_testing_god_distinguishes_a_calling_from_abandonment_of_indispensable_parental_support:
  fixes leavesResource servesUrgentCalling gratuitouslyTests :: "'a \<Rightarrow> bool"
    and mission abandonment :: "'a"
  assumes "leavesResource mission \<and> servesUrgentCalling mission"
    "leavesResource abandonment \<and> gratuitouslyTests abandonment"
    "\<forall> a. servesUrgentCalling a \<longrightarrow> \<not> gratuitouslyTests a"
  shows "(\<exists> a. leavesResource a \<and> \<not> gratuitouslyTests a) \<and> (\<exists> a. leavesResource a \<and> gratuitouslyTests a)"
  by (rule the_purpose_of_apostolic_work_and_gratuitously_abandoning_means_set_different_conditions_for_reliance[where servesUrgentCalling=servesUrgentCalling and mission=mission and needlessAct=abandonment]) (use assms in auto)+

end
