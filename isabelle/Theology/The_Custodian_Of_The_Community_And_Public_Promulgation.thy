theory The_Custodian_Of_The_Community_And_Public_Promulgation
  imports A_Standard_In_Reason_And_The_Common_End_Of_Action
begin

lemma the_gentiles_being_a_law_to_themselves_entails_self_legislation_only_under_the_reading_of_an_active_lawmaker:
  fixes gentile :: "'p"
    and doesByNature lawToSelf authorsRule :: "'p \<Rightarrow> bool"
  assumes "doesByNature gentile"
    "\<forall> p. doesByNature p \<longrightarrow> lawToSelf p"
    "\<forall> p. lawToSelf p \<longrightarrow> authorsRule p"
  shows "authorsRule gentile"
  using assms by blast

lemma the_work_written_in_the_heart_can_make_a_subject_a_law_to_himself_by_participation_in_anothers_order:
  fixes standard writingInHeart :: "'x"
    and directs :: "'x \<Rightarrow> 'x \<Rightarrow> bool"
    and rationalStandard sharesName conveysOffice :: "'x \<Rightarrow> bool"
  assumes "directs standard writingInHeart"
    "rationalStandard standard"
    "\<forall> r x. rationalStandard r \<longrightarrow> directs r x \<longrightarrow> sharesName x"
    "\<not> rationalStandard writingInHeart"
    "\<not> conveysOffice writingInHeart"
  shows "(sharesName writingInHeart \<and> standard \<noteq> writingInHeart) \<and> \<not> (\<forall> x. sharesName x \<longrightarrow> conveysOffice x)"
proof -
  note participation = the_measure_in_reason_and_the_inclination_in_the_measured_subject_give_two_senses_of_the_name_law[where rule=standard and inclination=writingInHeart and measures=directs and isRationalStandard=rationalStandard and sharesName=sharesName, OF assms(1,2,3,4)]
  from participation assms(5) show ?thesis by blast
qed

lemma sharing_the_legislators_purpose_of_fostering_virtue_confers_his_office_only_if_the_end_alone_determines_the_power:
  fixes citizen legislator :: "'p"
    and canLegislate promotesVirtue :: "'p \<Rightarrow> bool"
  assumes "canLegislate legislator"
    "\<forall> p. canLegislate p \<longrightarrow> promotesVirtue p"
    "promotesVirtue citizen"
    "\<forall> p q. promotesVirtue p \<longrightarrow> promotesVirtue q \<longrightarrow> canLegislate q \<longrightarrow> canLegislate p"
  shows "canLegislate citizen"
  using assms by blast

lemma private_admonition_can_pursue_virtue_while_lacking_the_public_authority_required_for_enforceable_law:
  fixes advisor :: "'p"
    and exhorts publicAuthority makesLaw :: "'p \<Rightarrow> bool"
  assumes "exhorts advisor"
    "\<not> publicAuthority advisor"
    "\<forall> p. makesLaw p \<longrightarrow> publicAuthority p"
  shows "(exhorts advisor \<and> \<not> makesLaw advisor) \<and> \<not> (\<forall> p. exhorts p \<longrightarrow> makesLaw p)"
  using assms by blast

lemma the_householders_authority_over_the_home_reaches_legislation_if_every_governing_role_has_the_citys_public_power:
  fixes prince householder :: "'p"
    and city household :: "'c"
    and governs legislatesFor :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "governs prince city \<and> legislatesFor prince city"
    "governs householder household"
    "\<forall> p q c d. governs p c \<longrightarrow> legislatesFor p c \<longrightarrow> governs q d \<longrightarrow> legislatesFor q d"
  shows "legislatesFor householder household"
  using assms by blast

lemma a_household_rule_can_have_authority_within_a_part_without_constituting_law_for_the_complete_community:
  fixes householder :: "'p"
    and house city :: "'c"
    and care makesRules legislates :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "care householder house"
    "\<not> care householder city"
    "\<forall> p c. care p c \<longrightarrow> makesRules p c"
    "\<forall> p. legislates p city \<longrightarrow> care p city"
  shows "(makesRules householder house \<and> \<not> legislates householder city) \<and> house \<noteq> city"
  using assms by metis

lemma isidores_ordinance_of_the_people_supplies_a_public_premise_that_ordinary_membership_does_not_satisfy_alone:
  fixes person :: "'p"
    and enacts authorsPublicAct speaksForPeople :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. enacts p \<longrightarrow> authorsPublicAct p"
    "\<forall> p. authorsPublicAct p \<longrightarrow> speaksForPeople p"
    "\<not> speaksForPeople person"
  shows "\<not> enacts person \<and> \<not> (\<forall> p. enacts p)"
  using assms by blast

lemma natural_law_would_disprove_the_necessity_of_promulgation_if_it_lacked_every_form_of_promulgation:
  fixes natural :: "'n"
    and legal promulgated :: "'n \<Rightarrow> bool"
  assumes "legal natural"
    "\<not> promulgated natural"
  shows "(\<exists> n. legal n \<and> \<not> promulgated n) \<and> \<not> (\<forall> n. legal n \<longrightarrow> promulgated n)"
  using assms by blast

lemma implantation_for_natural_knowledge_supplies_a_means_of_promulgation_without_a_human_herald:
  fixes natural :: "'n"
    and implanted naturallyKnowable publiclyGiven :: "'n \<Rightarrow> bool"
  assumes "implanted natural"
    "\<forall> n. implanted n \<longrightarrow> naturallyKnowable n"
    "\<forall> n. naturallyKnowable n \<longrightarrow> publiclyGiven n"
  shows "(naturallyKnowable natural \<and> publiclyGiven natural) \<and> \<not> (\<forall> n. implanted n \<longrightarrow> \<not> publiclyGiven n)"
  using assms by blast

lemma obligation_of_an_absent_person_disproves_the_requirement_of_personal_presence_at_an_announcement:
  fixes absent :: "'p"
    and bound present :: "'p \<Rightarrow> bool"
  assumes "bound absent"
    "\<not> present absent"
  shows "\<not> (\<forall> p. bound p \<longrightarrow> present p)"
  using assms by blast

lemma a_person_absent_from_the_original_proclamation_can_be_bound_through_the_rule_reaching_him_by_others:
  fixes absent :: "'p"
    and present hearsThroughOthers accessible bound :: "'p \<Rightarrow> bool"
    and promulgated :: "bool"
  assumes "promulgated"
    "\<not> present absent"
    "hearsThroughOthers absent"
    "\<forall> p. hearsThroughOthers p \<longrightarrow> accessible p"
    "\<forall> p. promulgated \<longrightarrow> accessible p \<longrightarrow> bound p"
  shows "(accessible absent \<and> bound absent \<and> \<not> present absent) \<and> \<not> (\<forall> p. bound p \<longrightarrow> present p)"
  using assms by blast

lemma a_law_for_future_matters_conflicts_with_announcement_to_present_hearers_if_the_act_of_announcement_exhausts_legal_access:
  fixes futurePerson :: "'p"
    and bound attended :: "'p \<Rightarrow> bool"
    and needsAnnouncement :: "bool"
  assumes "bound futurePerson \<and> \<not> attended futurePerson"
    "needsAnnouncement \<longrightarrow> (\<forall> p. bound p \<longrightarrow> attended p)"
  shows "\<not> needsAnnouncement"
  using assms by blast

lemma the_continuity_of_a_written_law_can_extend_the_effect_of_promulgation_to_a_later_reader:
  fixes now later :: "'t"
    and statute :: "'n"
    and announced onRecord accessible :: "'n \<Rightarrow> 't \<Rightarrow> bool"
  assumes "announced statute now"
    "\<forall> n t. announced n t \<longrightarrow> onRecord n t"
    "\<forall> n. onRecord n now \<longrightarrow> onRecord n later"
    "\<forall> n t. onRecord n t \<longrightarrow> accessible n t"
    "now \<noteq> later"
  shows "(announced statute now \<and> accessible statute later) \<and> now \<noteq> later"
  using assms by blast

lemma gratians_institution_by_promulgation_and_confirmation_by_usage_mark_two_distinct_juridical_questions:
  fixes publication reception :: "'t"
    and promulgated approvedByUse instituted confirmedByUse :: "'t \<Rightarrow> bool"
  assumes "promulgated publication"
    "approvedByUse reception"
    "\<not> approvedByUse publication"
    "\<forall> t. promulgated t \<longrightarrow> instituted t"
    "\<forall> t. approvedByUse t \<longrightarrow> confirmedByUse t"
    "\<forall> t. confirmedByUse t \<longrightarrow> approvedByUse t"
  shows "(instituted publication \<and> \<not> confirmedByUse publication) \<and> confirmedByUse reception \<and> publication \<noteq> reception"
  using assms by metis

end
