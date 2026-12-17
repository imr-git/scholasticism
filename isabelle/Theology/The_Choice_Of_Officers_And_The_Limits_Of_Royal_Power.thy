theory The_Choice_Of_Officers_And_The_Limits_Of_Royal_Power
  imports Moral_Judicial_Reasons The_Duration_Of_An_Enactment_And_The_Four_Civil_Relations
begin

lemma the_seventy_elders_commanded_in_numbers_belong_to_the_case_of_subordinate_officers_and_supply_no_selection_rule_for_the_chief:
  fixes elder chief :: "'o"
    and prescribedByHumanRule supreme :: "'o \<Rightarrow> bool"
    and total :: "nat"
    and sufficient :: "bool"
  assumes "total = 70"
    "prescribedByHumanRule elder \<and> \<not> prescribedByHumanRule chief"
    "supreme chief"
    "sufficient \<longrightarrow> (\<forall> p. supreme p \<longrightarrow> prescribedByHumanRule p)"
  shows "total = 70 \<and> elder \<noteq> chief \<and> \<not> sufficient"
  using assms by metis

lemma joshuas_divine_appointment_can_supply_a_chief_with_no_ordinary_human_rule_designating_the_successor:
  fixes joshua :: "'p"
    and designatedByGod namedByHumanRule appointedChief :: "'p \<Rightarrow> bool"
  assumes "designatedByGod joshua \<and> \<not> namedByHumanRule joshua"
    "\<forall> p. designatedByGod p \<longrightarrow> appointedChief p"
  shows "(appointedChief joshua \<and> \<not> namedByHumanRule joshua) \<and> \<not> (\<forall> p. appointedChief p \<longrightarrow> namedByHumanRule p)"
  using assms by blast

lemma the_objection_from_a_single_divine_ruler_to_a_compulsory_king_adds_an_imitation_premise_and_an_unconditional_standard_of_what_is_best:
  fixes kingship :: "'r"
    and resemblesDivineRule best unconditionallyRequired :: "'r \<Rightarrow> bool"
  assumes "resemblesDivineRule kingship"
    "\<forall> r. resemblesDivineRule r \<longrightarrow> best r"
    "\<forall> r. best r \<longrightarrow> unconditionallyRequired r"
  shows "best kingship \<and> unconditionallyRequired kingship"
  using assms by blast

lemma a_single_governor_charged_with_care_and_a_king_given_full_power_do_not_impose_the_same_test_of_virtue:
  fixes judge king :: "'r"
    and leads hasFullPower exposedToTyranny constrained readsLaw :: "'r \<Rightarrow> bool"
  assumes "leads judge \<and> \<not> hasFullPower judge"
    "leads king \<and> hasFullPower king"
    "\<forall> r. hasFullPower r \<longrightarrow> exposedToTyranny r"
    "\<forall> r. hasFullPower r \<longrightarrow> constrained r \<and> readsLaw r"
  shows "(leads judge \<and> leads king \<and> judge \<noteq> king) \<and> (exposedToTyranny king \<and> constrained king \<and> readsLaw king) \<and> \<not> (\<forall> r. leads r \<longrightarrow> hasFullPower r)"
  using assms by metis

lemma the_prediction_of_a_divided_kingdom_conflicts_with_a_rule_that_all_authorized_events_must_be_directly_advantageous_to_the_people:
  fixes division :: "'e"
    and announcedByProphet dividesKingdom ruinsUnity directlyBenefits :: "'e \<Rightarrow> bool"
  assumes "announcedByProphet division \<and> dividesKingdom division"
    "\<forall> e. dividesKingdom e \<longrightarrow> ruinsUnity e"
    "\<forall> e. ruinsUnity e \<longrightarrow> \<not> directlyBenefits e"
  shows "announcedByProphet division \<and> \<not> (\<forall> e. announcedByProphet e \<longrightarrow> directlyBenefits e)"
  using assms by blast

lemma the_division_given_as_a_penalty_after_dissent_can_appear_in_providence_without_becoming_a_norm_for_a_peoples_further_prosperity:
  fixes split :: "'e"
    and responseToDissent penalty permitted desiredForProsperity :: "'e \<Rightarrow> bool"
  assumes "responseToDissent split"
    "\<forall> e. responseToDissent e \<longrightarrow> penalty e"
    "\<forall> e. penalty e \<longrightarrow> permitted e"
    "\<not> desiredForProsperity split"
  shows "(penalty split \<and> permitted split) \<and> \<not> (\<forall> e. permitted e \<longrightarrow> desiredForProsperity e)"
  using assms by blast

lemma the_analogy_between_religious_and_civil_ministers_implies_the_same_public_maintenance_only_if_their_offices_share_a_financing_rule:
  fixes priest magistrate :: "'p"
    and servesCommunity givenSupport mayTakeBribe :: "'p \<Rightarrow> bool"
  assumes "servesCommunity priest \<and> servesCommunity magistrate"
    "givenSupport priest"
    "\<not> mayTakeBribe magistrate"
    "\<forall> x y. servesCommunity x \<longrightarrow> servesCommunity y \<longrightarrow> givenSupport x \<longrightarrow> givenSupport y"
  shows "givenSupport magistrate \<and> \<not> mayTakeBribe magistrate"
  using assms by blast

lemma a_judge_drawn_from_landholding_families_can_have_a_livelihood_without_the_hereditary_ministers_special_allocation:
  fixes priest governor :: "'p"
    and hereditaryOffice ownsProperty specialAllocation supported :: "'p \<Rightarrow> bool"
  assumes "hereditaryOffice priest"
    "\<forall> p. hereditaryOffice p \<longrightarrow> specialAllocation p"
    "ownsProperty governor \<and> \<not> specialAllocation governor"
    "\<forall> p. ownsProperty p \<or> specialAllocation p \<longrightarrow> supported p"
  shows "(supported priest \<and> supported governor) \<and> (specialAllocation priest \<and> \<not> specialAllocation governor) \<and> \<not> (\<forall> p. supported p \<longrightarrow> specialAllocation p)"
  using assms by blast

lemma reading_samuels_description_of_exaction_as_a_grant_of_right_makes_the_supposed_institution_license_a_mark_of_tyranny:
  fixes royalExaction :: "'a"
    and describedAsRoyalRight treatsPeopleAsServants authorized tyrannical :: "'a \<Rightarrow> bool"
  assumes "describedAsRoyalRight royalExaction \<and> treatsPeopleAsServants royalExaction"
    "\<forall> a. describedAsRoyalRight a \<longrightarrow> authorized a"
    "\<forall> a. treatsPeopleAsServants a \<longrightarrow> tyrannical a"
  shows "(authorized royalExaction \<and> tyrannical royalExaction) \<and> (\<exists> a. authorized a \<and> tyrannical a)"
  using assms by blast

lemma samuels_warning_about_exaction_and_an_allocation_for_the_common_good_do_not_license_the_same_inference_from_the_act_described:
  fixes oppression service :: "'a"
    and takesResources warnedUsurpation servesCommonGood authorized :: "'a \<Rightarrow> bool"
  assumes "takesResources oppression \<and> warnedUsurpation oppression"
    "takesResources service \<and> servesCommonGood service"
    "\<forall> a. warnedUsurpation a \<longrightarrow> \<not> authorized a"
    "\<forall> a. servesCommonGood a \<longrightarrow> authorized a"
  shows "(takesResources oppression \<and> \<not> authorized oppression) \<and> (takesResources service \<and> authorized service) \<and> \<not> (\<forall> a. takesResources a \<longrightarrow> authorized a)"
  using assms by blast

lemma the_praise_of_israels_tents_in_numbers_supports_a_claim_about_their_rulers_through_an_interpretation_of_the_beauty_of_the_camp:
  fixes israel :: "'c"
    and praisedTents publicOrder officersWellAppointed :: "'c \<Rightarrow> bool"
  assumes "praisedTents israel"
    "\<forall> c. praisedTents c \<longrightarrow> publicOrder c"
    "\<forall> c. publicOrder c \<longrightarrow> officersWellAppointed c"
  shows "publicOrder israel \<and> officersWellAppointed israel"
  using assms by blast

lemma the_mixed_constitution_restores_two_senses_of_popular_participation_and_compares_two_distinct_numerals_in_the_sources:
  fixes polity :: "'c"
    and head elders chosenFromPeople chosenByPeople popular mixed :: "'c \<Rightarrow> bool"
    and gathered selected :: "nat"
  assumes "head polity"
    "elders polity"
    "chosenFromPeople polity"
    "chosenByPeople polity"
    "\<forall> c. chosenFromPeople c \<longrightarrow> chosenByPeople c \<longrightarrow> popular c"
    "\<forall> c. head c \<longrightarrow> elders c \<longrightarrow> popular c \<longrightarrow> mixed c"
    "gathered = 70"
    "selected = 72"
  shows "(mixed polity \<and> chosenFromPeople polity \<and> chosenByPeople polity) \<and> (selected = gathered + 2 \<and> selected \<noteq> gathered)"
proof -
  have part: "popular polity" using assms(3-5) by blast
  note government = the_mosaic_polity_combines_three_features_of_government[where chief=head and qualifiedLeaders=elders and publicElection=popular and mixed=mixed and polity=polity, OF assms(1,2) part assms(6)]
  from government assms(3,4,7,8) show ?thesis by simp
qed

end
