theory Forms_Of_Civic_And_Household_Prudence_Disputed
  imports Reason_Foresight_And_Circumstance_Disputed Prudence_In_Communities
begin

lemma the_argument_from_the_rulers_charge_to_preserve_justice_assumes_exclusive_assignment_to_one_virtue:
  fixes guardsJustice requiresJustice requiresPrudence :: "'o \<Rightarrow> bool"
    and office :: "'o"
  assumes "guardsJustice office"
    "\<forall> x. guardsJustice x \<longrightarrow> requiresJustice x"
    "\<forall> x. requiresJustice x \<longrightarrow> \<not> requiresPrudence x"
  shows "\<not> requiresPrudence office"
  using assms by blast

lemma the_objection_from_six_polities_assumes_a_separate_corresponding_species_for_each_constitutional_name:
  fixes separatelyNamed :: "'f \<Rightarrow> bool"
    and kingship aristocracy :: "'f"
  assumes "\<not> separatelyNamed aristocracy"
    "separatelyNamed kingship \<longrightarrow> (\<forall> f. separatelyNamed f)"
  shows "\<not> separatelyNamed kingship"
  using assms by blast

lemma nonroyal_legislation_refutes_the_claim_that_every_lawmaker_is_a_king:
  fixes legislates king :: "'p \<Rightarrow> bool"
    and assembly :: "'p"
  assumes "legislates assembly \<and> \<not> king assembly"
  shows "\<not> (\<forall> p. legislates p \<longrightarrow> king p)"
  using assms by blast

lemma the_politics_assigns_prudence_as_an_excellence_of_the_ruling_office:
  fixes governs directsCommonGood :: "'o \<Rightarrow> bool"
    and politicalOffice :: "'o"
  assumes "governs politicalOffice"
    "\<forall> x. governs x \<longrightarrow> directsCommonGood x"
  shows "\<exists> x. governs x \<and> directsCommonGood x"
  using assms by blast

lemma jeremiahs_joint_attribution_of_wise_governance_and_justice_does_not_identify_their_distinct_offices:
  fixes civicEnd :: "'h \<Rightarrow> 'e"
    and formalRole :: "'h \<Rightarrow> 'f"
    and prudence justice :: "'h"
  assumes "civicEnd prudence = civicEnd justice"
    "formalRole prudence \<noteq> formalRole justice"
  shows "civicEnd prudence = civicEnd justice \<and> prudence \<noteq> justice"
  using assms by (rule legal_justice_and_political_prudence_can_share_a_common_good_while_retaining_different_formal_roles)

lemma the_name_royal_can_cover_another_rightly_ordered_government_while_excluding_a_perverted_government:
  fixes justRegime coveredByRoyalName :: "'f \<Rightarrow> bool"
    and otherRight corrupt :: "'f"
  assumes "justRegime otherRight \<and> \<not> justRegime corrupt"
    "\<forall> f. coveredByRoyalName f \<longleftrightarrow> justRegime f"
  shows "coveredByRoyalName otherRight \<and> \<not> coveredByRoyalName corrupt"
  using assms by blast

lemma the_name_derived_from_legislation_can_apply_to_another_holder_of_that_public_function:
  fixes legislates sharesGoverningFunction :: "'p \<Rightarrow> bool"
    and otherHolder :: "'p"
  assumes "legislates otherHolder"
    "\<forall> p. legislates p \<longrightarrow> sharesGoverningFunction p"
  shows "\<exists> p. legislates p \<and> sharesGoverningFunction p"
  using assms by blast

lemma the_objection_about_a_part_and_its_whole_reads_the_name_political_at_the_same_level_in_both_uses:
  fixes underGenus coordinate :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and royal political :: "'h"
  assumes "underGenus royal political"
    "\<forall> x y. underGenus x y \<longrightarrow> \<not> coordinate x y"
  shows "\<not> coordinate royal political"
  using assms by blast

lemma identical_public_business_identifies_rulers_and_citizens_habits_only_under_a_purely_material_criterion:
  fixes deed :: "'h \<Rightarrow> 'a"
    and royal civic :: "'h"
  assumes "deed royal = deed civic"
    "\<forall> x y. deed x = deed y \<longrightarrow> x = y"
  shows "royal = civic"
  using assms by blast

lemma individual_self_direction_exhausts_the_citizens_tasks_only_if_every_end_of_a_citizen_is_private:
  fixes civic privateGoal selfDirectionSuffices :: "'e \<Rightarrow> bool"
  assumes "\<forall> e. civic e \<longrightarrow> privateGoal e"
    "\<forall> e. privateGoal e \<longrightarrow> selfDirectionSuffices e"
  shows "\<forall> e. civic e \<longrightarrow> selfDirectionSuffices e"
  using assms by blast

lemma aristotles_distinction_between_legislation_and_civic_particulars_supplies_two_different_objects_of_direction:
  fixes scope :: "'h \<Rightarrow> 's"
    and legislation particularPolitics :: "'h"
    and general particular :: "'s"
  assumes "scope legislation = general \<and> scope particularPolitics = particular"
    "general \<noteq> particular"
  shows "legislation \<noteq> particularPolitics"
  using assms by metis

lemma retaining_a_common_name_for_one_member_of_a_division_need_not_identify_that_member_with_the_whole_domain:
  fixes broadPolitical narrowPolitical :: "'h \<Rightarrow> bool"
    and legislativeOffice :: "'h"
  assumes "broadPolitical legislativeOffice \<and> \<not> narrowPolitical legislativeOffice"
  shows "\<not> (\<forall> h. broadPolitical h \<longleftrightarrow> narrowPolitical h)"
  using assms by blast

lemma the_same_deed_under_a_general_directive_and_a_particular_citizens_office_can_specify_different_habits:
  fixes deed :: "'h \<Rightarrow> 'a"
    and scope :: "'h \<Rightarrow> 'f"
    and ruler citizen :: "'h"
  assumes "deed ruler = deed citizen"
    "scope ruler \<noteq> scope citizen"
  shows "deed ruler = deed citizen \<and> ruler \<noteq> citizen"
  using assms by (rule different_formal_objects_distinguish_prudence_from_another_intellectual_habit)

lemma a_public_end_for_self_direction_can_exceed_the_range_of_private_concern:
  fixes civicOffice privateConcern :: "'e \<Rightarrow> bool"
    and commonGood :: "'e"
  assumes "civicOffice commonGood"
    "\<not> privateConcern commonGood"
  shows "\<not> (\<forall> e. civicOffice e \<longrightarrow> privateConcern e)"
  using assms by (rule governance_of_a_whole_community_extends_to_more_than_a_private_end)

lemma the_objection_about_wealth_treats_an_instrument_of_the_household_as_its_ultimate_end:
  fixes endOf :: "'h \<Rightarrow> 'e"
    and household :: "'h"
    and wealth livingWell :: "'e"
  assumes "endOf household = wealth"
    "wealth \<noteq> livingWell"
  shows "endOf household \<noteq> livingWell"
  using assms by metis

lemma a_skillful_household_manager_outside_virtue_yields_the_objection_under_an_unrestricted_account_of_household_prudence:
  fixes managesParticulars virtuous completelyPrudent :: "'p \<Rightarrow> bool"
    and manager :: "'p"
  assumes "managesParticulars manager \<and> \<not> virtuous manager"
    "\<forall> p. completelyPrudent p \<longrightarrow> virtuous p"
  shows "\<not> (\<forall> p. managesParticulars p \<longrightarrow> completelyPrudent p)"
  using assms by blast

lemma the_objection_from_paternal_authority_assumes_every_household_office_requires_a_separately_named_species:
  fixes namedSpecies :: "'h \<Rightarrow> bool"
    and household paternal :: "'h"
  assumes "\<not> namedSpecies paternal"
    "namedSpecies household \<longrightarrow> namedSpecies paternal"
  shows "\<not> namedSpecies household"
  using assms by blast

lemma the_ethics_lists_household_direction_alongside_legal_and_civic_direction:
  fixes governsSeveral householdKind :: "'h \<Rightarrow> bool"
    and economics :: "'h"
  assumes "governsSeveral economics \<and> householdKind economics"
  shows "\<exists> h. governsSeveral h \<and> householdKind h"
  using assms by blast

lemma wealth_serving_household_life_is_instrumental_under_the_earlier_account_of_natural_and_artificial_wealth:
  fixes subordinate :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and natural artificial :: "'g \<Rightarrow> bool"
    and householdLife resource :: "'g"
  assumes "\<forall> g. natural g \<longrightarrow> subordinate g householdLife"
    "\<forall> g. artificial g \<longrightarrow> (\<exists> n. natural n \<and> subordinate g n)"
    "natural resource \<or> artificial resource"
  shows "\<not> final_good subordinate resource"
proof (rule wealth_instrumental[where life=householdLife and natural=natural and artificial=artificial])
  show "natural resource \<or> artificial resource" by (rule assms(3))
  show "\<And>x. natural x \<Longrightarrow> subordinate x householdLife" using assms(1) by blast
  show "\<And>x. artificial x \<Longrightarrow> \<exists>n. natural n \<and> subordinate x n" using assms(2) by blast
qed

lemma competence_at_one_household_task_does_not_suffice_for_the_good_of_the_household_as_a_whole:
  fixes managesParticulars virtuous householdFlourishing :: "'p \<Rightarrow> bool"
    and manager :: "'p"
  assumes "managesParticulars manager \<and> \<not> virtuous manager"
    "\<forall> p. householdFlourishing p \<longrightarrow> virtuous p"
  shows "managesParticulars manager \<and> \<not> householdFlourishing manager"
  using assms by blast

lemma a_similarity_between_domestic_and_civic_office_need_not_extend_to_equal_jurisdiction:
  fixes directsHousehold hasFullCivicJurisdiction :: "'h \<Rightarrow> bool"
    and domesticOffice :: "'h"
  assumes "directsHousehold domesticOffice"
    "\<not> hasFullCivicJurisdiction domesticOffice"
  shows "\<not> (\<forall> h. directsHousehold h \<longrightarrow> hasFullCivicJurisdiction h)"
  using assms by blast

lemma the_objection_from_art_excludes_public_prudence_only_under_an_exclusive_classification:
  fixes craft civicPrudence :: "'o \<Rightarrow> bool"
    and office :: "'o"
  assumes "craft office"
    "\<forall> x. craft x \<longrightarrow> \<not> civicPrudence x"
  shows "\<not> civicPrudence office"
  using assms by blast

lemma the_analogy_with_other_civic_occupations_treats_subordination_to_public_government_as_sufficient_for_the_same_classification:
  fixes civicOccupation specialPrudence :: "'o \<Rightarrow> bool"
    and craft protection :: "'o"
  assumes "civicOccupation craft \<and> civicOccupation protection"
    "\<not> specialPrudence craft"
    "\<forall> x y. civicOccupation x \<longrightarrow> civicOccupation y \<longrightarrow> (specialPrudence x \<longleftrightarrow> specialPrudence y)"
  shows "\<not> specialPrudence protection"
  using assms by blast

lemma the_contribution_of_courage_does_not_exclude_prudential_direction_without_an_exclusivity_premise:
  fixes needsCourage needsPrudence :: "'o \<Rightarrow> bool"
    and office :: "'o"
  assumes "needsCourage office"
    "\<forall> x. needsCourage x \<longrightarrow> \<not> needsPrudence x"
  shows "\<not> needsPrudence office"
  using assms by blast

lemma the_contrary_in_proverbs_places_public_responsibility_under_the_norm_of_counsel:
  fixes callsForCounsel directedByPrudence :: "'o \<Rightarrow> bool"
    and publicOffice :: "'o"
  assumes "callsForCounsel publicOffice"
    "\<forall> x. callsForCounsel x \<longrightarrow> directedByPrudence x"
  shows "directedByPrudence publicOffice"
  using assms by blast

lemma a_technical_aspect_and_an_order_to_the_common_good_can_belong_to_the_same_public_office:
  fixes hasTechnicalAspect orderedToCommonGood underPrudence :: "'o \<Rightarrow> bool"
    and office :: "'o"
  assumes "hasTechnicalAspect office \<and> orderedToCommonGood office"
    "\<forall> x. orderedToCommonGood x \<longrightarrow> underPrudence x"
  shows "hasTechnicalAspect office \<and> underPrudence office"
  using assms by blast

lemma the_whole_common_good_can_differentiate_a_public_protective_office_from_one_ordered_to_a_particular_utility:
  fixes endOf :: "'o \<Rightarrow> 'e"
    and publicProtection particularBusiness :: "'o"
    and commonGood particularUtility :: "'e"
  assumes "endOf publicProtection = commonGood"
    "endOf particularBusiness = particularUtility"
    "commonGood \<noteq> particularUtility"
  shows "publicProtection \<noteq> particularBusiness"
  using assms by metis

lemma the_virtue_of_courage_in_execution_and_the_virtue_of_prudence_in_direction_can_both_be_relevant:
  fixes directs carriesOut :: "'o \<Rightarrow> 'a \<Rightarrow> bool"
    and prudence courage :: "'o"
    and duty :: "'a"
  assumes "directs prudence duty"
    "carriesOut courage duty"
  shows "\<exists> a. directs prudence a \<and> carriesOut courage a"
  using assms by blast

end
