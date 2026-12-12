theory Shared_Pasture_And_The_Titles_Of_Ecclesiastical_Goods_Disputed
  imports Sustaining_The_Ministry_And_Specifying_A_Rate_Disputed
begin

lemma the_property_objection_counts_the_clerics_own_maintenance_as_the_only_purpose_of_all_the_receipts:
  fixes alreadySupported furtherReceiptsNeeded :: "'p \<Rightarrow> bool"
    and cleric :: "'p"
  assumes "alreadySupported cleric"
    "\<forall> p. alreadySupported p \<longrightarrow> \<not> furtherReceiptsNeeded p"
  shows "\<not> furtherReceiptsNeeded cleric"
  using assms by blast

lemma a_different_parish_of_residence_and_parish_of_cultivation_defeat_a_single_undifferentiated_geographical_test:
  fixes residence fieldLocation :: "'p \<Rightarrow> 'l"
    and cultivator :: "'p"
  assumes "residence cultivator \<noteq> fieldLocation cultivator"
  shows "\<not> (\<forall> p. residence p = fieldLocation p)"
  using assms by blast

lemma a_lay_beneficiary_challenges_an_exclusive_claim_about_receipt_of_proceeds:
  fixes holdsTitheRight mayUseProceeds :: "'p \<Rightarrow> bool"
    and layRecipient :: "'p"
  assumes "mayUseProceeds layRecipient"
    "\<not> holdsTitheRight layRecipient"
  shows "\<not> (\<forall> p. mayUseProceeds p \<longrightarrow> holdsTitheRight p)"
  using assms by (rule material_use_of_tithes_can_extend_beyond_the_holder_of_the_right)

lemma the_appeal_to_numbers_extends_the_levitical_provision_through_an_asserted_succession_in_ministry:
  fixes succeedsInMinistry dueSupportBySuccession :: "'p \<Rightarrow> bool"
    and minister :: "'p"
  assumes "succeedsInMinistry minister"
    "\<forall> p. succeedsInMinistry p \<longrightarrow> dueSupportBySuccession p"
  shows "dueSupportBySuccession minister"
  using assms by blast

lemma income_beyond_a_ministers_personal_needs_can_still_be_required_for_assistance_to_the_poor:
  fixes personalNeedsMet reliefFunded bothPurposesMet :: "'n \<Rightarrow> bool"
    and budget :: "'n"
  assumes "personalNeedsMet budget"
    "\<not> reliefFunded budget"
    "\<forall> n. bothPurposesMet n \<longrightarrow> reliefFunded n"
  shows "personalNeedsMet budget \<and> \<not> bothPurposesMet budget"
  using assms by blast

lemma for_quarter_year_and_three_quarters_of_pasture_a_twelve_unit_claim_splits_three_and_nine:
  "let totalClaim = (12 :: nat); inFirstParish = totalClaim * 3 div 12;
      inOtherParish = totalClaim * 9 div 12 in
   inFirstParish = 3 \<and> inOtherParish = 9 \<and> inFirstParish + inOtherParish = totalClaim"
  by (simp add: Let_def)

lemma a_delegated_collection_or_transfer_of_proceeds_need_not_transfer_the_underlying_spiritual_title:
  fixes grantedProceeds canReceive hasTitheTitle :: "'p \<Rightarrow> bool"
    and beneficiary :: "'p"
  assumes "grantedProceeds beneficiary"
    "\<forall> p. grantedProceeds p \<longrightarrow> canReceive p"
    "\<not> hasTitheTitle beneficiary"
  shows "\<exists> p. canReceive p \<and> \<not> hasTitheTitle p"
  using assms by blast

lemma a_clerics_private_field_can_fall_under_a_territorial_rule_without_deciding_the_status_of_church_property:
  fixes locatedInParish privatelyHeld owesParishTithe :: "'g \<Rightarrow> bool"
    and field :: "'g"
  assumes "locatedInParish field"
    "privatelyHeld field"
    "\<forall> g. locatedInParish g \<longrightarrow> privatelyHeld g \<longrightarrow> owesParishTithe g"
  shows "owesParishTithe field"
  using assms by blast

lemma a_religious_cleric_subject_to_a_land_obligation_would_refute_a_blanket_personal_exemption:
  fixes cleric liableOnLand :: "'p \<Rightarrow> bool"
    and religiousCleric :: "'p"
  assumes "cleric religiousCleric"
    "liableOnLand religiousCleric"
  shows "\<not> (\<forall> p. cleric p \<longrightarrow> \<not> liableOnLand p)"
  using assms by blast

lemma numbers_allows_levites_who_receive_tithes_to_make_a_further_payment_to_the_high_priest:
  fixes receivesFirstTithe owesFurtherTithe :: "'p \<Rightarrow> bool"
    and levite :: "'p"
  assumes "receivesFirstTithe levite"
    "owesFurtherTithe levite"
  shows "\<exists> p. receivesFirstTithe p \<and> owesFurtherTithe p"
  using assms by blast

lemma the_objection_from_relief_for_the_poor_treats_every_beneficiary_as_sharing_a_clerical_exemption:
  fixes receivesSupport exempt :: "'p \<Rightarrow> bool"
    and poorPerson :: "'p"
  assumes "receivesSupport poorPerson"
    "\<not> exempt poorPerson"
  shows "\<not> (\<forall> p. receivesSupport p \<longrightarrow> exempt p)"
  using assms by blast

lemma the_decretal_cited_by_aquinas_identifies_clerical_exaction_from_clerics_as_a_distinct_case:
  fixes clericalExaction fallsUnderCitedDisapproval :: "'a \<Rightarrow> bool"
    and demand :: "'a"
  assumes "clericalExaction demand"
    "\<forall> a. clericalExaction a \<longrightarrow> fallsUnderCitedDisapproval a"
  shows "fallsUnderCitedDisapproval demand"
  using assms by blast

lemma one_cleric_can_owe_on_a_private_field_and_hold_an_ecclesiastical_field_under_a_different_title:
  fixes heldByOffice heldPrivately liable :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and cleric :: "'p"
    and benefice inheritance :: "'g"
  assumes "heldByOffice cleric benefice"
    "heldPrivately cleric inheritance"
    "\<forall> p g. heldByOffice p g \<longrightarrow> \<not> liable p g"
    "\<forall> p g. heldPrivately p g \<longrightarrow> liable p g"
  shows "\<not> liable cleric benefice \<and> liable cleric inheritance"
  using assms by (rule a_cleric_can_owe_a_tithe_on_private_property_under_another_title)

lemma a_special_concession_can_modify_the_general_liability_of_a_religious_community_without_pastoral_charge:
  fixes underCommonRule privilegeApplies liable :: "'p \<Rightarrow> bool"
    and religious :: "'p"
  assumes "underCommonRule religious"
    "\<not> privilegeApplies religious"
    "\<forall> p. underCommonRule p \<longrightarrow> (\<not> privilegeApplies p) \<longrightarrow> liable p"
  shows "liable religious"
  using assms by blast

lemma paying_a_tenth_of_a_tithe_is_a_further_assessment_on_the_share_already_received:
  fixes originalHarvest firstShare onwardShare :: "'g \<Rightarrow> nat"
    and crop :: "'g"
  assumes "originalHarvest crop = 100"
    "firstShare crop = originalHarvest crop div 10"
    "onwardShare crop = firstShare crop div 10"
  shows "firstShare crop = 10 \<and> onwardShare crop = 1"
  using assms by simp

lemma a_person_receiving_relief_from_the_distributed_goods_need_not_hold_the_official_title_of_collection:
  fixes holdsTitheRight mayUseProceeds :: "'p \<Rightarrow> bool"
    and poorRecipient :: "'p"
  assumes "mayUseProceeds poorRecipient"
    "\<not> holdsTitheRight poorRecipient"
  shows "\<not> (\<forall> p. mayUseProceeds p \<longrightarrow> holdsTitheRight p)"
  using assms by (rule material_use_of_tithes_can_extend_beyond_the_holder_of_the_right)

end
