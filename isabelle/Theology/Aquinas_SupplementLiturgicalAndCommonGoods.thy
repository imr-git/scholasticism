theory Aquinas_SupplementLiturgicalAndCommonGoods
  imports Aquinas_SupplementScopeOfBenefit
begin

lemma greater_penal_cost_to_the_agent_need_not_imply_greater_transfer_to_a_beneficiary:
  fixes costFast costPrayer transferFast transferPrayer :: "nat"
  assumes "costPrayer < costFast"
      "transferFast \<le> transferPrayer"
  shows "costPrayer < costFast \<and> \<not> transferPrayer < transferFast"
  using assms by arith

lemma a_fourth_practice_can_be_an_effective_suffrage_without_being_intrinsically_one_of_the_three_chief_forms:
  fixes fasting :: "'e"
    and useful intrinsicallyChief :: "'e \<Rightarrow> bool"
  assumes "useful fasting \<and> \<not> intrinsicallyChief fasting"
  shows "\<not> ((\<forall> w. useful w \<longrightarrow> intrinsicallyChief w))"
  using assms by blast

lemma priority_in_effect_for_a_recipient_does_not_establish_priority_in_communicating_an_effect_to_another:
  fixes baptism :: "'e"
    and efficaciousForRecipient transferableFromRite :: "'e \<Rightarrow> bool"
  assumes "efficaciousForRecipient baptism \<and> \<not> transferableFromRite baptism"
  shows "\<not> ((\<forall> r. efficaciousForRecipient r \<longrightarrow> transferableFromRite r))"
  using assms by blast

lemma a_report_of_baptism_on_behalf_of_others_licenses_the_practice_only_if_the_apostle_endorses_the_reported_belief:
  fixes practice :: "'e"
    and reported endorsed :: "'e \<Rightarrow> bool"
  assumes "reported practice \<and> \<not> endorsed practice"
  shows "\<not> ((\<forall> p. reported p \<longrightarrow> endorsed p))"
  using assms by blast

lemma identity_of_the_offered_sacrifice_does_not_establish_identity_of_all_the_prayers_in_two_masses:
  fixes general funeral :: "'e"
    and sacrifice prayers :: "'e \<Rightarrow> nat"
  assumes "sacrifice general = sacrifice funeral"
      "prayers general \<noteq> prayers funeral"
  shows "\<not> ((\<forall> x y. sacrifice x = sacrifice y \<longrightarrow> prayers x = prayers y))"
  using assms by blast

lemma an_offering_of_wax_or_oil_need_not_add_a_new_principal_class_if_it_is_an_instance_of_almsgiving:
  fixes wax oil :: "'e"
    and offering alms :: "'e \<Rightarrow> bool"
  assumes "offering wax \<and> alms wax"
      "offering oil \<and> alms oil"
  shows "(offering wax \<and> alms wax) \<and> (offering oil \<and> alms oil)"
  using assms by blast

datatype principal_suffrage = EucharisticOffering | AlmsgivingAsSuffrage | PrayerAsSuffrage
datatype bond_of_suffrage = CharityInCommunion | DirectedIntention
fun principal_bond :: "principal_suffrage \<Rightarrow> bond_of_suffrage" where
 "principal_bond EucharisticOffering = CharityInCommunion" |
 "principal_bond AlmsgivingAsSuffrage = CharityInCommunion" |
 "principal_bond PrayerAsSuffrage = DirectedIntention"
lemma the_three_principal_practices_realize_two_distinct_bonds_charity_in_communion_and_directed_petition:
 "(principal_bond p = DirectedIntention \<longleftrightarrow> p = PrayerAsSuffrage) \<and> (principal_bond p = CharityInCommunion \<longleftrightarrow> p = EucharisticOffering \<or> p = AlmsgivingAsSuffrage)"
 by (cases p; simp)

lemma comparative_medicinal_value_and_comparative_transferability_measure_different_effects:
  fixes fast alms :: "'e"
    and medicinal communicative :: "'e \<Rightarrow> nat"
  assumes "medicinal alms < medicinal fast \<and> communicative fast < communicative alms"
  shows "\<not> ((\<forall> x y. medicinal x < medicinal y \<longrightarrow> communicative x < communicative y))"
  using assms by (metis less_asym)

lemma an_external_intention_can_qualify_a_fast_without_being_an_intrinsic_feature_of_fasting:
  fixes fast :: "'e"
    and directed intrinsicallyDirected :: "'e \<Rightarrow> bool"
  assumes "directed fast \<and> \<not> intrinsicallyDirected fast"
  shows "\<not> ((\<forall> a. directed a \<longrightarrow> intrinsicallyDirected a))"
  using assms by blast

lemma the_recipient_limit_on_baptismal_regeneration_does_not_limit_every_meritorious_act_of_its_minister:
  fixes baptized other :: "'e"
    and regenerationFromRite :: "'e \<Rightarrow> bool"
    and benefitFromMinistersAct :: "'e \<Rightarrow> bool"
  assumes "regenerationFromRite baptized"
      "\<not> regenerationFromRite other \<and> benefitFromMinistersAct other"
  shows "baptized \<noteq> other \<and> benefitFromMinistersAct other"
  using assms by auto

lemma the_reading_from_christs_resurrection_connects_forgiveness_to_resurrection_without_requiring_proxy_baptism:
  fixes humanRise christRise forgiveness :: "bool"
  assumes "\<not> humanRise \<longrightarrow> \<not> christRise"
      "forgiveness \<longrightarrow> christRise"
  shows "\<not> humanRise \<longrightarrow> \<not> forgiveness"
  using assms by blast

lemma an_identical_sacrifice_allows_differences_from_prayer_intention_devotion_and_intercession:
  fixes general funeral :: "'e"
    and sacrificialGood targetedPetition :: "'e \<Rightarrow> nat"
  assumes "sacrificialGood general = sacrificialGood funeral"
      "targetedPetition general < targetedPetition funeral"
  shows "sacrificialGood general = sacrificialGood funeral \<and> targetedPetition general \<noteq> targetedPetition funeral"
  using assms by auto

lemma dedicating_material_offerings_to_worship_or_to_the_use_of_the_faithful_can_bring_them_under_alms:
  fixes gift :: "'e"
    and forWorship forFaithful alms :: "'e \<Rightarrow> bool"
  assumes "forWorship gift \<or> forFaithful gift"
      "(\<forall> g. forWorship g \<longrightarrow> alms g)"
      "(\<forall> g. forFaithful g \<longrightarrow> alms g)"
  shows "alms gift"
  using assms by blast

lemma a_publicly_named_departed_beneficiary_would_lack_the_promised_benefit_if_no_form_could_extend_to_the_departed:
  fixes named :: "'e"
    and publicGrant mayBenefit :: "'e \<Rightarrow> bool"
  assumes "publicGrant named"
      "(\<forall> p. publicGrant p \<longrightarrow> mayBenefit p)"
  shows "mayBenefit named"
  using assms by blast

lemma a_fortiori_transfer_from_a_private_work_to_common_merit_depends_on_the_communitys_actual_application:
  fixes recipient :: "'e"
    and privateAid commonAid communityDesignates :: "'e \<Rightarrow> bool"
  assumes "privateAid recipient"
      "communityDesignates recipient"
      "(\<forall> p. privateAid p \<longrightarrow> communityDesignates p \<longrightarrow> commonAid p)"
  shows "commonAid recipient"
  using assms by blast

lemma membership_within_the_churchs_sphere_of_suffrages_does_not_itself_authorize_every_applicant_to_designate_a_beneficiary:
  fixes deceased :: "'e"
    and availableForSuffrage individuallyAssignable :: "'e \<Rightarrow> bool"
  assumes "availableForSuffrage deceased \<and> \<not> individuallyAssignable deceased"
  shows "\<not> ((\<forall> p. availableForSuffrage p \<longrightarrow> individuallyAssignable p))"
  using assms by blast

lemma inability_to_perform_the_prescribed_work_excludes_a_direct_grant_to_its_doer:
  fixes departed :: "'e"
    and doesWork directlyReceives :: "'e \<Rightarrow> bool"
  assumes "(\<forall> p. directlyReceives p \<longrightarrow> doesWork p)"
      "\<not> doesWork departed"
  shows "\<not> directlyReceives departed"
  using assms by blast

lemma the_need_for_a_fitting_cause_excludes_indiscriminate_grant_of_the_proposed_release:
  fixes instanceCase :: "'e"
    and fittingCause authorized :: "'e \<Rightarrow> bool"
  assumes "(\<forall> c. authorized c \<longrightarrow> fittingCause c)"
      "\<not> fittingCause instanceCase"
  shows "\<not> authorized instanceCase"
  using assms by blast

datatype indulgence_formula = DoerOnly | DoerAndDesignatedDeparted
fun indirect_application :: "indulgence_formula \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool" where
 "indirect_application DoerOnly cause work named = False" |
 "indirect_application DoerAndDesignatedDeparted cause work named = (cause \<and> work \<and> named)"
lemma only_a_grant_whose_terms_extend_to_a_designated_departed_beneficiary_has_the_indirect_effect_in_the_sources_example:
 "indirect_application formula cause work named \<longleftrightarrow> formula = DoerAndDesignatedDeparted \<and> cause \<and> work \<and> named"
 by (cases formula; simp)

end
