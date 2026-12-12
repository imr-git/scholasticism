theory Aquinas_SupplementDeterminingAnOrdainedPower
  imports Aquinas_SupplementParticipationAndSacramentalOrder
begin

lemma divine_efficacy_sets_a_requirement_of_explicit_invocation_only_if_every_source_of_efficacy_must_be_named:
  fixes formOfOrders :: "'e"
    and derivesFromGod mustMentionDivinePower invokesTrinity :: "'e \<Rightarrow> bool"
  assumes "derivesFromGod formOfOrders"
      "(\<forall> x. derivesFromGod x \<longrightarrow> mustMentionDivinePower x)"
      "(\<forall> x. mustMentionDivinePower x \<longrightarrow> invokesTrinity x)"
  shows "invokesTrinity formOfOrders"
  using assms by blast

lemma mere_ministerial_status_excludes_an_imperative_only_if_the_imperative_claims_principal_authority:
  fixes minister :: "'e"
    and hasPrincipalAuthority mayUseImperative :: "'e \<Rightarrow> bool"
  assumes "\<not> hasPrincipalAuthority minister"
      "(\<forall> x. mayUseImperative x \<longrightarrow> hasPrincipalAuthority x)"
  shows "\<not> mayUseImperative minister"
  using assms by blast

lemma a_rule_confining_words_to_constituents_would_exclude_a_later_exercise_of_power:
  fixes useOfOffice :: "'e"
    and constitutive shouldName :: "'e \<Rightarrow> bool"
  assumes "\<not> constitutive useOfOffice"
      "(\<forall> x. shouldName x \<longrightarrow> constitutive x)"
  shows "\<not> shouldName useOfOffice"
  using assms by blast

lemma a_common_last_end_requires_the_same_mention_of_reward_only_if_official_service_makes_no_difference:
  fixes other orders :: "'e"
    and orderedToReward mentionsReward :: "'e \<Rightarrow> bool"
  assumes "orderedToReward other \<and> orderedToReward orders"
      "\<not> mentionsReward other"
      "(\<forall> x y. orderedToReward x \<longrightarrow> orderedToReward y \<longrightarrow> (mentionsReward x \<longleftrightarrow> mentionsReward y))"
  shows "\<not> mentionsReward orders"
  using assms by blast

lemma the_homogeneous_transmission_of_ministerial_power_can_give_orders_a_distinct_way_of_signifying_its_source:
  fixes orders other :: "'e"
    and effectLikeMinistersPower expressByCommand :: "'e \<Rightarrow> bool"
  assumes "effectLikeMinistersPower orders \<and> \<not> effectLikeMinistersPower other"
      "(\<forall> x. effectLikeMinistersPower x \<longrightarrow> expressByCommand x)"
  shows "expressByCommand orders \<and> \<not> effectLikeMinistersPower other"
  using assms by blast

lemma the_bishops_derivative_power_over_the_office_is_compatible_with_ministerial_status_in_the_sacrament:
  fixes bishop :: "'e"
    and lowerOffice :: "'f"
    and fromPowerOf :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and authorityOver :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and principalInSacrament :: "'e \<Rightarrow> bool"
  assumes "fromPowerOf lowerOffice bishop"
      "\<not> principalInSacrament bishop"
      "(\<forall> p x. fromPowerOf p x \<longrightarrow> authorityOver x p)"
  shows "authorityOver bishop lowerOffice \<and> \<not> principalInSacrament bishop"
  using assms by blast

lemma use_can_be_an_effect_in_one_causal_order_and_the_end_in_another:
  fixes power use :: "'e"
    and efficientlyCauses isEndOf :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and admissibleForDefinition :: "'e \<Rightarrow> bool"
  assumes "efficientlyCauses power use"
      "isEndOf use power"
      "(\<forall> e. isEndOf e power \<longrightarrow> admissibleForDefinition e)"
  shows "efficientlyCauses power use \<and> admissibleForDefinition use"
  using assms by blast

lemma a_conditional_reward_for_faithful_execution_can_be_named_where_an_office_is_entrusted:
  fixes minister :: "'e"
    and entrustedOffice faithful entitledToReward :: "'e \<Rightarrow> bool"
  assumes "entrustedOffice minister"
      "(\<forall> x. entrustedOffice x \<longrightarrow> faithful x \<longrightarrow> entitledToReward x)"
  shows "faithful minister \<longrightarrow> entitledToReward minister"
  using assms by blast

lemma the_absence_of_sanctifying_power_in_an_implement_excludes_matter_only_if_all_matter_must_itself_house_that_power:
  fixes key :: "'e"
    and hasSanctifyingPower sacramentalMatter :: "'e \<Rightarrow> bool"
  assumes "\<not> hasSanctifyingPower key"
      "(\<forall> x. sacramentalMatter x \<longrightarrow> hasSanctifyingPower x)"
  shows "\<not> sacramentalMatter key"
  using assms by blast

lemma the_confirmation_comparison_requires_a_common_rule_about_prior_blessing_of_material:
  fixes ordinationItem :: "'e"
    and preblessed materialOfSevenfoldGift :: "'e \<Rightarrow> bool"
  assumes "\<not> preblessed ordinationItem"
      "(\<forall> x. materialOfSevenfoldGift x \<longrightarrow> preblessed x)"
  shows "\<not> materialOfSevenfoldGift ordinationItem"
  using assms by blast

lemma the_view_that_only_presentation_is_required_conflicts_with_matter_only_under_a_universal_contact_rule:
  fixes instrument :: "'e"
    and contactNecessary sacramentalMatter :: "'e \<Rightarrow> bool"
  assumes "\<not> contactNecessary instrument"
      "(\<forall> x. sacramentalMatter x \<longrightarrow> contactNecessary x)"
  shows "\<not> sacramentalMatter instrument"
  using assms by blast

lemma identifying_the_things_in_the_words_and_things_account_supplies_matter_for_orders:
  fixes orders :: "'e"
    and usesThing isMatterOf :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<exists> x. usesThing x orders)"
      "(\<forall> x r. usesThing x r \<longrightarrow> isMatterOf x r)"
  shows "(\<exists> x. isMatterOf x orders)"
  using assms by blast

lemma the_argument_from_baptism_to_orders_uses_the_greater_requirement_for_dispensation:
  fixes baptism order :: "'e"
    and greaterScope :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and requiresMatter :: "'e \<Rightarrow> bool"
  assumes "requiresMatter baptism"
      "greaterScope order baptism"
      "(\<forall> x y. greaterScope x y \<longrightarrow> requiresMatter y \<longrightarrow> requiresMatter x)"
  shows "requiresMatter order"
  using assms by blast

lemma a_requirement_to_bless_items_containing_the_efficacy_does_not_cover_every_instrument_that_specifies_an_office:
  fixes instrument :: "'e"
    and containsEfficacy specifiesPower :: "'e \<Rightarrow> bool"
  assumes "specifiesPower instrument"
      "\<not> containsEfficacy instrument"
  shows "\<not> ((\<forall> x. specifiesPower x \<longrightarrow> containsEfficacy x))"
  using assms by blast

lemma presenting_an_instrument_as_a_sign_and_touching_it_at_the_words_receive_are_separate_questions:
  fixes words item :: "'e"
    and powerFromMinister :: "bool"
    and indicatesPresentation :: "'e \<Rightarrow> bool"
    and suggestsContact :: "'e \<Rightarrow> bool"
  assumes "powerFromMinister"
      "indicatesPresentation item"
      "suggestsContact words"
  shows "(powerFromMinister \<and> indicatesPresentation item) \<and> suggestsContact words"
  using assms by blast

end
