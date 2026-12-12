theory Bodily_Signs_And_Dedication_To_Divine_Service_Disputed
  imports Ends_Of_Offering_And_Measures_Of_Religious_Praise_Disputed
begin

lemma excluding_every_bodily_act_requires_reading_johns_spiritual_requirement_as_exhaustive:
  fixes bodily internalAct servesWorship :: "'a \<Rightarrow> bool"
    and gesture :: "'a"
  assumes "bodily gesture"
    "\<forall> a. bodily a \<longrightarrow> \<not> internalAct a"
    "\<forall> a. servesWorship a \<longrightarrow> internalAct a"
  shows "\<not> servesWorship gesture"
  using assms by blast

lemma the_objection_about_inferior_creatures_turns_on_what_the_outward_offering_signifies:
  fixes impliesCreaturelyNeed fittingHonor :: "'a \<Rightarrow> bool"
    and offering :: "'a"
  assumes "impliesCreaturelyNeed offering"
    "\<forall> a. impliesCreaturelyNeed a \<longrightarrow> \<not> fittingHonor a"
  shows "\<not> fittingHonor offering"
  using assms by blast

lemma the_appeal_to_seneca_requires_applying_his_criticism_of_specific_offerings_to_all_bodily_signs:
  fixes bodily attributesMortalNeed openToCritique :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. bodily a \<longrightarrow> attributesMortalNeed a"
    "\<forall> a. attributesMortalNeed a \<longrightarrow> openToCritique a"
  shows "\<forall> a. bodily a \<longrightarrow> openToCritique a"
  using assms by blast

lemma the_psalms_mention_of_heart_and_flesh_supplies_two_dimensions_of_one_address:
  fixes heartRejoices fleshRejoices inwardParticipation outwardParticipation :: "'a \<Rightarrow> bool"
    and address :: "'a"
  assumes "heartRejoices address"
    "fleshRejoices address"
    "\<forall> a. heartRejoices a \<longrightarrow> inwardParticipation a"
    "\<forall> a. fleshRejoices a \<longrightarrow> outwardParticipation a"
  shows "inwardParticipation address \<and> outwardParticipation address"
  using assms by blast

lemma reading_john_as_identifying_the_principal_act_leaves_room_for_a_sign_that_serves_that_act:
  fixes principalAct internalAct servesWorship :: "'a \<Rightarrow> bool"
    and sign :: "'a"
  assumes "\<forall> a. principalAct a \<longrightarrow> internalAct a"
    "\<not> internalAct sign"
    "servesWorship sign"
  shows "servesWorship sign \<and> \<not> principalAct sign"
  using assms by blast

lemma a_visible_sacrifice_can_refer_to_an_interior_act_without_ascribing_material_need_to_god:
  fixes signifies :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and acceptedInteriorAct answersMaterialNeed :: "'a \<Rightarrow> bool"
    and visible inward :: "'a"
  assumes "signifies visible inward"
    "acceptedInteriorAct inward"
    "\<not> answersMaterialNeed visible"
  shows "(\<exists> a. signifies visible a \<and> acceptedInteriorAct a) \<and> \<not> answersMaterialNeed visible"
  using assms by blast

lemma a_sign_evoking_spiritual_attention_is_distinguishable_from_a_gift_treated_as_pleasing_in_itself:
  fixes bodily signOfInteriorAct offeredAsPleasingInItself :: "'a \<Rightarrow> bool"
    and sign :: "'a"
  assumes "bodily sign"
    "signOfInteriorAct sign"
    "\<not> offeredAsPleasingInItself sign"
  shows "(\<exists> a. bodily a \<and> signOfInteriorAct a) \<and> \<not> (\<forall> a. bodily a \<longrightarrow> offeredAsPleasingInItself a)"
  using assms by blast

lemma the_objection_from_generality_needs_general_command_and_special_essence_to_be_incompatible:
  fixes generalInScope :: "'v \<Rightarrow> bool"
    and sanctity religion :: "'v"
  assumes "generalInScope sanctity"
    "\<not> generalInScope religion"
  shows "sanctity \<noteq> religion"
  using assms by metis

lemma the_argument_from_purity_to_temperance_needs_all_purity_to_be_classified_by_its_bodily_object:
  fixes pure ascribedToTemperance belongsToJustice :: "'a \<Rightarrow> bool"
    and sanctity :: "'a"
  assumes "pure sanctity"
    "\<forall> a. pure a \<longrightarrow> ascribedToTemperance a"
    "\<forall> a. ascribedToTemperance a \<longrightarrow> \<not> belongsToJustice a"
  shows "\<not> belongsToJustice sanctity"
  using assms by blast

lemma the_distinct_entries_for_sanctity_and_religion_imply_distinct_realities_only_under_an_injective_classification:
  fixes namedVirtue :: "'n \<Rightarrow> 'v"
    and holinessName religionName :: "'n"
  assumes "holinessName \<noteq> religionName"
    "\<forall> n m. namedVirtue n = namedVirtue m \<longrightarrow> n = m"
  shows "namedVirtue holinessName \<noteq> namedVirtue religionName"
  using assms by blast

lemma luke_places_divine_service_and_holiness_together_in_the_same_work:
  fixes inHoliness servesGod religiousService :: "'a \<Rightarrow> bool"
    and work :: "'a"
  assumes "inHoliness work \<and> servesGod work"
    "\<forall> a. servesGod a \<longrightarrow> religiousService a"
  shows "\<exists> a. inHoliness a \<and> religiousService a"
  using assms by blast

lemma a_command_with_general_scope_can_direct_an_act_having_the_immediate_object_of_another_virtue:
  fixes otherVirtuousWork directedToDivineGood properCulticAct :: "'a \<Rightarrow> bool"
    and work :: "'a"
  assumes "otherVirtuousWork work"
    "directedToDivineGood work"
    "\<not> properCulticAct work"
  shows "\<exists> a. otherVirtuousWork a \<and> directedToDivineGood a \<and> \<not> properCulticAct a"
  using assms by (rule sanctity_can_refer_works_of_other_virtues_to_divine_service)

lemma the_purity_temperance_produces_can_be_considered_apart_from_the_dedication_specifying_sanctity:
  fixes pure dedicatedToGod sanctifiedUnderThisAspect :: "'a \<Rightarrow> bool"
    and undedicated :: "'a"
  assumes "pure undedicated"
    "\<not> dedicatedToGod undedicated"
    "\<forall> a. sanctifiedUnderThisAspect a \<longrightarrow> dedicatedToGod a"
  shows "pure undedicated \<and> \<not> sanctifiedUnderThisAspect undedicated"
  using assms by blast

lemma a_distinction_of_descriptions_in_a_list_can_preserve_identity_of_the_underlying_virtue:
  fixes underlyingVirtue :: "'n \<Rightarrow> 'v"
    and holinessName religionName :: "'n"
    and disposition :: "'v"
  assumes "holinessName \<noteq> religionName"
    "underlyingVirtue holinessName = disposition"
    "underlyingVirtue religionName = disposition"
  shows "holinessName \<noteq> religionName \<and> underlyingVirtue holinessName = underlyingVirtue religionName"
  using assms by metis

end
