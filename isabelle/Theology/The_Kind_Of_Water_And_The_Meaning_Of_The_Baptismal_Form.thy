theory The_Kind_Of_Water_And_The_Meaning_Of_The_Baptismal_Form
  imports Baptism_As_Applied_Washing_And_Its_Institution
begin

lemma seawater_refutes_a_demand_to_exclude_every_admixture_from_baptismal_water:
  fixes sea :: "'m"
    and eligible hasAdmixture :: "'m \<Rightarrow> bool"
  assumes "eligible sea"
    "hasAdmixture sea"
  shows "\<not> (\<forall> x. eligible x \<longrightarrow> \<not> hasAdmixture x)"
  using assms by blast

lemma the_seawater_case_can_satisfy_the_requirement_of_kind_while_failing_a_stricter_standard_of_purity:
  fixes sea :: "'m"
    and pureByExclusion waterKind eligible :: "'m \<Rightarrow> bool"
  assumes "waterKind sea \<and> \<not> pureByExclusion sea"
    "\<forall> x. eligible x \<longleftrightarrow> waterKind x"
  shows "eligible sea \<and> \<not> (\<forall> x. eligible x \<longrightarrow> pureByExclusion x)"
  using assms by blast

lemma the_solemn_admixture_of_chrism_would_exclude_solemn_water_if_any_admixture_were_disqualifying:
  fixes font :: "'m"
    and added eligible :: "'m \<Rightarrow> bool"
  assumes "added font \<and> eligible font"
  shows "\<not> (\<forall> w. added w \<longrightarrow> \<not> eligible w)"
  using assms by blast

lemma a_liquid_expressed_from_an_ineligible_mixture_may_itself_retain_the_kind_required_of_water:
  fixes mud water :: "'m"
    and waterKind eligible :: "'m \<Rightarrow> bool"
  assumes "\<forall> x. eligible x \<longleftrightarrow> waterKind x"
    "\<not> waterKind mud"
    "waterKind water"
  shows "\<not> eligible mud \<and> eligible water"
proof -
  have excluded: "\<not> eligible mud" by (rule an_admixture_is_decisive_if_it_changes_the_kind_of_liquid[where mixture=mud and retainsWaterKind=waterKind and materiallyEligible=eligible, OF assms(1,2)])
  from excluded assms(1,3) show ?thesis by blast
qed

lemma the_objection_about_christs_side_transfers_a_claim_about_elements_in_a_body_to_what_issues_from_it:
  fixes stream :: "'m"
    and fromMixedBody itselfMixed pureWater :: "'m \<Rightarrow> bool"
  assumes "fromMixedBody stream"
    "\<forall> x. fromMixedBody x \<longrightarrow> itselfMixed x"
    "\<forall> x. itselfMixed x \<longrightarrow> \<not> pureWater x"
  shows "\<not> pureWater stream"
  using assms by blast

lemma the_miraculous_outflow_defeats_the_inference_from_origin_in_a_mixed_body_to_identity_as_a_humor:
  fixes stream :: "'m"
    and fromBody trueWater humor :: "'m \<Rightarrow> bool"
  assumes "fromBody stream \<and> trueWater stream"
    "\<forall> x. trueWater x \<longrightarrow> \<not> humor x"
  shows "\<not> (\<forall> x. fromBody x \<longrightarrow> humor x)"
  using assms by blast

lemma the_lye_and_bath_cases_raise_the_question_whether_changed_sensible_qualities_require_a_changed_kind:
  fixes bath :: "'m"
    and eligible alteredInQuality :: "'m \<Rightarrow> bool"
  assumes "eligible bath \<and> alteredInQuality bath"
  shows "\<not> (\<forall> x. eligible x \<longrightarrow> \<not> alteredInQuality x)"
  using assms by blast

lemma an_altered_quality_alone_does_not_entail_incorporation_into_a_different_substantial_kind:
  fixes bath :: "'m"
    and alteredInQuality waterKind eligible :: "'m \<Rightarrow> bool"
  assumes "alteredInQuality bath \<and> waterKind bath"
    "\<forall> x. eligible x \<longleftrightarrow> waterKind x"
  shows "eligible bath \<and> \<not> (\<forall> x. alteredInQuality x \<longrightarrow> \<not> waterKind x)"
  using assms by blast

lemma an_analogy_of_origin_with_rain_does_not_supply_the_kind_of_a_liquid_without_a_rule_of_transfer:
  fixes rain rose :: "'m"
    and risesAsVapor eligible :: "'m \<Rightarrow> bool"
  assumes "risesAsVapor rain \<and> risesAsVapor rose"
    "eligible rain"
    "\<forall> x y. risesAsVapor x \<longrightarrow> risesAsVapor y \<longrightarrow> eligible x \<longrightarrow> eligible y"
  shows "eligible rose"
  using assms by blast

lemma a_common_description_of_formation_can_leave_rain_and_a_plant_liquid_on_opposite_sides_of_the_material_condition:
  fixes rain rose :: "'m"
    and waterKind eligible :: "'m \<Rightarrow> bool"
  assumes "waterKind rain"
    "\<not> waterKind rose"
    "\<forall> x. eligible x \<longleftrightarrow> waterKind x"
  shows "eligible rain \<and> \<not> eligible rose"
  using assms by blast

lemma the_contrary_argument_requires_water_in_its_own_kind_and_therefore_excludes_a_liquid_which_is_water_only_by_name:
  fixes sample :: "'m"
    and waterKind eligible :: "'m \<Rightarrow> bool"
  assumes "\<forall> x. eligible x \<longrightarrow> waterKind x"
    "\<not> waterKind sample"
  shows "\<not> eligible sample"
  using assms by blast

lemma the_priority_of_the_principal_agent_excludes_the_ministers_self_ascription_only_if_an_act_cannot_be_ascribed_to_an_instrument:
  fixes minister christ :: "'p"
    and mayBeNamed :: "'p \<Rightarrow> bool"
  assumes "minister \<noteq> christ"
    "\<forall> p. mayBeNamed p \<longrightarrow> p = christ"
  shows "\<not> mayBeNamed minister"
  using assms by blast

lemma the_greek_passive_can_express_the_ministerial_act_and_the_trinitarian_invocation_without_an_explicit_first_person_pronoun:
  fixes greek :: "'f"
    and expressesWashing invokesTrinity expressesBaptism saysI :: "'f \<Rightarrow> bool"
  assumes "expressesWashing greek"
    "invokesTrinity greek"
    "\<forall> x. expressesWashing x \<longrightarrow> invokesTrinity x \<longrightarrow> expressesBaptism x"
    "\<not> saysI greek"
  shows "expressesBaptism greek \<and> \<not> (\<forall> x. expressesBaptism x \<longrightarrow> saysI x)"
proof -
  have established: "expressesBaptism greek" by (rule the_words_identify_both_the_instrumental_act_and_its_principal_source[where form=greek and namesMinisterialWashing=expressesWashing and invokesTrinity=invokesTrinity and expressesBaptism=expressesBaptism, OF assms(1-3)])
  from established assms(4) show ?thesis by blast
qed

lemma the_analogy_with_teaching_requires_the_same_role_for_the_accompanying_words_in_teaching_and_in_baptism:
  fixes teaching baptism :: "'a"
    and commissioned requiresWordsNamingAct :: "'a \<Rightarrow> bool"
  assumes "commissioned teaching \<and> commissioned baptism"
    "\<not> requiresWordsNamingAct teaching"
    "\<forall> x y. commissioned x \<longrightarrow> commissioned y \<longrightarrow> requiresWordsNamingAct x \<longrightarrow> requiresWordsNamingAct y"
  shows "\<not> requiresWordsNamingAct baptism"
  using assms by blast

lemma trinitarian_invocation_is_consistent_with_an_unspecified_washing_and_therefore_cannot_alone_determine_its_sacramental_purpose:
  fixes action :: "'c"
    and invokes namesWashing valid :: "'c \<Rightarrow> bool"
  assumes "invokes action \<and> \<not> namesWashing action"
    "\<forall> c. valid c \<longrightarrow> namesWashing c"
  shows "\<not> valid action \<and> \<not> (\<forall> c. invokes c \<longrightarrow> valid c)"
  using assms by blast

lemma addressing_a_person_unable_to_hear_would_be_futile_if_the_sole_end_of_the_words_were_to_impart_understanding:
  fixes child :: "'p"
    and understands appropriateAddress :: "'p \<Rightarrow> bool"
  assumes "\<not> understands child"
    "\<forall> p. appropriateAddress p \<longrightarrow> understands p"
  shows "\<not> appropriateAddress child"
  using assms by blast

lemma words_ordered_to_an_effect_can_be_addressed_fittingly_even_where_the_recipient_does_not_understand:
  fixes recipient :: "'p"
    and effectIntended understands purposeful :: "'p \<Rightarrow> bool"
  assumes "effectIntended recipient \<and> \<not> understands recipient"
    "\<forall> p. effectIntended p \<longrightarrow> purposeful p"
  shows "purposeful recipient \<and> \<not> (\<forall> p. purposeful p \<longrightarrow> understands p)"
  using assms by blast

lemma the_baptism_of_a_multitude_does_not_fix_the_number_of_agents_acting_together_on_each_recipient:
  fixes groupGiven :: "'g"
    and manyRecipients jointAgentsForOne :: "'g \<Rightarrow> bool"
  assumes "manyRecipients groupGiven"
    "\<forall> g. manyRecipients g \<longrightarrow> jointAgentsForOne g"
  shows "jointAgentsForOne groupGiven"
  using assms by blast

lemma a_division_of_washing_and_speaking_between_two_agents_does_not_supply_a_single_agent_performing_both:
  fixes speaker washer :: "'p"
    and saysWords washes completes :: "'p \<Rightarrow> bool"
  assumes "saysWords speaker \<and> \<not> washes speaker"
    "washes washer \<and> \<not> saysWords washer"
    "\<forall> p. completes p \<longrightarrow> saysWords p \<and> washes p"
  shows "(\<not> completes speaker \<and> \<not> completes washer) \<and> (\<exists> p. saysWords p) \<and> (\<exists> p. washes p)"
  using assms by blast

lemma requiring_every_source_of_sacramental_power_to_be_explicitly_named_would_require_mention_of_the_passion:
  fixes passion :: "'e"
    and suppliesPower namedInForm :: "'e \<Rightarrow> bool"
  assumes "suppliesPower passion"
    "\<forall> x. suppliesPower x \<longrightarrow> namedInForm x"
  shows "namedInForm passion"
  using assms by blast

lemma the_passions_priority_to_the_minister_remains_compatible_with_its_instrumentality_relative_to_the_trinity:
  fixes trinity passion minister :: "'e"
    and superiorTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and highest :: "'e \<Rightarrow> bool"
  assumes "superiorTo passion minister"
    "superiorTo trinity passion"
    "\<forall> x y. superiorTo x y \<longrightarrow> \<not> highest y"
  shows "superiorTo passion minister \<and> \<not> highest passion"
  using assms by blast

lemma the_plurality_of_personal_properties_would_call_for_a_plural_invocation_if_only_personal_properties_were_meant_by_name:
  fixes trinitarian :: "'f"
    and hasThreePersonalNames needsPlural :: "'f \<Rightarrow> bool"
  assumes "hasThreePersonalNames trinitarian"
    "\<forall> f. hasThreePersonalNames f \<longrightarrow> needsPlural f"
  shows "needsPlural trinitarian"
  using assms by blast

lemma lombards_contrast_of_singular_and_plural_invocation_preserves_the_distinction_between_three_personal_names_and_one_divine_power:
  fixes singular plural :: "'f"
    and threeNames oneInvocation preservesForm valid :: "'f \<Rightarrow> bool"
  assumes "threeNames singular \<and> threeNames plural"
    "oneInvocation singular \<and> \<not> oneInvocation plural"
    "\<forall> x. threeNames x \<longrightarrow> (preservesForm x \<longleftrightarrow> oneInvocation x)"
    "\<forall> x. valid x \<longrightarrow> preservesForm x"
  shows "(preservesForm singular \<and> \<not> preservesForm plural) \<and> \<not> valid plural \<and> \<not> (\<forall> x. threeNames x \<longrightarrow> preservesForm x)"
  by (rule the_singular_invocation_can_name_each_person_while_the_plural_departs_from_the_prescribed_form[where singular=singular and plural=plural and threePersonalNames=threeNames and oneInvocation=oneInvocation and preservesForm=preservesForm and valid=valid, OF assms(1-4)])

lemma other_names_would_be_interchangeable_in_the_form_if_naming_the_same_person_were_the_whole_criterion:
  fixes customary alternate :: "'n"
    and denotes :: "'n \<Rightarrow> 'p"
    and acceptable :: "'n \<Rightarrow> bool"
  assumes "denotes customary = denotes alternate"
    "acceptable customary"
    "\<forall> x y. denotes x = denotes y \<longrightarrow> acceptable x \<longrightarrow> acceptable y"
  shows "acceptable alternate"
  using assms by blast

lemma sharing_a_personal_referent_does_not_make_every_title_the_customary_name_in_the_baptismal_form:
  fixes customary alternate :: "'n"
    and denotes :: "'n \<Rightarrow> 'p"
    and received permissible :: "'n \<Rightarrow> bool"
  assumes "denotes customary = denotes alternate"
    "received customary \<and> \<not> received alternate"
    "\<forall> n. permissible n \<longrightarrow> received n"
  shows "denotes customary = denotes alternate \<and> \<not> permissible alternate"
  using assms by blast

lemma the_matthean_commission_supplies_both_the_act_and_the_three_personal_names_from_which_the_formula_is_read:
  fixes commission :: "'f"
    and specifiesAct namesPersons :: "'f \<Rightarrow> bool"
  assumes "specifiesAct commission \<and> namesPersons commission"
  shows "\<exists> f. specifiesAct f \<and> namesPersons f"
  using assms by blast

end
