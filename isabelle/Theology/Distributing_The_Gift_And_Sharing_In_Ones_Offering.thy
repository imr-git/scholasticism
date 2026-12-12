theory Distributing_The_Gift_And_Sharing_In_Ones_Offering
  imports Words_Conferred_Office_And_The_Instant_Of_Concelebration
begin

lemma the_deacons_ministry_of_the_chalice_would_extend_to_the_body_only_if_equal_sacred_dignity_fixed_the_minister_of_each_kind:
  fixes cup loaf :: "'k"
    and equalDignity :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
    and deaconDistributes :: "'k \<Rightarrow> bool"
  assumes "deaconDistributes cup"
    "equalDignity cup loaf"
    "\<forall> x y. equalDignity x y \<longrightarrow> deaconDistributes x \<longrightarrow> deaconDistributes y"
  shows "deaconDistributes loaf"
  using assms by blast

lemma the_deacons_share_in_distribution_does_not_confer_the_priests_ability_to_consecrate:
  fixes deacon priest :: "'p"
    and offering :: "'g"
    and distributes consecrates :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and priestly :: "'p \<Rightarrow> bool"
  assumes "distributes deacon offering"
    "\<not> priestly deacon"
    "consecrates priest offering"
    "\<forall> p g. consecrates p g \<longrightarrow> priestly p"
  shows "(distributes deacon offering \<and> \<not> consecrates deacon offering) \<and> (consecrates priest offering \<and> deacon \<noteq> priest)"
  by (rule the_levitical_precedent_distinguishes_distribution_in_service_from_the_priests_consecration[where deacon=deacon and priest=priest and offering=offering and distributes=distributes and consecrates=consecrates and priestly=priestly, OF assms(1-4)])

lemma completion_of_the_sacrament_before_distribution_excludes_distribution_from_the_priests_office_only_if_his_office_ends_at_completion:
  fixes handingOn :: "'a"
    and completes properOffice :: "'a \<Rightarrow> bool"
  assumes "\<not> completes handingOn"
    "\<forall> a. properOffice a \<longrightarrow> completes a"
  shows "\<not> properOffice handingOn"
  using assms by blast

lemma distinct_acts_of_consecration_and_subsequent_distribution_can_fall_under_one_priestly_office:
  fixes priest :: "'p"
    and consecration distribution :: "'a"
    and proper :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "consecration \<noteq> distribution"
    "proper priest consecration"
    "proper priest distribution"
  shows "\<exists> p. proper p consecration \<and> proper p distribution \<and> consecration \<noteq> distribution"
  using assms by blast

lemma the_analogy_with_confirmation_requires_transferring_an_episcopal_reservation_to_every_gift_with_perfective_power:
  fixes chrism meal :: "'r"
    and perfective reserved :: "'r \<Rightarrow> bool"
  assumes "perfective chrism \<and> perfective meal"
    "reserved chrism"
    "\<forall> r s. perfective r \<longrightarrow> perfective s \<longrightarrow> reserved r \<longrightarrow> reserved s"
  shows "reserved meal"
  using assms by blast

lemma an_individuals_perfection_in_union_with_christ_and_perfection_relative_to_others_can_have_different_ministerial_reservations:
  fixes meal commissioning :: "'r"
    and perfective reserved :: "'r \<Rightarrow> bool"
  assumes "perfective meal \<and> perfective commissioning"
    "\<not> reserved meal \<and> reserved commissioning"
  shows "(perfective meal \<and> \<not> reserved meal) \<and> (perfective commissioning \<and> reserved commissioning) \<and> \<not> (\<forall> r. perfective r \<longrightarrow> reserved r)"
  using assms by blast

lemma the_synodal_rejection_of_delegating_the_rite_for_the_sick_assigns_the_personal_minister_in_the_case_it_names:
  fixes priest :: "'p"
    and sickCall :: "'e"
    and charged shouldAttend :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "charged priest sickCall"
    "\<forall> p e. charged p e \<longrightarrow> shouldAttend p e"
  shows "shouldAttend priest sickCall"
  using assms by blast

lemma an_exceptional_need_to_prevent_loss_does_not_establish_an_ordinary_office_of_distribution:
  fixes rescue :: "'e"
    and need ordinary mayTouch :: "'e \<Rightarrow> bool"
  assumes "need rescue"
    "\<not> ordinary rescue"
    "\<forall> e. need e \<longrightarrow> mayTouch e"
  shows "(\<exists> e. mayTouch e \<and> \<not> ordinary e) \<and> \<not> (\<forall> e. mayTouch e \<longrightarrow> ordinary e)"
proof -
  have witness: "\<exists> e. mayTouch e \<and> \<not> ordinary e"
    by (rule emergency_contact_is_compatible_with_the_ordinary_reservation_of_distribution[where rescue=rescue and requiredToPreventLoss=need and ordinaryDistribution=ordinary and mayTouch=mayTouch, OF assms(1-3)])
  from witness show ?thesis by blast
qed

lemma the_example_of_consecrating_chrism_would_apply_to_the_meal_only_if_every_consecrated_material_had_the_same_rule_of_subsequent_use:
  fixes chrism meal :: "'r"
    and consecratedMaterial obligatoryUse :: "'r \<Rightarrow> bool"
  assumes "consecratedMaterial chrism \<and> consecratedMaterial meal"
    "\<not> obligatoryUse chrism"
    "\<forall> r s. consecratedMaterial r \<longrightarrow> consecratedMaterial s \<longrightarrow> obligatoryUse r \<longrightarrow> obligatoryUse s"
  shows "\<not> obligatoryUse meal"
  using assms by blast

lemma a_consecration_of_materials_that_is_simultaneously_a_sacrifice_can_have_a_condition_not_found_in_the_consecration_of_oil:
  fixes chrism meal :: "'r"
    and consecrated sacrifice requiresParticipation :: "'r \<Rightarrow> bool"
  assumes "consecrated chrism \<and> consecrated meal"
    "\<not> sacrifice chrism \<and> sacrifice meal"
    "\<forall> r. sacrifice r \<longrightarrow> requiresParticipation r"
  shows "(consecrated meal \<and> requiresParticipation meal) \<and> \<not> (\<forall> r. consecrated r \<longrightarrow> sacrifice r)"
  using assms by blast

lemma the_self_baptism_argument_applies_to_communion_only_if_the_same_person_is_agent_and_patient_of_the_sacrament_making_act:
  fixes receiving :: "'a"
    and selfAsAgentAndPatient forbidden :: "'a \<Rightarrow> bool"
  assumes "selfAsAgentAndPatient receiving"
    "\<forall> a. selfAsAgentAndPatient a \<longrightarrow> forbidden a"
  shows "forbidden receiving"
  using assms by blast

lemma the_celebrant_who_later_receives_is_not_the_material_on_which_his_earlier_consecrating_act_terminates:
  fixes consecration reception :: "'a"
    and bread priest :: "'o"
    and terminus :: "'a \<Rightarrow> 'o"
  assumes "terminus consecration = bread"
    "terminus reception = priest"
    "bread \<noteq> priest"
  shows "terminus consecration \<noteq> terminus reception \<and> consecration \<noteq> reception"
  using assms by metis

lemma the_extraordinary_appearance_supplies_an_objection_to_an_unqualified_rule_of_eating_under_every_appearance:
  fixes apparition :: "'e"
    and suitable shouldConsume :: "'e \<Rightarrow> bool"
  assumes "\<not> suitable apparition"
    "\<forall> e. shouldConsume e \<longrightarrow> suitable e"
  shows "\<not> shouldConsume apparition"
  using assms by blast

lemma the_exception_for_an_extraordinary_appearance_leaves_open_fulfillment_at_a_further_ordinary_celebration:
  fixes apparition ordinary :: "'e"
    and liableForOmission takeCounseled :: "'e \<Rightarrow> bool"
  assumes "\<not> liableForOmission apparition"
    "takeCounseled ordinary"
    "\<not> takeCounseled apparition"
  shows "(\<not> liableForOmission apparition \<and> takeCounseled ordinary) \<and> ordinary \<noteq> apparition"
  using assms by metis

lemma toledos_obligation_follows_each_offering_of_the_priest_who_sacrifices_and_has_a_more_limited_subject_than_all_present:
  fixes priest lay :: "'p"
    and offering :: "'e"
    and consecrates bound :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "consecrates priest offering"
    "\<not> consecrates lay offering"
    "\<forall> p e. bound p e \<longleftrightarrow> consecrates p e"
  shows "bound priest offering \<and> \<not> bound lay offering \<and> \<not> (\<forall> p. bound p offering)"
  by (rule requiring_a_celebrant_to_receive_both_kinds_at_every_offering_does_not_of_itself_impose_the_same_duty_on_every_other_recipient[where priest=priest and lay=lay and offering=offering and consecrates=consecrates and boundAsCelebrant=bound, OF assms(1-3)])

lemma the_priests_eating_can_express_his_interior_self_offering_as_well_as_his_participation_in_the_altar:
  fixes priest :: "'p"
    and consecrates offers called mustReceive displaysSelfOffering :: "'p \<Rightarrow> bool"
  assumes "consecrates priest"
    "\<forall> p. consecrates p \<longrightarrow> offers p"
    "\<forall> p. offers p \<longrightarrow> called p"
    "\<forall> p. called p \<longrightarrow> mustReceive p"
    "\<forall> p. offers p \<longrightarrow> displaysSelfOffering p"
  shows "mustReceive priest \<and> displaysSelfOffering priest"
proof -
  have duty: "mustReceive priest" by (rule the_celebrant_is_to_participate_in_the_offering_he_makes[where celebrant=priest and consecrates=consecrates and offers=offers and calledToParticipate=called and mustReceive=mustReceive, OF assms(1-4)])
  from duty assms(1,2,5) show ?thesis by blast
qed

end
