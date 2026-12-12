theory The_Child_Of_Classicianus_And_The_Gift_To_Common_Nature
  imports Lombard_Remission_And_Visitation_Arguments Moral_Original_Transmission A_Common_Origin_And_A_Particular_Suggestion
begin

lemma the_visitation_of_later_generations_and_the_loss_of_an_inheritance_prove_transmission_of_parental_guilt_only_with_an_unrestricted_rule_about_penalty:
  fixes descendant :: "'p"
    and suffersLoss inheritedFault :: "'p \<Rightarrow> bool"
  assumes "suffersLoss descendant"
    "\<forall> p. suffersLoss p \<longrightarrow> inheritedFault p"
  shows "(\<exists> p. suffersLoss p \<and> inheritedFault p)"
  using assms by blast

lemma the_visitations_in_exodus_do_not_charge_an_unparticipating_child_with_a_parents_later_personal_offense:
  fixes child :: "'p"
    and descends hates visited personallyLiable sharesOffense bodilyLoss spiritualSentence :: "'p \<Rightarrow> bool"
  assumes "descends child"
    "\<not> hates child"
    "\<forall> p. visited p \<longrightarrow> hates p"
    "\<forall> p. hates p \<longrightarrow> personallyLiable p"
    "\<not> sharesOffense child"
    "bodilyLoss child"
    "\<forall> p. spiritualSentence p \<longrightarrow> sharesOffense p"
  shows "(\<forall> p. visited p \<longrightarrow> personallyLiable p) \<and> (bodilyLoss child \<and> \<not> spiritualSentence child) \<and> \<not> (\<forall> p. descends p \<longrightarrow> visited p)"
proof -
 note r = the_exodus_qualification_reconciles_parental_visitation_with_personal_responsibility[where child=child and descends=descends and hates=hates and visited=visited and personallyLiable=personallyLiable, OF assms(1-4)]
 from r assms(5-7) show ?thesis by blast
qed

lemma the_comparison_of_fire_and_heated_water_would_transfer_a_personal_offense_only_if_its_individual_origin_made_it_eligible_for_transmission:
  fixes inherited personal :: "'f"
    and possessedIntrinsically received transmitted :: "'f \<Rightarrow> bool"
  assumes "received inherited \<and> transmitted inherited"
    "possessedIntrinsically personal"
    "\<forall> x y. received x \<longrightarrow> transmitted x \<longrightarrow> possessedIntrinsically y \<longrightarrow> transmitted y"
  shows "transmitted personal"
  using assms by blast

lemma the_priority_of_what_a_person_has_from_themselves_presupposes_a_transmissible_feature_and_therefore_cannot_establish_the_transmissibility_of_a_personal_act:
  fixes learned :: "'f"
    and personalOnly eligible transmitted :: "'f \<Rightarrow> bool"
  assumes "personalOnly learned"
    "\<forall> f. personalOnly f \<longrightarrow> \<not> eligible f"
    "\<forall> f. transmitted f \<longrightarrow> eligible f"
  shows "(personalOnly learned \<and> \<not> transmitted learned) \<and> \<not> (\<forall> f. personalOnly f \<longrightarrow> transmitted f)"
  using assms by blast

lemma the_possibility_of_becoming_still_more_disordered_would_multiply_inherited_faults_only_if_each_personal_increase_also_changed_common_nature:
  fixes further :: "'f"
    and personalIncrease commonAlteration transmitted :: "'f \<Rightarrow> bool"
  assumes "personalIncrease further"
    "\<forall> f. personalIncrease f \<longrightarrow> commonAlteration f"
    "\<forall> f. commonAlteration f \<longrightarrow> transmitted f"
  shows "transmitted further"
  using assms by blast

lemma a_new_personal_inclination_to_a_further_act_can_follow_the_first_loss_without_repeating_the_loss_of_the_gift_to_the_common_nature:
  fixes original later :: "'f"
    and removesCommonGift increasesPropensity :: "'f \<Rightarrow> bool"
  assumes "removesCommonGift original"
    "increasesPropensity later \<and> \<not> removesCommonGift later"
  shows "(original \<noteq> later \<and> increasesPropensity later) \<and> \<not> (\<forall> f. increasesPropensity f \<longrightarrow> removesCommonGift f)"
  using assms by metis

lemma the_nontransmission_of_a_parents_merit_rules_out_the_transmission_of_the_same_persons_fault_only_under_the_stated_diffusiveness_comparison:
  fixes merit offense :: "'f"
    and transmitted :: "'f \<Rightarrow> bool"
  assumes "\<not> transmitted merit"
    "transmitted offense \<longrightarrow> transmitted merit"
  shows "\<not> transmitted offense"
  using assms by blast

lemma the_loss_of_a_gift_to_human_nature_and_a_later_fault_of_the_person_have_different_scope_in_transmission:
  fixes first later :: "'f"
    and personalOnly affectsNature transmits :: "'f \<Rightarrow> bool"
  assumes "affectsNature first"
    "\<forall> f. affectsNature f \<longrightarrow> transmits f"
    "personalOnly later"
    "\<forall> f. personalOnly f \<longrightarrow> \<not> affectsNature f"
    "\<forall> f. transmits f \<longrightarrow> affectsNature f"
  shows "(transmits first \<and> \<not> transmits later) \<and> first \<noteq> later"
proof -
 note n = a_fault_personal_to_a_parent_is_not_naturally_transmitted[where personalOnly=personalOnly and affectsCommonNature=affectsNature and transmissible=transmits and laterFault=later, OF assms(3-5)]
 from n assms(1,2) show ?thesis by metis
qed

end
