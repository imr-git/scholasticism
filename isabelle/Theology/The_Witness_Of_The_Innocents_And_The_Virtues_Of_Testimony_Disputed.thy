theory The_Witness_Of_The_Innocents_And_The_Virtues_Of_Testimony_Disputed
  imports Anger_As_Passion_And_The_Rank_Of_Fortitude_Among_The_Cardinal_Virtues_Disputed Aquinas_TertiaBaptismalReception
begin

lemma hilarys_attribution_of_the_martyrs_glory_to_the_innocents_challenges_a_universal_requirement_of_personal_choice:
  fixes receivesGlory personallyChose :: "'p \<Rightarrow> bool"
    and infant :: "'p"
  assumes "receivesGlory infant"
    "\<not> personallyChose infant"
  shows "\<not> (\<forall> p. receivesGlory p \<longrightarrow> personallyChose p)"
  using assms by blast

lemma commemoration_of_a_person_does_not_by_itself_establish_the_moral_status_of_every_action_attributed_to_that_person:
  fixes honored :: "'p \<Rightarrow> bool"
    and attributed :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and praised :: "'a \<Rightarrow> bool"
    and woman :: "'p"
    and deed :: "'a"
  assumes "honored woman"
    "attributed woman deed"
    "\<forall> p a. honored p \<longrightarrow> attributed p a \<longrightarrow> praised a"
  shows "praised deed"
  using assms by blast

lemma praising_a_virtue_does_not_immediately_require_willing_the_occasion_of_an_unjust_injury:
  fixes responseIsVirtuous seekingOccasionPraiseworthy :: "'a \<Rightarrow> bool"
    and witness :: "'a"
  assumes "\<not> seekingOccasionPraiseworthy witness"
    "\<forall> a. responseIsVirtuous a \<longrightarrow> seekingOccasionPraiseworthy a"
  shows "\<not> responseIsVirtuous witness"
  using assms by blast

lemma the_beatitude_of_those_persecuted_for_justice_applies_to_a_witness_under_its_stated_description:
  fixes persecutedForJustice promisedKingdom virtuous :: "'a \<Rightarrow> bool"
    and witness :: "'a"
  assumes "persecutedForJustice witness"
    "\<forall> a. persecutedForJustice a \<longrightarrow> promisedKingdom a"
    "\<forall> a. promisedKingdom a \<longrightarrow> virtuous a"
  shows "virtuous witness"
  using assms by blast

lemma the_baptismal_analogy_for_the_innocents_allows_grace_without_postulating_a_miraculous_personal_choice:
  fixes baptizedChild innocent :: "'p"
    and baptismInChurch personallyProfesses memberOfChrist ordinaryWater participatesInPassion obtainsBaptismalEffect :: "'p \<Rightarrow> bool"
  assumes "baptismInChurch baptizedChild"
    "\<not> personallyProfesses baptizedChild"
    "\<forall> p. baptismInChurch p \<longrightarrow> memberOfChrist p"
    "\<not> ordinaryWater innocent"
    "participatesInPassion innocent"
    "\<forall> p. participatesInPassion p \<longrightarrow> obtainsBaptismalEffect p"
  shows "(memberOfChrist baptizedChild \<and> \<not> personallyProfesses baptizedChild) \<and> (obtainsBaptismalEffect innocent \<and> \<not> ordinaryWater innocent)"
proof
  show "memberOfChrist baptizedChild \<and> \<not> personallyProfesses baptizedChild"
    by (rule membership_in_christ_can_be_attributed_to_an_infant_without_a_personal_act_of_faith[where infant=baptizedChild and baptizedInChurchFaith=baptismInChurch and personallyProfesses=personallyProfesses and memberOfChrist=memberOfChrist, OF assms(1) assms(2) assms(3)])
  show "obtainsBaptismalEffect innocent \<and> \<not> ordinaryWater innocent"
    by (rule the_principal_cause_can_give_an_effect_without_its_ordinary_instrument[where martyr=innocent and ordinaryWashing=ordinaryWater and participatesInPassion=participatesInPassion and obtainsBaptismalEffect=obtainsBaptismalEffect, OF assms(4) assms(5) assms(6)])
qed

lemma augustines_possible_ground_for_honoring_a_memory_does_not_establish_that_the_ground_actually_obtained:
  "\<exists> testimonies :: bool \<Rightarrow> bool. \<exists> actual. (\<exists> possible. testimonies possible) \<and> \<not> testimonies actual"
  apply (rule exI[where x="\<lambda>history. history"])
  apply (rule exI[where x=False])
  apply (rule conjI)
   apply (rule exI[where x=True])
   apply simp
  by simp

lemma readiness_to_endure_injustice_and_seeking_its_occurrence_are_distinct:
  fixes readyToEndure :: "'p \<Rightarrow> bool"
    and seeksOccasion :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and person :: "'p"
    and occasion :: "'a"
  assumes "readyToEndure person"
    "\<not> seeksOccasion person occasion"
  shows "\<not> (\<forall> p. readyToEndure p \<longrightarrow> (\<forall> a. seeksOccasion p a))"
  by (rule a_standing_disposition_of_nonretaliation_and_an_outward_case_are_distinct_objects_of_a_precept[where person=person and occasion=occasion]) (use assms in auto)+

lemma the_etymology_of_martyr_as_witness_tells_what_is_professed_without_determining_which_habit_elicits_the_act:
  fixes witnesses elicitedBy :: "'a \<Rightarrow> 'v \<Rightarrow> bool"
    and act :: "'a"
    and faith :: "'v"
  assumes "witnesses act faith"
    "\<forall> a v. witnesses a v \<longrightarrow> elicitedBy a v"
  shows "elicitedBy act faith"
  using assms by blast

lemma the_counterfactual_in_first_corinthians_makes_charity_necessary_for_the_spiritual_profit_of_the_witness:
  fixes hasCharity spirituallyProfits :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "\<forall> a. \<not> hasCharity a \<longrightarrow> \<not> spirituallyProfits a"
    "\<not> hasCharity deed"
  shows "\<not> spirituallyProfits deed"
  using assms by blast

lemma praise_of_the_martyrs_patience_settles_the_eliciting_virtue_only_under_an_exclusivity_condition:
  fixes praisedIn elicitedBy :: "'a \<Rightarrow> 'v \<Rightarrow> bool"
    and witness :: "'a"
    and patience :: "'v"
  assumes "praisedIn witness patience"
    "\<forall> a v. praisedIn a v \<longrightarrow> elicitedBy a v"
  shows "elicitedBy witness patience"
  using assms by blast

lemma cyprians_praise_of_fortitude_corresponds_to_remaining_faithful_under_mortal_persecution:
  fixes keepsFaithOrJustice enduresDanger fortitudeAct :: "'a \<Rightarrow> bool"
    and witness :: "'a"
  assumes "keepsFaithOrJustice witness"
    "enduresDanger witness"
    "\<forall> a. keepsFaithOrJustice a \<longrightarrow> enduresDanger a \<longrightarrow> fortitudeAct a"
  shows "fortitudeAct witness"
  by (rule remaining_faithful_under_mortal_persecution_fits_the_proper_matter_of_fortitude[where keepsFaithOrJustice=keepsFaithOrJustice and enduresMortalDanger=enduresDanger]) (use assms in auto)+

lemma faith_as_the_good_maintained_and_fortitude_as_the_eliciting_habit_can_belong_to_one_act:
  fixes maintains elicitedBy :: "'a \<Rightarrow> 'v \<Rightarrow> bool"
    and act :: "'a"
    and faith fortitude :: "'v"
  assumes "maintains act faith"
    "elicitedBy act fortitude"
    "faith \<noteq> fortitude"
  shows "\<exists> v w. maintains act v \<and> elicitedBy act w \<and> v \<noteq> w"
  using assms by blast

lemma an_act_elicited_by_fortitude_can_receive_its_meritorious_order_from_charity:
  fixes elicitedByFortitude commandedByCharity directedToGlory meritorious :: "'a \<Rightarrow> bool"
    and witness :: "'a"
  assumes "elicitedByFortitude witness"
    "commandedByCharity witness"
    "\<forall> a. commandedByCharity a \<longrightarrow> directedToGlory a"
    "\<forall> a. commandedByCharity a \<longrightarrow> directedToGlory a \<longrightarrow> meritorious a"
  shows "elicitedByFortitude witness \<and> meritorious witness"
proof
  show "elicitedByFortitude witness" by (rule assms(1))
  show "meritorious witness" by (rule charity_orders_acts_of_other_virtues_to_the_merited_end[where act=witness and commandedByCharity=commandedByCharity and directedToGlory=directedToGlory and meritorious=meritorious, OF assms(2) assms(3) assms(4)])
qed

lemma patience_accompanies_martyrdom_by_assisting_the_principal_act_of_endurance:
  fixes endurance properToFortitude manifestsPatience :: "'a \<Rightarrow> bool"
    and witness :: "'a"
  assumes "endurance witness"
    "\<forall> a. endurance a \<longrightarrow> properToFortitude a"
    "\<forall> a. endurance a \<longrightarrow> manifestsPatience a"
  shows "properToFortitude witness \<and> manifestsPatience witness"
  using assms by blast

end
