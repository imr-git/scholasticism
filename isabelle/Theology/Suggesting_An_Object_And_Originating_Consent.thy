theory Suggesting_An_Object_And_Originating_Consent
  imports Lombard_Bodies_And_Orders_Arguments Moral_Temptation Whose_Good_Follows_From_The_Withdrawal
begin

lemma the_three_witnesses_on_an_inducement_to_a_wrong_affection_support_direct_causation_only_if_producing_the_occasion_suffices:
  fixes episode :: "'a"
    and attractsToWrong affectionInvolved directCause :: "'a \<Rightarrow> bool"
  assumes "attractsToWrong episode"
    "\<forall> a. attractsToWrong a \<longrightarrow> affectionInvolved a"
    "\<forall> a. attractsToWrong a \<longrightarrow> affectionInvolved a \<longrightarrow> directCause a"
  shows "directCause episode"
  using assms by blast

lemma bedes_two_wordings_of_acts_five_can_describe_the_inducement_of_ananias_without_making_the_affection_or_its_consent_necessary:
  fixes ananias refusal :: "'a"
    and tempted filled :: "'r"
    and describes :: "'r \<Rightarrow> 'a \<Rightarrow> bool"
    and suggested substantial consents :: "'a \<Rightarrow> bool"
  assumes "tempted \<noteq> filled"
    "suggested ananias"
    "\<forall> a. suggested a \<longrightarrow> describes tempted a"
    "\<forall> a. suggested a \<longrightarrow> describes filled a"
    "\<not> substantial ananias"
    "suggested refusal \<and> \<not> consents refusal"
  shows "(describes tempted ananias \<and> describes filled ananias) \<and> \<not> (\<forall> a. describes filled a \<longrightarrow> substantial a) \<and> \<not> (\<forall> a. suggested a \<longrightarrow> consents a)"
proof -
 note r = bedes_readings_tempted_and_filled_converge_on_the_instigation_of_ananias[where ananias=ananias and tempted=tempted and filled=filled and describes=describes and instigated=suggested and substantiallyFilled=substantial, OF assms(1-5)]
 from r assms(6) show ?thesis by blast
qed

lemma jeromes_comparison_of_assistance_in_good_and_evil_transfers_directness_only_if_the_analogy_preserves_the_mode_of_causation:
  fixes god adversary :: "'c"
    and contributes direct :: "'c \<Rightarrow> bool"
  assumes "contributes god \<and> contributes adversary"
    "direct god"
    "\<forall> x y. contributes x \<longrightarrow> contributes y \<longrightarrow> direct x \<longrightarrow> direct y"
  shows "direct adversary"
  using assms by blast

lemma the_creator_alone_can_originate_the_wills_inclination_in_the_way_proper_to_the_author_of_its_nature:
  fixes god adversary :: "'c"
    and givesMotion causesFaculty createsSoul contributes :: "'c \<Rightarrow> bool"
  assumes "adversary \<noteq> god"
    "contributes adversary"
    "\<forall> x. givesMotion x \<longrightarrow> causesFaculty x"
    "\<forall> x. causesFaculty x \<longrightarrow> createsSoul x"
    "\<forall> x. createsSoul x \<longrightarrow> x = god"
  shows "(contributes adversary \<and> \<not> givesMotion adversary) \<and> \<not> (\<forall> c. contributes c \<longrightarrow> givesMotion c)"
proof -
 have n: "\<not> givesMotion adversary" proof
  assume m: "givesMotion adversary"
  have e: "adversary = god" by (rule creator_alone_moves_will_from_within[where givesVoluntaryMotion=givesMotion and causesWill=causesFaculty and createsRationalSoul=createsSoul, OF assms(3,4,5) m])
  from assms(1) e show False by blast
 qed
 from n assms(2) show ?thesis by blast
qed

lemma a_required_external_source_for_deliberation_does_not_yield_a_second_first_source_for_bad_counsel_without_the_objections_pairing_rule:
  fixes bad :: "'a"
    and adversary :: "'c"
    and starts :: "'c \<Rightarrow> 'a \<Rightarrow> bool"
    and counsel disordered :: "'a \<Rightarrow> bool"
  assumes "counsel bad \<and> disordered bad"
    "\<forall> a. counsel a \<longrightarrow> (\<exists> c. starts c a)"
    "\<forall> a. disordered a \<longrightarrow> (\<exists> c. starts c a) \<longrightarrow> starts adversary a"
  shows "starts adversary bad"
  using assms by blast

lemma a_universal_origin_of_a_cognitive_motion_and_a_local_inducement_can_coexist_with_the_created_wills_specification_of_bad_counsel:
  fixes god human adversary :: "'c"
    and bad :: "'a"
    and originates determines suggests :: "'c \<Rightarrow> 'a \<Rightarrow> bool"
    and counsel disordered :: "'a \<Rightarrow> bool"
  assumes "counsel bad \<and> disordered bad"
    "\<forall> a. counsel a \<longrightarrow> originates god a"
    "\<forall> a. disordered a \<longrightarrow> determines human a"
    "suggests adversary bad"
    "\<not> determines adversary bad"
  shows "(originates god bad \<and> determines human bad \<and> suggests adversary bad) \<and> \<not> (\<forall> c a. suggests c a \<longrightarrow> determines c a)"
  using assms by blast

lemma augustines_requirement_of_ones_own_will_for_servitude_to_lust_leaves_an_unconsenting_agent_outside_that_servitude:
  fixes refused :: "'a"
    and tempted consents enslaved :: "'a \<Rightarrow> bool"
  assumes "tempted refused \<and> \<not> consents refused"
    "\<forall> a. enslaved a \<longrightarrow> consents a"
  shows "(tempted refused \<and> \<not> enslaved refused) \<and> \<not> (\<forall> a. tempted a \<longrightarrow> enslaved a)"
  using assms by blast

lemma proposing_an_object_and_persuading_someone_of_its_goodness_can_influence_election_without_being_sufficient_for_consent:
  fixes refused accepted :: "'a"
    and suggested consents fault :: "'a \<Rightarrow> bool"
  assumes "suggested refused \<and> suggested accepted"
    "\<not> consents refused"
    "\<forall> a. fault a \<longrightarrow> consents a"
    "consents accepted \<and> fault accepted"
  shows "(suggested refused \<and> \<not> fault refused) \<and> (suggested accepted \<and> fault accepted) \<and> \<not> (\<forall> a. suggested a \<longrightarrow> fault a)"
proof -
 note r = refusal_under_persuasion_and_consent_under_persuasion_distinguish_inducing_a_choice_from_completing_it[where refused=refused and accepted=accepted and suggested=suggested and consent=consents and fault=fault, OF assms]
 from r assms(1) show ?thesis by blast
qed

end
