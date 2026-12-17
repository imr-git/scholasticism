theory The_Precept_Its_Occasions_And_The_Wholeness_Of_The_Gift
  imports Evidence_Of_Devotion_And_The_Frequency_Of_Reception
begin

lemma praising_the_centurions_humility_yields_permission_for_permanent_abstention_only_if_his_case_supplies_a_rule_for_every_occasion:
  fixes visit :: "'d"
    and abstains permitted :: "'d \<Rightarrow> bool"
  assumes "abstains visit \<and> permitted visit"
    "\<forall> a b. abstains a \<longrightarrow> permitted a \<longrightarrow> permitted b"
  shows "\<forall> b. permitted b"
  using assms by blast

lemma the_centurions_case_lacks_the_command_present_in_the_case_of_permanent_refusal_of_communion:
  fixes visit reception :: "'a"
    and commanded refusalHumble :: "'a \<Rightarrow> bool"
  assumes "\<not> commanded visit"
    "commanded reception"
    "\<forall> a. commanded a \<longrightarrow> \<not> refusalHumble a"
  shows "\<not> refusalHumble reception \<and> visit \<noteq> reception"
  using assms by metis

lemma an_argument_from_nonnecessity_to_permanent_abstention_needs_to_cover_the_person_and_every_relevant_sense_of_necessity:
  fixes person :: "'p"
    and necessary mayAlwaysOmit :: "'p \<Rightarrow> bool"
  assumes "\<not> necessary person"
    "\<forall> p. \<not> necessary p \<longrightarrow> mayAlwaysOmit p"
  shows "mayAlwaysOmit person"
  using assms by blast

lemma nonnecessity_of_oral_reception_in_the_baptized_child_does_not_remove_the_adults_obligation_when_the_occasion_is_given:
  fixes child adult :: "'p"
    and outwardRequired :: "'p \<Rightarrow> bool"
  assumes "\<not> outwardRequired child"
    "outwardRequired adult"
  shows "(\<exists> p. \<not> outwardRequired p) \<and> \<not> (\<forall> p. \<not> outwardRequired p) \<and> adult \<noteq> child"
  using assms by metis

lemma a_present_impediment_would_place_the_sinner_in_a_preferable_position_only_if_exclusion_counted_as_an_advantage_and_released_the_obligation:
  fixes impededPerson :: "'p"
    and impeded excused advantaged :: "'p \<Rightarrow> bool"
  assumes "impeded impededPerson"
    "\<forall> p. impeded p \<longrightarrow> excused p"
    "\<forall> p. excused p \<longrightarrow> advantaged p"
  shows "advantaged impededPerson"
  using assms by blast

lemma temporary_abstention_under_penitential_counsel_and_persistent_fault_can_receive_different_verdicts_despite_the_same_outward_omission:
  fixes penitent persistent :: "'p"
    and omits followsCounsel unreformed excused :: "'p \<Rightarrow> bool"
  assumes "omits penitent \<and> omits persistent"
    "followsCounsel penitent"
    "unreformed persistent"
    "\<forall> p. followsCounsel p \<longrightarrow> excused p"
    "\<forall> p. unreformed p \<longrightarrow> \<not> excused p"
  shows "(omits penitent \<and> excused penitent) \<and> (omits persistent \<and> \<not> excused persistent) \<and> \<not> (\<forall> p. omits p \<longrightarrow> excused p)"
  using assms by blast

lemma johns_condition_for_life_reaches_a_necessary_desire_for_the_meal_through_the_spiritual_interpretation_of_eating:
  fixes life participates desires :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. life p \<longrightarrow> participates p"
    "\<forall> p. participates p \<longrightarrow> desires p"
  shows "\<forall> p. life p \<longrightarrow> desires p"
  using assms by blast

lemma a_divine_precept_and_an_ecclesiastically_appointed_occasion_can_jointly_bind_one_to_act_when_fulfillment_becomes_possible:
  fixes person :: "'p"
    and appointed :: "'d"
    and desires :: "'p \<Rightarrow> bool"
    and scheduled :: "'d \<Rightarrow> bool"
    and opportunity due :: "'p \<Rightarrow> 'd \<Rightarrow> bool"
  assumes "desires person"
    "scheduled appointed"
    "\<forall> p d. scheduled d \<longrightarrow> opportunity p d"
    "\<forall> p d. desires p \<longrightarrow> opportunity p d \<longrightarrow> due p d"
  shows "\<exists> d. scheduled d \<and> opportunity person d \<and> due person d"
  using assms by blast

lemma the_gelasian_ban_reaches_every_communicant_only_if_every_communicant_belongs_to_its_addressed_class:
  fixes lay :: "'p"
    and addressed mustReceiveBoth :: "'p \<Rightarrow> bool"
  assumes "addressed lay"
    "\<forall> p. addressed p \<longrightarrow> mustReceiveBoth p"
  shows "mustReceiveBoth lay"
  using assms by blast

lemma requiring_a_celebrant_to_receive_both_kinds_at_every_offering_does_not_of_itself_impose_the_same_duty_on_every_other_recipient:
  fixes priest lay :: "'p"
    and offering :: "'e"
    and consecrates boundAsCelebrant :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "consecrates priest offering"
    "\<not> consecrates lay offering"
    "\<forall> p e. boundAsCelebrant p e \<longleftrightarrow> consecrates p e"
  shows "boundAsCelebrant priest offering \<and> \<not> boundAsCelebrant lay offering \<and> \<not> (\<forall> p. boundAsCelebrant p offering)"
  using assms by blast

lemma the_objection_of_dividing_the_mystery_requires_making_the_rites_completeness_depend_on_each_participants_receiving_both:
  fixes celebration :: "'e"
    and person :: "'p"
    and complete :: "'e \<Rightarrow> bool"
    and receivesBoth :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> receivesBoth person celebration"
    "\<forall> e p. complete e \<longrightarrow> receivesBoth p e"
  shows "\<not> complete celebration"
  using assms by blast

lemma a_celebration_completed_in_the_consecration_and_its_priestly_use_can_include_a_lay_person_receiving_only_one_kind:
  fixes celebration :: "'e"
    and lay :: "'p"
    and consecrated ministerUsedBoth complete :: "'e \<Rightarrow> bool"
    and receivesBoth :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "consecrated celebration"
    "ministerUsedBoth celebration"
    "\<forall> e. consecrated e \<longrightarrow> ministerUsedBoth e \<longrightarrow> complete e"
    "\<not> receivesBoth lay celebration"
  shows "complete celebration \<and> \<not> (\<forall> e p. complete e \<longrightarrow> receivesBoth p e)"
  using assms by blast

lemma a_species_expressing_the_passion_more_clearly_would_be_required_of_each_communicant_only_if_expressive_priority_governed_each_persons_use:
  fixes wine bread :: "'s"
    and moreExpressive :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and individuallyRequired :: "'s \<Rightarrow> bool"
  assumes "moreExpressive wine bread"
    "\<forall> a b. moreExpressive a b \<longrightarrow> individuallyRequired a"
  shows "individuallyRequired wine"
  using assms by blast

lemma the_whole_person_received_under_either_species_does_not_annul_the_distinction_between_the_two_signs_in_the_memorial_offering:
  fixes bread wine :: "'s"
    and christ :: "'p"
    and present :: "'s \<Rightarrow> 'p"
  assumes "bread \<noteq> wine"
    "present bread = christ"
    "present wine = christ"
  shows "(present bread = present wine) \<and> \<not> (\<forall> x y. present x = present y \<longrightarrow> x = y)"
proof -
  have limit: "\<not> (\<forall> x y. present x = present y \<longrightarrow> x = y)"
    by (rule the_gloss_on_the_chalice_can_assert_one_recipient_gift_under_marks_that_remain_distinct[where bread=bread and wine=wine and christ=christ and present=present, OF assms(1-3)])
  from limit assms(2,3) show ?thesis by simp
qed

lemma the_attested_practice_of_some_churches_supplies_a_counterexample_to_a_claim_about_uniform_actual_distribution:
  fixes church :: "'c"
    and distributesBread distributesCup :: "'c \<Rightarrow> bool"
  assumes "distributesBread church \<and> \<not> distributesCup church"
  shows "\<not> (\<forall> c. distributesBread c \<longrightarrow> distributesCup c)"
  using assms by blast

lemma the_whole_gift_to_a_communicant_and_the_twofold_representation_in_the_celebration_have_different_conditions_of_completion:
  fixes oneKind :: "'e"
    and whole both fullSign :: "'e \<Rightarrow> bool"
  assumes "whole oneKind"
    "\<not> both oneKind"
    "\<forall> e. fullSign e \<longrightarrow> both e"
  shows "whole oneKind \<and> \<not> (\<forall> e. whole e \<longrightarrow> fullSign e)"
proof -
  have scope: "whole oneKind \<and> \<not> fullSign oneKind"
    by (rule wholeness_under_one_species_and_the_completeness_of_a_celebration_are_different_conditions[where breadAlone=oneKind and wholeChristReceived=whole and bothSpeciesUsed=both and fullRepresentation=fullSign, OF assms(1-3)])
  from scope show ?thesis by blast
qed

end
