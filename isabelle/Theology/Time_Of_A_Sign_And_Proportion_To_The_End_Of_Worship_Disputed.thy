theory Time_Of_A_Sign_And_Proportion_To_The_End_Of_Worship_Disputed
  imports Etymology_Due_Circumstances_And_Multiple_Failures_Disputed Undue_Forms_Of_Worship Moral_Ceremonial_Obligation
begin

lemma joels_promise_reaches_every_outward_rite_only_if_every_such_rite_counts_as_the_invocation_named:
  fixes outwardWorship invokesAsJoelMeans underPromise :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. invokesAsJoelMeans a \<longrightarrow> underPromise a"
    "\<forall> a. outwardWorship a \<longrightarrow> invokesAsJoelMeans a"
  shows "\<forall> a. outwardWorship a \<longrightarrow> underPromise a"
  using assms by blast

lemma jacobs_vow_precedes_mosaic_legislation_so_its_example_does_not_alone_determine_later_permission:
  fixes worship prescribedByMoses mosaicPrecept :: "'r \<Rightarrow> bool"
    and jacobsOffering :: "'r"
  assumes "worship jacobsOffering"
    "\<not> prescribedByMoses jacobsOffering"
    "\<forall> r. mosaicPrecept r \<longrightarrow> prescribedByMoses r"
  shows "worship jacobsOffering \<and> \<not> mosaicPrecept jacobsOffering"
  using assms by (rule worship_can_precede_ceremonial_legislation)

lemma gregorys_permission_to_choose_among_recognized_customs_has_a_domain_smaller_than_all_possible_rites:
  fixes acceptedCustom permitted :: "'r \<Rightarrow> bool"
    and roman gallican :: "'r"
  assumes "acceptedCustom roman"
    "acceptedCustom gallican"
    "roman \<noteq> gallican"
    "\<forall> r. acceptedCustom r \<longrightarrow> permitted r"
  shows "\<exists> r s. permitted r \<and> permitted s \<and> r \<noteq> s"
  using assms by blast

lemma augustines_contrary_turns_on_the_temporal_claim_ascribed_to_the_rite_in_his_christian_reading:
  fixes professesStillFuture appropriateAfterFulfillment :: "'r \<Rightarrow> bool"
    and specifiedRite :: "'r"
  assumes "professesStillFuture specifiedRite"
    "\<forall> r. appropriateAfterFulfillment r \<longrightarrow> \<not> professesStillFuture r"
  shows "\<not> appropriateAfterFulfillment specifiedRite"
  using assms by (rule a_sign_of_future_fulfillment_ceases_to_fit_once_fulfilled)

lemma the_reply_to_joel_reads_saving_invocation_through_johns_requirement_of_truth:
  fixes invokesInSavingSense worshipsInTruth expressesFalsehood :: "'a \<Rightarrow> bool"
    and rite :: "'a"
  assumes "expressesFalsehood rite"
    "\<forall> a. expressesFalsehood a \<longrightarrow> \<not> worshipsInTruth a"
    "\<forall> a. invokesInSavingSense a \<longrightarrow> worshipsInTruth a"
  shows "\<not> invokesInSavingSense rite"
  using assms by blast

lemma the_same_recipient_of_worship_does_not_make_the_mode_of_instruction_identical_across_epochs:
  fixes recipient :: "'e \<Rightarrow> 'p"
    and receivesExternalPrecept :: "'e \<Rightarrow> bool"
    and earlier later :: "'e"
  assumes "recipient earlier = recipient later"
    "\<not> receivesExternalPrecept earlier"
    "receivesExternalPrecept later"
  shows "recipient earlier = recipient later \<and> earlier \<noteq> later"
  using assms by auto

lemma roman_and_gallican_customs_can_both_preserve_truth_while_remaining_different_customs:
  fixes conformsToTruth :: "'r \<Rightarrow> bool"
    and roman gallican :: "'r"
  assumes "conformsToTruth roman"
    "conformsToTruth gallican"
    "roman \<noteq> gallican"
  shows "\<not> (\<forall> r s. conformsToTruth r \<longrightarrow> conformsToTruth s \<longrightarrow> r = s)"
  using assms by blast

lemma sirachs_statement_about_the_greatness_of_god_excludes_exceeding_what_is_owed_in_absolute_quantity:
  fixes humanOffering fallsShort exceedsAbsoluteDebt :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. humanOffering a \<longrightarrow> fallsShort a"
    "\<forall> a. fallsShort a \<longrightarrow> \<not> exceedsAbsoluteDebt a"
  shows "\<not> (\<exists> a. humanOffering a \<and> exceedsAbsoluteDebt a)"
  using assms by blast

lemma absence_of_excess_in_interior_virtues_passes_to_a_sign_only_if_the_sign_has_the_same_measure:
  fixes excessInExternalAct entailsInteriorExcess :: "'a \<Rightarrow> bool"
    and rite :: "'a"
  assumes "\<not> entailsInteriorExcess rite"
    "\<forall> r. excessInExternalAct r \<longrightarrow> entailsInteriorExcess r"
  shows "\<not> excessInExternalAct rite"
  using assms by blast

lemma the_origin_of_all_goods_in_divine_gift_does_not_decide_whether_each_use_serves_the_end_of_worship:
  fixes usesReceivedGood useProportionate :: "'a \<Rightarrow> bool"
    and practice :: "'a"
  assumes "usesReceivedGood practice"
    "\<not> useProportionate practice"
  shows "\<not> (\<forall> a. usesReceivedGood a \<longrightarrow> useProportionate a)"
  using assms by blast

lemma augustines_rejection_of_superstitious_fictions_distinguishes_a_human_addition_from_its_scriptural_setting:
  fixes associatedWithScripture accepted :: "'a \<Rightarrow> bool"
    and fiction :: "'a"
  assumes "associatedWithScripture fiction"
    "\<not> accepted fiction"
  shows "\<not> (\<forall> a. associatedWithScripture a \<longrightarrow> accepted a)"
  using assms by blast

lemma the_command_to_glorify_god_presupposes_that_the_proposed_act_actually_contributes_to_that_end:
  fixes commandedAsGlorification contributesToGlory :: "'a \<Rightarrow> bool"
    and unrelatedAct :: "'a"
  assumes "\<not> contributesToGlory unrelatedAct"
    "\<forall> a. commandedAsGlorification a \<longrightarrow> contributesToGlory a"
  shows "\<not> commandedAsGlorification unrelatedAct"
  using assms by blast

lemma the_exterior_sign_and_the_interior_end_do_not_have_identical_conditions_of_proportion:
  fixes achievesInteriorEnd proportionateToEnd excessiveInAmount :: "'a \<Rightarrow> bool"
    and practice :: "'a"
  assumes "\<not> achievesInteriorEnd practice"
    "\<forall> a. proportionateToEnd a \<longrightarrow> achievesInteriorEnd a"
    "\<not> excessiveInAmount practice"
  shows "\<not> proportionateToEnd practice \<and> \<not> excessiveInAmount practice"
  using assms by (rule an_outward_observance_can_be_superfluous_relative_to_its_end)

lemma absolute_quantity_and_proportion_give_different_tests_for_superfluity:
  fixes superfluousByProportion exceedsAbsoluteDebt :: "'a \<Rightarrow> bool"
    and observance :: "'a"
  assumes "superfluousByProportion observance"
    "\<not> exceedsAbsoluteDebt observance"
  shows "\<not> (\<forall> a. superfluousByProportion a \<longleftrightarrow> exceedsAbsoluteDebt a)"
  using assms by blast

end
