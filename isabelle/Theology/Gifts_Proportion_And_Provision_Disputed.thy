theory Gifts_Proportion_And_Provision_Disputed
  imports Alms_And_The_Works_Of_Mercy_Disputed
begin

lemma the_objection_from_causal_rank_excludes_a_spiritual_effect_only_when_the_material_gift_is_the_whole_cause:
  fixes rankAbove causedBy :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and spiritual bodily :: "'e"
  assumes "rankAbove spiritual bodily"
    "\<forall> e c. causedBy e c \<longrightarrow> \<not> rankAbove e c"
  shows "\<not> causedBy spiritual bodily"
  using assms by blast

lemma the_objection_from_simony_requires_treating_the_expected_spiritual_good_as_an_item_purchased:
  fixes seeksFruit purchasesSpiritual permissible :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "seeksFruit gift"
    "\<forall> a. seeksFruit a \<longrightarrow> purchasesSpiritual a"
    "\<forall> a. purchasesSpiritual a \<longrightarrow> \<not> permissible a"
  shows "\<not> permissible gift"
  using assms by blast

lemma the_widows_offering_blocks_a_strict_law_from_larger_material_gift_to_greater_spiritual_fruit:
  fixes larger higherSpiritualValue :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and other widow :: "'a"
  assumes "larger other widow"
    "higherSpiritualValue widow other"
    "\<forall> a b. higherSpiritualValue a b \<longrightarrow> \<not> higherSpiritualValue b a"
  shows "\<not> (\<forall> a b. larger a b \<longrightarrow> higherSpiritualValue a b)"
  using assms by blast

lemma sirachs_preservation_of_grace_attributes_a_spiritual_fruit_to_almsgiving:
  fixes effectOf :: "'e \<Rightarrow> 'a \<Rightarrow> bool"
    and spiritual :: "'e \<Rightarrow> bool"
    and preservedGrace :: "'e"
    and gift :: "'a"
  assumes "effectOf preservedGrace gift"
    "spiritual preservedGrace"
  shows "\<exists> e. spiritual e \<and> effectOf e gift"
  using assms by blast

lemma the_material_effect_of_bodily_aid_does_not_exhaust_the_further_effect_of_the_recipients_prayer:
  fixes receivesBodilyAid praysForBenefactor :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and gift :: "'a"
    and recipient :: "'p"
  assumes "receivesBodilyAid recipient gift"
    "\<forall> p. receivesBodilyAid p gift \<longrightarrow> praysForBenefactor p gift"
  shows "\<exists> p. receivesBodilyAid p gift \<and> praysForBenefactor p gift"
  using assms by (rule a_bodily_gift_can_have_a_spiritual_effect_through_the_recipient)

lemma intention_of_spiritual_fruit_does_not_by_itself_imply_intention_to_buy_a_spiritual_good:
  fixes intendsFruit intendsPurchase fromCharity :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "intendsFruit gift"
    "fromCharity gift"
    "\<not> intendsPurchase gift"
  shows "fromCharity gift \<and> \<not> (\<forall> a. intendsFruit a \<longrightarrow> intendsPurchase a)"
  using assms by blast

lemma a_smaller_gift_can_represent_a_strictly_larger_share_of_the_donors_resources:
  "\<exists>(smaller :: nat) larger firstMeans secondMeans.
      0 < firstMeans \<and> 0 < secondMeans \<and> smaller \<le> firstMeans \<and>
      larger \<le> secondMeans \<and> smaller < larger \<and>
      larger * firstMeans < smaller * secondMeans"
  by (intro exI[where x="2::nat"] exI[where x="20::nat"]
            exI[where x="2::nat"] exI[where x="100::nat"]) simp

lemma the_objection_from_daniels_counsel_needs_a_single_scope_for_counsel_and_command:
  fixes mereCounsel precept :: "'a \<Rightarrow> bool"
    and advice :: "'a"
  assumes "mereCounsel advice"
    "\<forall> a. mereCounsel a \<longrightarrow> \<not> precept a"
  shows "\<not> precept advice"
  using assms by blast

lemma an_unqualified_permission_to_keep_ones_property_excludes_a_duty_to_give_only_if_it_covers_this_occasion:
  fixes owned mayKeep mustGive :: "'g \<Rightarrow> bool"
    and good :: "'g"
  assumes "owned good"
    "\<forall> g. owned g \<longrightarrow> mayKeep g"
    "\<forall> g. mustGive g \<longrightarrow> \<not> mayKeep g"
  shows "\<not> mustGive good"
  using assms by blast

lemma the_objection_from_uncertain_future_need_requires_there_to_be_no_determinable_occasion_of_duty:
  fixes timeOfDuty :: "'s \<Rightarrow> bool"
    and underPrecept :: "bool"
  assumes "underPrecept \<longrightarrow> (\<exists> s. timeOfDuty s)"
    "\<forall> s. \<not> timeOfDuty s"
  shows "\<not> underPrecept"
  using assms by blast

lemma absence_of_an_explicit_alms_clause_in_the_decalogue_excludes_a_precept_only_on_a_literal_membership_test:
  fixes explicitlyListed underPrecept :: "'a \<Rightarrow> bool"
    and alms :: "'a"
  assumes "\<not> explicitlyListed alms"
    "\<forall> a. underPrecept a \<longrightarrow> explicitlyListed a"
  shows "\<not> underPrecept alms"
  using assms by blast

lemma matthews_judgment_on_omitted_assistance_implies_a_precept_under_the_argument_about_omissions:
  fixes omissionSoJudged underPrecept :: "'a \<Rightarrow> bool"
    and relief :: "'a"
  assumes "omissionSoJudged relief"
    "\<forall> a. omissionSoJudged a \<longrightarrow> underPrecept a"
  shows "underPrecept relief"
  using assms by blast

lemma giving_a_precept_to_a_king_in_the_form_of_advice_need_not_change_its_normative_content:
  fixes addressedAsAdvice conveysPrecept :: "'u \<Rightarrow> bool"
    and address :: "'u"
  assumes "addressedAsAdvice address"
    "conveysPrecept address"
  shows "\<not> (\<forall> u. addressedAsAdvice u \<longrightarrow> \<not> conveysPrecept u)"
  using assms by blast

lemma ownership_of_surplus_can_coexist_with_a_duty_to_use_it_for_anothers_support:
  fixes owns holdsSurplus :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and canSustain :: "'g \<Rightarrow> 'p \<Rightarrow> bool"
    and owesUseFor :: "'p \<Rightarrow> 'g \<Rightarrow> 'p \<Rightarrow> bool"
    and donor needy :: "'p"
    and bread :: "'g"
  assumes "owns donor bread"
    "holdsSurplus donor bread"
    "canSustain bread needy"
    "\<forall> p g q. holdsSurplus p g \<longrightarrow> canSustain g q \<longrightarrow> owesUseFor p g q"
  shows "owns donor bread \<and> owesUseFor donor bread needy"
  using assms by blast

lemma evident_urgent_need_and_available_surplus_give_a_determinate_case_of_the_precept:
  fixes urgent lacksOtherAid :: "'p \<Rightarrow> bool"
    and surplus :: "'g \<Rightarrow> bool"
    and dutyToGive :: "'g \<Rightarrow> 'p \<Rightarrow> bool"
    and person :: "'p"
    and goods :: "'g"
  assumes "urgent person"
    "lacksOtherAid person"
    "surplus goods"
    "\<forall> g p. surplus g \<longrightarrow> urgent p \<longrightarrow> lacksOtherAid p \<longrightarrow> dutyToGive g p"
  shows "\<exists> g. surplus g \<and> dutyToGive g person"
  using assms by (rule an_unmet_extreme_need_can_make_assistance_obligatory)

lemma the_appeal_to_piety_in_first_timothy_connects_alms_to_the_decalogue_by_an_including_precept:
  fixes expresses :: "'a \<Rightarrow> 'k \<Rightarrow> bool"
    and coveredByDecalogue :: "'k \<Rightarrow> bool"
    and alms :: "'a"
    and piety :: "'k"
  assumes "expresses alms piety"
    "coveredByDecalogue piety"
  shows "\<exists> k. expresses alms k \<and> coveredByDecalogue k"
  using assms by blast

lemma the_order_objection_uses_the_duty_to_provide_for_ones_own_in_the_case_of_indispensable_goods:
  fixes stripsIndispensable disruptsDueOrder permissible :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "stripsIndispensable gift"
    "\<forall> a. stripsIndispensable a \<longrightarrow> disruptsDueOrder a"
    "\<forall> a. permissible a \<longrightarrow> \<not> disruptsDueOrder a"
  shows "\<not> permissible gift"
  using assms by blast

lemma the_argument_from_prodigality_requires_counting_the_particular_gift_as_dissipation_of_substance:
  fixes dissipatesSubstance prodigal rightlyChosen :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "dissipatesSubstance gift"
    "\<forall> a. dissipatesSubstance a \<longrightarrow> prodigal a"
    "\<forall> a. prodigal a \<longrightarrow> \<not> rightlyChosen a"
  shows "\<not> rightlyChosen gift"
  using assms by blast

lemma the_household_duty_in_first_timothy_applies_when_a_gift_would_leave_dependents_without_due_care:
  fixes leavesWithoutProvision compatibleWithCare permissible :: "'g \<Rightarrow> bool"
    and gift :: "'g"
  assumes "leavesWithoutProvision gift"
    "\<forall> g. leavesWithoutProvision g \<longrightarrow> \<not> compatibleWithCare g"
    "\<forall> g. permissible g \<longrightarrow> compatibleWithCare g"
  shows "\<not> permissible gift"
  using assms by blast

lemma the_counsel_to_give_all_goes_beyond_existing_surplus_if_the_giver_owns_any_necessary_item:
  fixes owned necessary distributed :: "'g \<Rightarrow> bool"
    and good :: "'g"
  assumes "owned good \<and> necessary good"
    "\<forall> g. owned g \<longrightarrow> distributed g"
  shows "\<exists> g. necessary g \<and> distributed g"
  using assms by blast

lemma a_gift_can_come_from_customary_provision_while_leaving_minimum_household_support_intact:
  fixes customary indispensable canGive :: "'g \<Rightarrow> bool"
    and good :: "'g"
  assumes "customary good"
    "\<not> indispensable good"
    "\<forall> g. customary g \<longrightarrow> \<not> indispensable g \<longrightarrow> canGive g"
  shows "\<exists> g. customary g \<and> \<not> indispensable g \<and> canGive g"
  using assms by blast

end
