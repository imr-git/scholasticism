theory Aquinas_OneActOfLoveAndUnequalGifts
  imports Aquinas_TheGoodOfExistenceAndTheFaultOfTheSinner
begin

lemma equal_care_for_all_implies_equal_gifts_only_if_equality_of_care_measures_the_good_given_to_the_recipient:
  fixes ruler subject :: "'kind"
    and care gift :: "'kind \<Rightarrow> nat"
  assumes "care ruler = care subject"
    "\<forall> x y. care x = care y \<longrightarrow> gift x = gift y"
  shows "gift ruler = gift subject"
  using assms(2)[rule_format,of ruler subject] assms(1) by blast

lemma identifying_the_act_of_love_with_the_essence_entails_unchanged_intensity_in_that_act:
  fixes x y :: "'person"
    and essence :: "'kind"
    and actFor :: "'person \<Rightarrow> 'kind"
    and intensity :: "'kind \<Rightarrow> nat"
  assumes "\<forall> p. actFor p = essence"
  shows "intensity (actFor x) = intensity (actFor y)"
  using assms[rule_format,of x] assms[rule_format,of y] by simp

lemma a_common_reach_of_knowledge_will_and_love_excludes_comparison_only_with_a_common_measure:
  fixes x y :: "'kind"
    and knowing loveMeasure :: "'kind \<Rightarrow> nat"
  assumes "knowing x = knowing y"
    "\<forall> a b. knowing a = knowing b \<longrightarrow> loveMeasure a = loveMeasure b"
  shows "loveMeasure x = loveMeasure y"
  using assms(2)[rule_format,of x y] assms(1) by blast

lemma augustines_gradation_of_bestowed_goods_is_compatible_with_love_of_all_that_is_made:
  fixes created rational member son :: "'kind"
    and assignedGood :: "'kind \<Rightarrow> nat"
    and source :: "'kind \<Rightarrow> 'kind"
    and oneLove :: "'kind"
  assumes "assignedGood created < assignedGood rational \<and> assignedGood rational < assignedGood member \<and> assignedGood member < assignedGood son"
    "\<forall> p. source p = oneLove"
  shows "(assignedGood created < assignedGood son \<and> assignedGood rational < assignedGood son) \<and> source created = source son"
  using the_hierarchy_of_recipients_can_be_strict_although_the_source_of_the_gifts_is_one[where creature=created and rational=rational and member=member and son=son and orderOfGood=assignedGood and source=source and oneLove=oneLove] assms by blast

lemma an_undivided_divine_act_can_bestow_strictly_unequal_goods_on_two_recipients:
  fixes x y :: "'person"
    and volition :: "'person \<Rightarrow> 'kind"
    and received willedGood :: "'person \<Rightarrow> nat"
  assumes "volition x = volition y"
    "received y < received x"
    "\<forall> p. willedGood p = received p"
  shows "volition x = volition y \<and> willedGood y < willedGood x"
  using unequal_gifts_with_an_undivided_act[where a=x and b=y and volition=volition and received=received and willedGood=willedGood and greater="%a b. b < a", OF assms] .

lemma equal_wisdom_in_governing_two_subjects_does_not_require_equal_allotments_to_them:
  fixes x y :: "'kind"
    and wisdom gift :: "'kind \<Rightarrow> nat"
  assumes "wisdom x = wisdom y"
    "gift x < gift y"
  shows "\<not> (\<forall> a b. wisdom a = wisdom b \<longrightarrow> gift a = gift b)"
  proof
  assume h: "\<forall> a b. wisdom a = wisdom b \<longrightarrow> gift a = gift b"
  have e: "gift x = gift y" using h[rule_format,of x y] assms(1) by blast
  show False using e assms(2) by simp
qed

lemma a_new_or_larger_created_gift_does_not_require_a_new_intrinsic_act_of_divine_love:
  fixes before after :: "'person"
    and intrinsic :: "'person \<Rightarrow> 'kind"
    and receives :: "'person \<Rightarrow> bool"
  assumes "\<forall> t. intrinsic t = intrinsic before"
    "\<not> receives before"
    "receives after"
  shows "(\<not> receives before \<and> receives after) \<and> intrinsic after = intrinsic before"
  using a_new_effect_of_love_does_not_require_a_new_intrinsic_act_of_loving[where before=before and after=after and intrinsic=intrinsic and receives=receives, OF assms] by auto

lemma a_comparison_indexed_to_the_good_intended_is_not_a_comparison_of_the_intensity_of_understanding:
  fixes first second :: "'kind"
    and intellectMeasure bestowedGood :: "'kind \<Rightarrow> nat"
  assumes "intellectMeasure first = intellectMeasure second"
    "bestowedGood first < bestowedGood second"
  shows "intellectMeasure first = intellectMeasure second \<and> bestowedGood first \<noteq> bestowedGood second"
  using assms by auto

end
