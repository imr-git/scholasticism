theory Equality_Of_Exchange_Price_And_The_Measure_Of_Goods_Disputed
  imports The_Gravity_Of_Ill_Will_And_The_Measure_Of_Spoken_Harm_Disputed Justice_In_Exchange
begin

lemma the_objection_from_civil_toleration_requires_equating_an_unpenalized_price_with_a_just_price:
  fixes unpenalized morallyJust :: "'a \<Rightarrow> bool"
    and bargain :: "'a"
  assumes "unpenalized bargain"
    "\<forall> a. unpenalized a \<longrightarrow> morallyJust a"
  shows "morallyJust bargain"
  using assms by blast

lemma the_mimes_generalization_in_augustine_requires_widespread_desire_to_establish_natural_rightness:
  fixes widelyDesired naturalAndRight permitted :: "'a \<Rightarrow> bool"
    and bargain :: "'a"
  assumes "widelyDesired bargain"
    "\<forall> a. widelyDesired a \<longrightarrow> naturalAndRight a"
    "\<forall> a. naturalAndRight a \<longrightarrow> permitted a"
  shows "permitted bargain"
  using assms by blast

lemma the_objection_from_friendship_transfers_a_measure_of_gratitude_into_a_measure_of_price:
  fixes price itemValue benefit :: "nat"
  assumes "price = benefit"
    "itemValue < benefit"
  shows "itemValue < price"
  using assms by arith

lemma the_golden_rule_requires_the_party_to_apply_the_same_standard_when_the_roles_are_reversed:
  fixes wouldAcceptAsBuyer mayRequireAsSeller :: "'a \<Rightarrow> bool"
    and priceTerm :: "'a"
  assumes "\<not> wouldAcceptAsBuyer priceTerm"
    "\<forall> a. mayRequireAsSeller a \<longrightarrow> wouldAcceptAsBuyer a"
  shows "\<not> mayRequireAsSeller priceTerm"
  using assms by blast

lemma a_nontrivial_interval_of_reasonable_estimation_need_not_select_one_unique_just_price:
  fixes lower upper :: nat assumes "lower < upper"
  shows "(\<exists>p q::nat. lower \<le> p \<and> p \<le> upper \<and> lower \<le> q \<and> q \<le> upper \<and> p \<noteq> q)
      \<and> \<not> (upper + 1 \<le> upper)"
proof
  have "lower \<le> lower \<and> lower \<le> upper \<and> lower \<le> upper \<and> upper \<le> upper \<and> lower \<noteq> upper"
    using assms by auto
  then show "\<exists>p q::nat. lower \<le> p \<and> p \<le> upper \<and> lower \<le> q \<and> q \<le> upper \<and> p \<noteq> q" by blast
  show "\<not> (upper + 1 \<le> upper)" by simp
qed

lemma augustines_buyer_who_pays_the_fair_value_of_an_underpriced_book_refutes_the_mimes_universal:
  fixes exploitedUndervaluation paidFairValue :: "'p \<Rightarrow> bool"
    and buyer :: "'p"
  assumes "paidFairValue buyer"
    "\<not> exploitedUndervaluation buyer"
  shows "paidFairValue buyer \<and> \<not> (\<forall> p. exploitedUndervaluation p)"
  using assms by blast

lemma the_extra_benefit_of_a_buyer_is_not_by_itself_a_compensable_loss_of_the_seller:
  fixes buyerBenefit sellerLoss chargeableOnLoss :: "'g \<Rightarrow> bool"
    and extra :: "'g"
  assumes "buyerBenefit extra"
    "\<not> sellerLoss extra"
    "\<forall> g. chargeableOnLoss g \<longrightarrow> sellerLoss g"
  shows "buyerBenefit extra \<and> \<not> chargeableOnLoss extra"
  using assms by (rule the_buyers_special_advantage_is_distinct_from_a_loss_suffered_by_the_seller)

lemma the_objection_from_alchemical_metal_treats_suitability_for_one_use_as_sufficient_identity_of_the_thing_sold:
  fixes canMakeVessel satisfiesPromisedKind :: "'g \<Rightarrow> bool"
    and material :: "'g"
  assumes "canMakeVessel material"
    "\<forall> g. canMakeVessel g \<longrightarrow> satisfiesPromisedKind g"
  shows "satisfiesPromisedKind material"
  using assms by blast

lemma difference_between_regional_units_does_not_by_itself_make_the_quantity_delivered_unknowable:
  fixes unitSize :: "'l \<Rightarrow> nat"
    and one other :: "'l"
  assumes "unitSize one \<noteq> unitSize other"
  shows "\<not> (\<forall> x y. unitSize x = unitSize y)"
  using assms by blast

lemma ignorance_of_all_qualities_is_distinct_from_knowing_the_particular_quality_relevant_to_a_sale:
  fixes known :: "'q \<Rightarrow> bool"
    and relevant obscure :: "'q"
  assumes "known relevant"
    "\<not> known obscure"
  shows "known relevant \<and> \<not> (\<forall> q. known q)"
  using assms by blast

lemma ambroses_rule_joins_truth_in_the_contract_to_the_avoidance_of_unjust_loss:
  fixes deceptive unjustLoss fair :: "'a \<Rightarrow> bool"
    and sale :: "'a"
  assumes "deceptive sale"
    "unjustLoss sale"
    "\<forall> a. fair a \<longrightarrow> \<not> deceptive a \<and> \<not> unjustLoss a"
  shows "deceptive sale \<and> \<not> fair sale"
  using assms by blast

lemma production_by_art_does_not_entail_that_an_article_fails_to_have_the_nature_under_which_it_is_sold:
  fixes producedByArt genuine correctlyDescribed :: "'g \<Rightarrow> bool"
    and material :: "'g"
  assumes "producedByArt material"
    "genuine material"
    "\<forall> g. genuine g \<longrightarrow> correctlyDescribed g"
  shows "producedByArt material \<and> correctlyDescribed material"
  using assms by blast

lemma different_local_units_can_measure_the_same_quantity_when_unit_sizes_are_accounted_for:
  fixes count :: nat shows "count * 2 = (2 * count) * 1" by simp

lemma market_valuation_by_human_use_does_not_amount_to_an_ordering_by_the_metaphysical_grade_of_natures:
  fixes valuation naturalGrade :: "'g \<Rightarrow> nat"
    and one other :: "'g"
  assumes "valuation one < valuation other"
    "naturalGrade other < naturalGrade one"
  shows "\<not> (\<forall> x y. valuation x < valuation y \<longrightarrow> naturalGrade x < naturalGrade y)"
  using assms by (meson less_asym)

end
