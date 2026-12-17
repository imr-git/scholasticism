theory Aquinas_AThingItsPerfectionAndTheOrderOfTheWhole
  imports Aquinas_TheOrderChosenAndTheOrdersWithinPower
begin

lemma maximal_wisdom_in_making_fixes_the_quality_of_every_effect_only_if_better_products_require_better_making:
  fixes actual :: "'kind"
    and productWisdom quality :: "'kind \<Rightarrow> nat"
    and possible :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. possible x \<longrightarrow> productWisdom x \<le> productWisdom actual"
    "\<forall> x. quality actual < quality x \<longrightarrow> productWisdom actual < productWisdom x"
  shows "\<not> (\<exists> x. possible x \<and> quality actual < quality x)"
  using assms by (meson leD)

lemma augustines_argument_for_the_equal_son_restricts_created_improvements_only_under_an_extra_principle_about_withholding:
  fixes couldGive refuses envious equal :: "bool"
    and improvement made :: "'kind \<Rightarrow> bool"
  assumes "\<not> equal \<longrightarrow> \<not> couldGive \<or> refuses"
    "couldGive"
    "refuses \<longrightarrow> envious"
    "\<not> envious"
    "\<forall> w. improvement w \<longrightarrow> (\<not> made w) \<longrightarrow> envious"
  shows "equal \<and> \<not> (\<exists> w. improvement w \<and> \<not> made w)"
  using unequal_generation_would_imply_weakness_or_envy[where couldGive=couldGive and refuses=refuses and envious=envious and equal=equal, OF assms(1-4)] assms(4,5) by blast

lemma the_goodness_of_the_whole_excludes_any_better_possible_whole_only_if_very_good_means_absolutely_maximal:
  fixes cosmos :: "'kind"
    and beautiful veryGood possible :: "'kind \<Rightarrow> bool"
    and goodness :: "'kind \<Rightarrow> nat"
  assumes "beautiful cosmos"
    "\<forall> u. beautiful u \<longrightarrow> veryGood u"
    "\<forall> u v. veryGood u \<longrightarrow> possible v \<longrightarrow> goodness v \<le> goodness u"
  shows "veryGood cosmos \<and> \<not> (\<exists> v. possible v \<and> goodness cosmos < goodness v)"
  using assms by (meson leD)

lemma one_creature_unsurpassable_under_a_stated_respect_refutes_improvement_of_every_creature_under_that_respect:
  fixes christHumanity :: "'kind"
    and created better :: "'kind \<Rightarrow> bool"
  assumes "created christHumanity"
    "\<not> better christHumanity"
  shows "\<not> (\<forall> x. created x \<longrightarrow> better x)"
  using assms by auto

lemma a_work_beyond_what_we_ask_supplies_a_counterinstance_to_the_bound_of_human_request_and_conception:
  fixes good :: "'kind"
    and possible withinRequest withinConception :: "'kind \<Rightarrow> bool"
  assumes "possible good \<and> \<not> withinRequest good \<and> \<not> withinConception good"
  shows "\<not> (\<forall> x. possible x \<longrightarrow> withinRequest x) \<and> \<not> (\<forall> x. possible x \<longrightarrow> withinConception x)"
  using assms by auto

lemma four_plus_one_is_a_greater_number_but_no_greater_number_preserves_the_identity_of_four:
  fixes n :: "nat"
  assumes "n = 4"
  shows "(n < n + 1) \<and> \<not> (4 < n) \<and> 4 + 1 \<noteq> n"
  using assms by presburger

lemma an_enlarged_created_capacity_can_receive_a_higher_good_whose_acquisition_does_not_redefine_the_person:
  fixes former enlarged wisdom :: "'kind"
    and admits :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and possible :: "'kind \<Rightarrow> bool"
    and species :: "'kind \<Rightarrow> 'kind"
  assumes "\<not> admits former wisdom"
    "admits enlarged wisdom"
    "possible enlarged"
    "species former = species enlarged"
  shows "(\<exists> c. possible c \<and> admits c wisdom) \<and> former \<noteq> enlarged \<and> species former = species enlarged"
  using enlarging_created_capacity_can_improve_the_created_effect[where actual=former and enlarged=enlarged and good=wisdom and canReceive=admits and possible=possible, OF assms(1-3)] assms(4) by blast

lemma equal_wisdom_in_the_act_is_compatible_with_greater_accidental_goodness_in_its_product:
  fixes first second :: "'kind"
    and wisdom quality :: "'kind \<Rightarrow> nat"
    and nature :: "'kind \<Rightarrow> 'kind"
  assumes "wisdom first = wisdom second"
    "quality first < quality second"
    "nature first = nature second"
  shows "nature first = nature second \<and> first \<noteq> second \<and> \<not> (\<forall> a c. quality a < quality c \<longrightarrow> wisdom a < wisdom c)"
  using assms by force

lemma the_reason_for_equality_in_perfect_filiation_does_not_supply_a_debt_of_increase_to_every_created_work:
  fixes son creature :: "'kind"
    and perfectSon equalToFather canReceiveMore dueMore :: "'kind \<Rightarrow> bool"
  assumes "perfectSon son"
    "\<forall> s. perfectSon s \<longrightarrow> equalToFather s"
    "canReceiveMore creature"
    "\<not> dueMore creature"
  shows "equalToFather son \<and> \<not> (\<forall> x. canReceiveMore x \<longrightarrow> dueMore x)"
  using assms by auto

lemma tightening_one_string_can_destroy_a_ratio_without_ruling_out_a_finer_order_for_another_ensemble:
  fixes low high otherLow otherHigh :: "nat"
  assumes "high = 2 * low"
    "low < otherLow"
    "otherHigh = 2 * otherLow"
  shows "high + 1 \<noteq> 2 * low \<and> otherHigh = 2 * otherLow \<and> high < otherHigh"
  using assms by presburger

lemma the_three_dignities_are_unsurpassable_by_reason_of_their_common_terminus:
  fixes humanity beatitude mary god :: "'kind"
    and terminus :: "'kind \<Rightarrow> 'kind"
    and ranksAbove dignityAbove :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "terminus humanity = god \<and> terminus beatitude = god \<and> terminus mary = god"
    "\<forall> x. \<not> ranksAbove x god"
    "\<forall> x y. dignityAbove x y \<longrightarrow> ranksAbove (terminus x) (terminus y)"
  shows "(\<forall> x. \<not> dignityAbove x humanity) \<and> (\<forall> x. \<not> dignityAbove x beatitude) \<and> (\<forall> x. \<not> dignityAbove x mary)"
  using assms by metis

end
