theory Possession_As_A_Means_And_Two_Senses_Of_Avarice_Disputed
  imports The_Free_Gift_Its_Recipient_And_The_Rank_Of_Liberality_Disputed Avarice_And_Wealth
begin

lemma a_natural_need_for_external_goods_supports_wanting_them_without_settling_the_amount_to_be_wanted:
  fixes seeksExternalGoods vicious :: "'a \<Rightarrow> bool"
    and provision :: "'a"
  assumes "seeksExternalGoods provision"
    "\<not> vicious provision"
  shows "\<not> (\<forall> a. seeksExternalGoods a \<longrightarrow> vicious a)"
  using assms by blast

lemma the_division_of_wrongdoing_by_its_patient_excludes_avarice_only_given_all_three_exclusions:
  fixes wrong againstGod againstNeighbor againstSelf :: "'a \<Rightarrow> bool"
    and avarice :: "'a"
  assumes "\<forall> a. wrong a \<longrightarrow> againstGod a \<or> againstNeighbor a \<or> againstSelf a"
    "\<not> againstGod avarice"
    "\<not> againstNeighbor avarice"
    "\<not> againstSelf avarice"
  shows "\<not> wrong avarice"
  using assms by blast

lemma the_objection_from_the_need_for_security_requires_a_natural_inclination_to_exclude_every_excess:
  fixes respondsToNeed faulty :: "'a \<Rightarrow> bool"
    and desire :: "'a"
  assumes "respondsToNeed desire"
    "\<forall> a. respondsToNeed a \<longrightarrow> \<not> faulty a"
  shows "\<not> faulty desire"
  using assms by blast

lemma hebrews_joins_the_prohibition_of_avarice_to_contentment_with_what_is_present:
  fixes followsInjunction avaricious :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "followsInjunction person"
    "\<forall> p. followsInjunction p \<longrightarrow> \<not> avaricious p"
  shows "\<not> avaricious person"
  using assms by blast

lemma desire_for_a_means_is_measured_by_the_end_so_exceeding_that_measure_is_inconsistent_with_right_order:
  fixes excess proportional rightlyOrdered :: "'a \<Rightarrow> bool"
    and acquisition :: "'a"
  assumes "excess acquisition"
    "\<forall> a. excess a \<longrightarrow> \<not> proportional a"
    "\<forall> a. rightlyOrdered a \<longrightarrow> proportional a"
  shows "\<not> rightlyOrdered acquisition"
  by (rule the_end_limits_the_acquisition_of_instrumental_goods[where overMeasure=excess and proportionateToEnd=proportional]) (use assms in auto)+

lemma in_a_fixed_stock_of_rival_goods_a_larger_share_for_one_recipient_means_a_smaller_share_for_the_other:
  fixes first second firstAfter secondAfter :: nat
  assumes "first + second = firstAfter + secondAfter" "first < firstAfter"
  shows "secondAfter < second"
  using assms by arith

lemma need_can_explain_a_desire_for_security_without_removing_the_requirement_of_proportion:
  fixes naturalNeed exceedsMeasure proportionate :: "'a \<Rightarrow> bool"
    and desire :: "'a"
  assumes "naturalNeed desire"
    "exceedsMeasure desire"
    "\<forall> a. exceedsMeasure a \<longrightarrow> \<not> proportionate a"
  shows "naturalNeed desire \<and> \<not> proportionate desire"
  using assms by blast

lemma augustines_general_sense_of_avarice_follows_any_inordinate_attachment_to_a_changeable_good:
  fixes sinful attachesInordinately avariceBroad :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. sinful a \<longrightarrow> attachesInordinately a"
    "\<forall> a. attachesInordinately a \<longrightarrow> avariceBroad a"
  shows "\<forall> a. sinful a \<longrightarrow> avariceBroad a"
  using assms by blast

lemma isidores_account_of_pecunia_can_cover_goods_measurable_by_currency_without_reducing_them_to_coinage:
  fixes measurable pecunia coin :: "'g \<Rightarrow> bool"
    and thing :: "'g"
  assumes "measurable thing"
    "\<forall> g. measurable g \<longrightarrow> pecunia g"
    "\<not> coin thing"
  shows "\<exists> g. pecunia g \<and> \<not> coin g"
  by (rule a_good_measurable_in_money_can_belong_to_the_broad_sense_of_wealth_without_being_coin[where measurable=measurable and possession=thing]) (use assms in auto)+

lemma the_gloss_on_romans_yields_universality_for_specific_avarice_only_after_the_two_senses_of_desire_are_identified:
  fixes sin broadCoveting narrowAvarice :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. sin a \<longrightarrow> broadCoveting a"
    "\<forall> a. broadCoveting a \<longrightarrow> narrowAvarice a"
  shows "\<forall> a. sin a \<longrightarrow> narrowAvarice a"
  using assms by blast

lemma pauls_enumeration_in_romans_places_avarice_alongside_other_particular_faults:
  fixes individuallyListed treatedAsParticular :: "'v \<Rightarrow> bool"
    and avarice :: "'v"
  assumes "individuallyListed avarice"
    "\<forall> v. individuallyListed v \<longrightarrow> treatedAsParticular v"
  shows "treatedAsParticular avarice"
  using assms by blast

lemma something_purchasable_can_be_desired_for_honor_or_pleasure_without_being_desired_as_wealth:
  fixes inordinate seeksWealth strictAvarice :: "'a \<Rightarrow> bool"
    and ambition :: "'a"
  assumes "inordinate ambition"
    "\<not> seeksWealth ambition"
    "\<forall> a. strictAvarice a \<longrightarrow> seeksWealth a"
  shows "\<exists> a. inordinate a \<and> \<not> strictAvarice a"
  by (rule avarice_in_its_strict_sense_has_a_more_specific_object_than_any_inordinate_desire[where seeksWealth=seeksWealth and ambition=ambition]) (use assms in auto)+

lemma a_general_sense_of_coveting_can_extend_from_possessions_to_goods_obtainable_through_possessions:
  fixes obtainedThroughPossessions desiredInordinately coveredByProhibition :: "'g \<Rightarrow> bool"
    and desiredEnd :: "'g"
  assumes "obtainedThroughPossessions desiredEnd"
    "desiredInordinately desiredEnd"
    "\<forall> g. obtainedThroughPossessions g \<longrightarrow> desiredInordinately g \<longrightarrow> coveredByProhibition g"
  shows "coveredByProhibition desiredEnd"
  using assms by blast

lemma opposition_to_particular_justice_excludes_opposition_to_liberality_only_under_an_exclusivity_assumption:
  fixes opposesJustice opposesLiberality :: "'v \<Rightarrow> bool"
    and avarice :: "'v"
  assumes "opposesJustice avarice"
    "\<forall> v. opposesJustice v \<longrightarrow> \<not> opposesLiberality v"
  shows "\<not> opposesLiberality avarice"
  using assms by blast

lemma an_excess_in_holdings_falls_under_justice_if_it_exceeds_the_measure_of_what_is_owed:
  fixes exceedsHoldings exceedsAnothersDue againstJustice :: "'a \<Rightarrow> bool"
    and acquisition :: "'a"
  assumes "exceedsHoldings acquisition"
    "\<forall> a. exceedsHoldings a \<longrightarrow> exceedsAnothersDue a"
    "\<forall> a. exceedsAnothersDue a \<longrightarrow> againstJustice a"
  shows "againstJustice acquisition"
  using assms by blast

lemma the_objection_from_a_missing_opposite_vice_depends_on_using_the_same_sense_of_avarice:
  fixes opposedToLiberality hasOppositeVice :: "'v \<Rightarrow> bool"
    and avarice :: "'v"
  assumes "\<forall> v. opposedToLiberality v \<longrightarrow> hasOppositeVice v"
    "\<not> hasOppositeVice avarice"
  shows "\<not> opposedToLiberality avarice"
  using assms by blast

lemma the_unsatisfied_attachment_in_ecclesiastes_opposes_liberality_as_moderation_of_desire:
  fixes unsatisfied excessive opposedToLiberality :: "'a \<Rightarrow> bool"
    and desire :: "'a"
  assumes "unsatisfied desire"
    "\<forall> a. unsatisfied a \<longrightarrow> excessive a"
    "\<forall> a. excessive a \<longrightarrow> opposedToLiberality a"
  shows "opposedToLiberality desire"
  using assms by blast

lemma the_authorities_on_justice_and_aristotles_illiberality_can_address_distinct_aspects_of_attachment:
  fixes excessive opposesLiberality takesAnotherGood :: "'a \<Rightarrow> bool"
    and attachment :: "'a"
  assumes "excessive attachment"
    "\<forall> a. excessive a \<longrightarrow> opposesLiberality a"
    "\<not> takesAnotherGood attachment"
  shows "\<exists> a. opposesLiberality a \<and> \<not> takesAnotherGood a"
  by (rule immoderate_attachment_to_wealth_can_occur_without_taking_anothers_property[where excessiveAttachment=excessive and desire=attachment]) (use assms in auto)+

lemma respecting_anothers_legal_title_and_moderating_ones_own_attachment_are_distinct_measures:
  fixes respectsTitle affectionMeasured :: "'a \<Rightarrow> bool"
    and person :: "'a"
  assumes "respectsTitle person"
    "\<not> affectionMeasured person"
  shows "\<not> (\<forall> a. respectsTitle a \<longrightarrow> affectionMeasured a)"
  using assms by blast

lemma receiving_less_than_ones_due_is_a_loss_without_necessarily_being_a_fault_of_the_recipient:
  fixes receivesTooLittle suffersLoss atFault :: "'p \<Rightarrow> bool"
    and deprived :: "'p"
  assumes "receivesTooLittle deprived"
    "\<forall> p. receivesTooLittle p \<longrightarrow> suffersLoss p"
    "\<not> atFault deprived"
  shows "\<exists> p. suffersLoss p \<and> \<not> atFault p"
  using assms by blast

end
