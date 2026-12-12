theory Buying_Giving_And_The_Will_To_Trade_A_Spiritual_Gift_Disputed
  imports Grounds_Of_Consecration_And_The_Ends_Of_Correction_Disputed Spiritual_Goods_And_Sale
begin

lemma the_heresy_objection_assumes_that_outward_profession_and_inward_unbelief_are_identical:
  fixes outwardProfession inwardUnbelief :: "'a \<Rightarrow> bool"
    and conduct :: "'a"
  assumes "outwardProfession conduct"
    "\<not> inwardUnbelief conduct"
  shows "\<not> (\<forall> a. outwardProfession a \<longrightarrow> inwardUnbelief a)"
  using assms by blast

lemma if_all_deliberate_choices_were_sins_against_the_spirit_then_the_objection_would_include_every_act_of_simony:
  fixes simony deliberate fromMalice againstSpirit :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. simony a \<longrightarrow> deliberate a"
    "\<forall> a. deliberate a \<longrightarrow> fromMalice a"
    "\<forall> a. fromMalice a \<longrightarrow> againstSpirit a"
  shows "\<forall> a. simony a \<longrightarrow> againstSpirit a"
  using assms by blast

lemma gregorys_language_of_buying_the_kingdom_is_a_counterexample_only_under_a_literal_price_reading:
  fixes spiritual literalPurchase permitted :: "'g \<Rightarrow> bool"
    and kingdom :: "'g"
  assumes "spiritual kingdom"
    "literalPurchase kingdom"
    "permitted kingdom"
  shows "\<not> (\<forall> g. spiritual g \<longrightarrow> literalPurchase g \<longrightarrow> \<not> permitted g)"
  using assms by blast

lemma the_attempted_purchase_in_acts_does_not_by_itself_report_a_subsequent_sale:
  fixes reportedBuyer reportedSeller :: "'p \<Rightarrow> bool"
    and simon :: "'p"
  assumes "reportedBuyer simon"
    "\<not> reportedSeller simon"
  shows "\<not> (\<forall> p. reportedBuyer p \<longrightarrow> reportedSeller p)"
  using assms by blast

lemma barter_is_a_counterexample_to_a_definition_restricted_to_cash_sales:
  fixes nonGratuitous cashSale :: "'t \<Rightarrow> bool"
    and barter :: "'t"
  assumes "nonGratuitous barter"
    "\<not> cashSale barter"
  shows "\<not> (\<forall> t. nonGratuitous t \<longrightarrow> cashSale t)"
  using assms by blast

lemma the_additional_clause_about_attached_goods_would_be_redundant_if_every_attached_good_were_spiritual_in_itself:
  fixes spiritual attached :: "'g \<Rightarrow> bool"
  assumes "\<forall> g. attached g \<longrightarrow> spiritual g"
  shows "\<forall> g. (spiritual g \<or> attached g) \<longleftrightarrow> spiritual g"
  using assms by blast

lemma an_immunity_claim_for_the_pope_would_conflict_with_an_unqualified_definition_if_the_case_satisfied_it:
  fixes sellsSpiritual incursSimony :: "'p \<Rightarrow> bool"
    and pope :: "'p"
  assumes "sellsSpiritual pope"
    "\<not> incursSimony pope"
  shows "\<not> (\<forall> p. sellsSpiritual p \<longrightarrow> incursSimony p)"
  using assms by blast

lemma gregorys_list_attributes_the_fault_to_both_sides_of_the_relevant_exchange:
  fixes buys sells simony :: "'a \<Rightarrow> bool"
    and buyer seller :: "'a"
  assumes "buys buyer"
    "sells seller"
    "\<forall> a. buys a \<or> sells a \<longrightarrow> simony a"
  shows "simony buyer \<and> simony seller"
  using assms by blast

lemma a_sale_of_a_spiritual_gift_can_profess_ownership_outwardly_without_an_inward_act_of_unbelief:
  fixes offersGiftAsOwner professesOwnership inwardlyDisbelieves :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "offersGiftAsOwner act"
    "\<forall> a. offersGiftAsOwner a \<longrightarrow> professesOwnership a"
    "\<not> inwardlyDisbelieves act"
  shows "professesOwnership act \<and> \<not> inwardlyDisbelieves act"
  using assms by blast

lemma choosing_a_wrong_and_rejecting_the_gifts_that_restrain_wrongdoing_are_distinct_conditions:
  fixes restrains rejects :: "'g \<Rightarrow> 'a \<Rightarrow> bool"
    and choiceUnrestrainedBy :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and gift :: "'g"
    and act :: "'a"
  assumes "restrains gift act"
    "rejects gift act"
    "\<forall> g a. restrains g a \<longrightarrow> rejects g a \<longrightarrow> choiceUnrestrainedBy a g"
  shows "\<exists> g. restrains g act \<and> choiceUnrestrainedBy act g"
  by (rule contempt_can_remove_a_restraint_given_by_the_spirit[where rejects=rejects and gift=gift]) (use assms in auto)+

lemma the_incommensurability_asserted_in_romans_excludes_a_literal_purchase_of_future_glory:
  fixes saleable :: "'g \<Rightarrow> bool"
    and equivalentPrice :: "'g \<Rightarrow> 'p \<Rightarrow> bool"
    and glory :: "'g"
  assumes "\<forall> g. saleable g \<longrightarrow> (\<exists> p. equivalentPrice g p)"
    "\<forall> p. \<not> equivalentPrice glory p"
  shows "\<not> saleable glory"
  by (rule a_spiritual_gift_outside_earthly_pricing_is_not_proper_matter_for_sale[where equivalentPrice=equivalentPrice]) (use assms in auto)+

lemma a_seller_can_resemble_simons_reported_intention_and_gehazis_reported_act_in_different_respects:
  fixes intendedSale acceptedPayment :: "'p \<Rightarrow> bool"
    and simon gehazi :: "'p"
  assumes "intendedSale simon"
    "acceptedPayment gehazi"
  shows "(\<exists> p. intendedSale p) \<and> (\<exists> p. acceptedPayment p)"
  using assms by blast

lemma requiring_consideration_can_make_a_barter_non_gratuitous_even_without_a_cash_transfer:
  fixes requiresReturn cashTransfer nonGratuitous :: "'t \<Rightarrow> bool"
    and barter :: "'t"
  assumes "requiresReturn barter"
    "\<not> cashTransfer barter"
    "\<forall> t. requiresReturn t \<longrightarrow> nonGratuitous t"
  shows "nonGratuitous barter \<and> \<not> cashTransfer barter"
  using assms by blast

lemma an_associated_temporal_good_can_depend_on_a_spiritual_one_without_being_spiritual_in_itself:
  fixes attached intrinsicallySpiritual :: "'g \<Rightarrow> bool"
    and temporalSupport :: "'g"
  assumes "attached temporalSupport"
    "\<not> intrinsicallySpiritual temporalSupport"
  shows "\<not> (\<forall> g. attached g \<longrightarrow> intrinsicallySpiritual g)"
  using assms by blast

lemma the_popes_stewardship_depends_on_a_title_different_from_ownership_of_a_spiritual_gift:
  fixes administers owns maySellAsOwner :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and pope :: "'p"
    and gift :: "'g"
  assumes "administers pope gift"
    "\<not> owns pope gift"
    "\<forall> p g. maySellAsOwner p g \<longrightarrow> owns p g"
  shows "administers pope gift \<and> \<not> maySellAsOwner pope gift"
  using assms by blast

end
