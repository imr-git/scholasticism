theory The_Price_Of_Grace_And_The_Support_Of_A_Minister_Disputed
  imports Buying_Giving_And_The_Will_To_Trade_A_Spiritual_Gift_Disputed Aquinas_TertiaBaptismalRite Aquinas_SupplementMarriage
begin

lemma the_gateway_argument_places_baptism_before_the_eucharist_without_yet_authorizing_a_price:
  fixes baptism confirmation eucharist :: "'e"
    and beforeByNature :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "beforeByNature baptism confirmation"
    "beforeByNature confirmation eucharist"
    "\<forall> x y z. beforeByNature x y \<longrightarrow> beforeByNature y z \<longrightarrow> beforeByNature x z"
  shows "beforeByNature baptism eucharist"
  by (rule generation_precedes_growth_and_growth_precedes_the_perfection_of_an_end[where confirmation=confirmation]) (use assms in auto)+

lemma the_objection_about_a_stipend_for_mass_treats_receipt_as_payment_of_the_price_of_consecration:
  fixes stipendForMass priceOfConsecration sale :: "'a \<Rightarrow> bool"
    and transfer :: "'a"
  assumes "stipendForMass transfer"
    "\<forall> a. stipendForMass a \<longrightarrow> priceOfConsecration a"
    "\<forall> a. priceOfConsecration a \<longrightarrow> sale a"
  shows "sale transfer"
  using assms by blast

lemma a_payment_made_when_an_excommunication_is_lifted_does_not_identify_its_ground:
  fixes accompaniesAbsolution isPrice :: "'a \<Rightarrow> bool"
    and penalty :: "'a"
  assumes "accompaniesAbsolution penalty"
    "\<not> isPrice penalty"
  shows "\<not> (\<forall> a. accompaniesAbsolution a \<longrightarrow> isPrice a)"
  using assms by blast

lemma the_appeal_to_custom_requires_the_kind_of_case_to_be_one_in_which_custom_can_change_the_rule:
  fixes customary licit :: "'a \<Rightarrow> bool"
    and practice :: "'a"
  assumes "customary practice"
    "\<forall> a. customary a \<longrightarrow> licit a"
  shows "licit practice"
  using assms by blast

lemma removing_an_obstacle_and_buying_the_right_to_an_office_would_need_to_have_the_same_title:
  fixes protectsExistingRight permissible :: "'a \<Rightarrow> bool"
    and payment :: "'a"
  assumes "protectsExistingRight payment"
    "\<forall> a. protectsExistingRight a \<longrightarrow> permissible a"
  shows "permissible payment"
  using assms by blast

lemma a_transfer_connected_with_marriage_counts_as_a_sacramental_price_only_under_the_relevant_description:
  fixes givenAtMarriage buysSacrament :: "'t \<Rightarrow> bool"
    and familyGift :: "'t"
  assumes "givenAtMarriage familyGift"
    "\<not> buysSacrament familyGift"
  shows "\<not> (\<forall> t. givenAtMarriage t \<longrightarrow> buysSacrament t)"
  using assms by blast

lemma the_cited_rule_concerns_consecration_conferred_for_a_price:
  fixes consecratesForPrice fallsUnderCanon :: "'p \<Rightarrow> bool"
    and minister :: "'p"
  assumes "consecratesForPrice minister"
    "\<forall> p. consecratesForPrice p \<longrightarrow> fallsUnderCanon p"
  shows "fallsUnderCanon minister"
  using assms by blast

lemma necessity_allows_a_lay_minister_in_the_case_where_the_priest_demands_a_price:
  fixes caretaker :: "'p"
    and ordained canBaptizeInNeed :: "'p \<Rightarrow> bool"
  assumes "\<not> ordained caretaker"
    "canBaptizeInNeed caretaker"
  shows "\<not> (\<forall> p. canBaptizeInNeed p \<longrightarrow> ordained p)"
  by (rule universal_availability_in_need_rules_out_an_absolute_ordained_minister_requirement[where layperson=caretaker]) (use assms in auto)+

lemma a_mass_stipend_and_a_price_of_consecration_cannot_be_distinguished_by_amount_alone:
  "\<not> (\<forall>a b. transfer_amount a = amount \<longrightarrow> transfer_amount b = amount \<longrightarrow>
       (treats_grace_as_sale a \<longleftrightarrow> treats_grace_as_sale b))"
  using equal_payments_can_differ_as_price_and_maintenance[where amount=amount] by blast

lemma a_penalty_for_an_earlier_fault_and_a_price_for_absolution_have_different_grounds:
  fixes ground :: "'t \<Rightarrow> 'g"
    and penaltyTitle priceOfAbsolution :: "'g"
    and transfer :: "'t"
  assumes "ground transfer = penaltyTitle"
    "penaltyTitle \<noteq> priceOfAbsolution"
  shows "ground transfer \<noteq> priceOfAbsolution"
  using assms by blast

lemma custom_does_not_set_aside_the_prohibition_of_a_sacramental_price:
  fixes customary price permitted :: "'t \<Rightarrow> bool"
    and exaction :: "'t"
  assumes "customary exaction"
    "price exaction"
    "\<forall> t. price t \<longrightarrow> \<not> permitted t"
  shows "customary exaction \<and> \<not> permitted exaction"
  using assms by blast

lemma the_same_obstruction_has_different_significance_before_and_after_acquisition_of_title:
  fixes holdsRight vindicatesRight :: "'s \<Rightarrow> bool"
    and beforeAward afterAward :: "'s"
  assumes "\<not> holdsRight beforeAward"
    "holdsRight afterAward"
    "\<forall> s. vindicatesRight s \<longrightarrow> holdsRight s"
  shows "(\<not> vindicatesRight beforeAward) \<and> holdsRight afterAward"
  using assms by blast

lemma the_grace_for_the_marital_office_precludes_treating_marriage_as_merely_a_natural_office:
  fixes spouse :: "'p"
    and receivesMaritalTask gracedForTask suppliedForWorthyUse :: "'p \<Rightarrow> bool"
  assumes "receivesMaritalTask spouse"
    "\<forall> p. receivesMaritalTask p \<longrightarrow> suppliedForWorthyUse p"
    "\<forall> p. suppliedForWorthyUse p \<longrightarrow> gracedForTask p"
  shows "\<not> (\<forall> p. receivesMaritalTask p \<longrightarrow> \<not> gracedForTask p)"

proof -
  have grace: "gracedForTask spouse"
    by (rule the_gift_of_an_office_can_include_grace_for_its_worthy_exercise[where receivesMaritalTask=receivesMaritalTask and suppliedForWorthyUse=suppliedForWorthyUse]) (use assms in auto)+
  with assms(1) show ?thesis by blast
qed

end
