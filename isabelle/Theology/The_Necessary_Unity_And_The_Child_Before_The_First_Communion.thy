theory The_Necessary_Unity_And_The_Child_Before_The_First_Communion
  imports Consecration_Reception_And_The_Unity_Of_The_Meal
begin

lemma identifying_all_eating_in_john_six_with_outward_reception_makes_the_outward_act_a_condition_for_life:
  fixes lives eats receives :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. lives p \<longrightarrow> eats p"
    "\<forall> p. eats p \<longrightarrow> receives p"
  shows "\<forall> p. lives p \<longrightarrow> receives p"
  by (rule reading_john_six_as_requiring_outward_reception_in_every_case_would_make_that_act_necessary_to_life[where lives=lives and eats=eats and receivesOutwardly=receives, OF assms(1-2)])

lemma a_baptized_member_who_dies_in_unity_before_eating_can_partake_in_the_eucharistic_benefit:
  fixes departing :: "'p"
    and baptized member inUnity orally participates benefit :: "'p \<Rightarrow> bool"
  assumes "baptized departing"
    "\<forall> p. baptized p \<longrightarrow> member p"
    "inUnity departing"
    "\<not> orally departing"
    "\<forall> p. member p \<longrightarrow> inUnity p \<longrightarrow> participates p"
    "\<forall> p. participates p \<longrightarrow> benefit p"
  shows "(member departing \<and> participates departing \<and> benefit departing \<and> \<not> orally departing) \<and> \<not> (\<forall> p. benefit p \<longrightarrow> orally p)"
  by (rule the_member_who_dies_before_eating_can_receive_the_benefit_of_the_unity_signified_by_the_eucharist[where departing=departing and baptized=baptized and incorporated=member and diesInUnity=inUnity and receivesOrally=orally and participates=participates and sharesBenefit=benefit, OF assms(1-6)])

lemma the_nutrition_argument_transfers_the_necessity_of_bodily_eating_to_the_way_spiritual_food_is_received:
  fixes nourished consumes canLive :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. canLive p \<longrightarrow> nourished p"
    "\<forall> p. nourished p \<longrightarrow> consumes p"
  shows "\<forall> p. canLive p \<longrightarrow> consumes p"
  using assms by blast

lemma incorporation_into_christ_by_desire_supplies_a_way_of_nourishment_that_corporeal_ingestion_does_not_model:
  fixes candidate :: "'p"
    and desires incorporated nourished orally :: "'p \<Rightarrow> bool"
  assumes "desires candidate"
    "\<forall> p. desires p \<longrightarrow> incorporated p"
    "\<forall> p. incorporated p \<longrightarrow> nourished p"
    "\<not> orally candidate"
  shows "(incorporated candidate \<and> nourished candidate) \<and> \<not> (\<forall> p. nourished p \<longrightarrow> orally p)"
  using assms by blast

lemma sharing_the_reference_to_the_passion_gives_equal_necessity_only_if_that_reference_exhausts_the_end_of_each_rite:
  fixes baptism eucharist :: "'r"
    and passion :: "'e"
    and refers :: "'r \<Rightarrow> 'e"
    and necessary :: "'r \<Rightarrow> bool"
  assumes "refers baptism = passion"
    "refers eucharist = passion"
    "necessary baptism"
    "\<forall> x y. refers x = refers y \<longrightarrow> necessary x \<longrightarrow> necessary y"
  shows "necessary eucharist"
  using assms by metis

lemma faith_as_foundation_and_charity_as_bond_order_two_signs_of_one_passion_to_distinct_ends:
  fixes baptism eucharist :: "'r"
    and foundation bond :: "'g"
    and refersToPassion :: "'r \<Rightarrow> bool"
    and endOf :: "'r \<Rightarrow> 'g"
  assumes "refersToPassion baptism \<and> refersToPassion eucharist"
    "endOf baptism = foundation"
    "endOf eucharist = bond"
    "foundation \<noteq> bond"
  shows "(refersToPassion baptism \<and> refersToPassion eucharist) \<and> endOf baptism \<noteq> endOf eucharist"
  using assms by metis

lemma the_necessity_of_spiritual_participation_is_compatible_with_a_baptized_child_living_without_outward_reception:
  fixes child :: "'p"
    and lives participates outward :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. lives p \<longrightarrow> participates p"
    "lives child \<and> \<not> outward child"
  shows "participates child \<and> \<not> (\<forall> p. lives p \<longrightarrow> outward p)"
  by (rule the_spiritual_reading_of_john_six_allows_the_condition_on_life_to_hold_without_every_person_having_received_outwardly[where child=child and lives=lives and eatsSpiritually=participates and receivesOutwardly=outward, OF assms(1-2)])

end
