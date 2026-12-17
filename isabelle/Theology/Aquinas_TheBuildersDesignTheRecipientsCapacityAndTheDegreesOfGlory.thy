theory Aquinas_TheBuildersDesignTheRecipientsCapacityAndTheDegreesOfGlory
  imports Aquinas_OneMeritoriousActAndTheSuccessionOfAngelicOperations
begin

lemma a_gift_chosen_freely_can_follow_a_natural_ranking_in_the_actual_order_even_when_another_allocation_was_possible:
  fixes lower higher :: "'person"
    and actual alternative :: "'kind"
    and ability :: "'person \<Rightarrow> nat"
    and grant :: "'kind \<Rightarrow> 'person \<Rightarrow> nat"
  assumes "ability lower < ability higher"
    "grant actual lower < grant actual higher"
    "grant alternative higher < grant alternative lower"
  shows "(ability lower < ability higher \<and> grant actual lower < grant actual higher) \<and> actual \<noteq> alternative \<and> \<not> (\<forall> p. grant p lower < grant p higher)"
  using assms by (meson less_asym)

lemma pauls_exclusion_of_work_as_the_price_of_grace_would_exclude_natural_rank_only_if_rank_were_the_same_kind_of_preceding_claim:
  fixes work nature :: "'kind"
    and countsAsWorkGround groundOfGift :: "'kind \<Rightarrow> bool"
  assumes "countsAsWorkGround work"
    "\<forall> c. countsAsWorkGround c \<longrightarrow> \<not> groundOfGift c"
    "groundOfGift nature \<longrightarrow> groundOfGift work"
  shows "\<not> groundOfGift work \<and> \<not> groundOfGift nature"
  using assms by blast

lemma one_shared_end_requires_the_same_relation_between_natural_rank_and_grace_only_under_a_uniformity_premise_about_recipients:
  fixes humans angels :: "'kind"
    and finalGood :: "'kind \<Rightarrow> 'kind"
    and followsNaturalRank :: "'kind \<Rightarrow> bool"
  assumes "finalGood humans = finalGood angels"
    "\<not> followsNaturalRank humans"
    "\<forall> x y. finalGood x = finalGood y \<longrightarrow> followsNaturalRank y \<longrightarrow> followsNaturalRank x"
  shows "\<not> followsNaturalRank angels \<and> \<not> followsNaturalRank humans"
  using assms by blast

lemma the_masters_two_comparisons_place_the_more_acute_angel_higher_in_grace_while_the_lesser_angel_still_has_real_natural_knowledge:
  fixes lower higher :: "'person"
    and spiritual immortal :: "'person \<Rightarrow> bool"
    and subtlety acuity graceRank :: "'person \<Rightarrow> nat"
  assumes "\<forall> a. spiritual a \<and> immortal a"
    "0 < acuity lower"
    "acuity lower < acuity higher"
    "subtlety lower < subtlety higher"
    "\<forall> x y. subtlety x < subtlety y \<longrightarrow> acuity x < acuity y \<longrightarrow> graceRank x < graceRank y"
  shows "((spiritual lower \<and> immortal lower) \<and> (spiritual higher \<and> immortal higher)) \<and> acuity lower \<noteq> 0 \<and> graceRank lower < graceRank higher"
  proof -
    have c: "\<And>a. spiritual a \<and> immortal a" using assms(1) by blast
    have h: "(spiritual lower \<and> immortal lower) \<and> (spiritual higher \<and> immortal higher) \<and> acuity lower \<noteq> 0 \<and> acuity lower \<noteq> acuity higher" using shared_angelic_endowments_allow_unequal_acuity_without_ignorance[where lower=lower and higher=higher and spiritual=spiritual and immortal=immortal and acuity=acuity, OF c assms(2,3)] .
    show ?thesis using h assms(3,4,5) by blast
  qed

lemma lombards_apportionment_orders_the_dignity_of_the_two_recipient_groups_while_aquinass_quotation_ends_with_their_gifts:
  fixes lower higher :: "'person"
    and subtlety acuity dignity :: "'person \<Rightarrow> nat"
    and allotted :: "'person \<Rightarrow> 'kind"
    and measure :: "'kind \<Rightarrow> nat"
  assumes "subtlety lower < subtlety higher \<and> acuity lower < acuity higher"
    "\<forall> x y. subtlety x < subtlety y \<longrightarrow> acuity x < acuity y \<longrightarrow> measure (allotted x) < measure (allotted y)"
    "\<forall> x y. measure (allotted x) < measure (allotted y) \<longrightarrow> dignity x < dignity y"
  shows "(allotted lower \<noteq> allotted higher \<and> \<not> dignity higher < dignity lower) \<and> (measure (allotted lower) < measure (allotted higher) \<and> dignity lower < dignity higher)"
  using the_two_orders_of_angelic_rank_follow_the_apportionment_of_gifts_in_the_masters_comparison[where lower=lower and higher=higher and subtlety=subtlety and acuity=acuity and allotted=allotted and measure=measure and dignity=dignity, OF assms] by blast

lemma stones_differently_prepared_for_one_house_can_show_an_order_of_intended_offices_without_earning_their_stations:
  fixes modest fine :: "'person"
    and finish station :: "'person \<Rightarrow> nat"
    and meritedPosition :: "'person \<Rightarrow> bool"
  assumes "finish modest < finish fine"
    "\<forall> x y. finish x < finish y \<longrightarrow> station x < station y"
    "\<not> meritedPosition fine"
  shows "(finish modest < finish fine \<and> station modest < station fine) \<and> \<not> (\<forall> x y. station x < station y \<longrightarrow> meritedPosition y)"
  using assms by blast

lemma unimpeded_full_use_of_unequal_capacity_propagates_a_strict_comparison_through_conversion_to_grace_and_glory:
  fixes lower higher :: "'person"
    and capacity converts moreGrace moreGlory :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "capacity higher lower"
    "\<forall> x y. capacity x y \<longrightarrow> converts x y"
    "\<forall> x y. converts x y \<longrightarrow> moreGrace x y"
    "\<forall> x y. converts x y \<longrightarrow> moreGlory x y"
  shows "converts higher lower \<and> moreGrace higher lower \<and> moreGlory higher lower"
  using different_capacities_and_degrees_of_glory[where moreGifted=capacity and strongerConversion=converts and moreGrace=moreGrace and moreGlory=moreGlory, OF assms(2,3,4)] assms(1,2) by blast

lemma a_single_giver_can_freely_assign_both_the_capacity_and_its_fitting_gift_in_the_same_order:
  fixes lower higher :: "'person"
    and endowed allotted :: "'person \<Rightarrow> nat"
    and givesCapacity givesGrace :: "'person \<Rightarrow> bool"
  assumes "givesCapacity lower \<and> givesCapacity higher"
    "\<forall> x. givesCapacity x \<longrightarrow> givesGrace x"
    "endowed lower < endowed higher"
    "\<forall> x y. endowed x < endowed y \<longrightarrow> allotted x < allotted y"
  shows "(givesGrace lower \<and> givesGrace higher) \<and> allotted lower < allotted higher"
  using assms by blast

lemma a_directly_given_capacity_can_serve_in_the_order_of_bestowal_without_turning_the_first_gift_into_a_wage_for_work:
  fixes angel :: "'person"
    and naturalCapacity grace :: "'kind"
    and bestowed :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and fittedTo :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and earns :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "bestowed angel naturalCapacity"
    "fittedTo grace naturalCapacity"
    "\<forall> p a g. bestowed p a \<longrightarrow> fittedTo g a \<longrightarrow> bestowed p g"
    "\<not> earns angel grace"
  shows "(bestowed angel grace \<and> fittedTo grace naturalCapacity) \<and> \<not> (\<forall> p g. bestowed p g \<longrightarrow> earns p g)"
  using assms by blast

lemma different_species_of_angels_and_individual_humans_within_one_species_do_not_supply_the_same_kind_of_comparison:
  fixes first second angelOne angelTwo :: "'person"
    and species :: "'person \<Rightarrow> 'kind"
    and capacity exercise :: "'person \<Rightarrow> nat"
    and hindered :: "'person \<Rightarrow> bool"
  assumes "species first = species second"
    "species angelOne \<noteq> species angelTwo"
    "capacity first < capacity second"
    "\<not> hindered first \<and> hindered second"
    "exercise second < exercise first"
  shows "(species first = species second \<and> species angelOne \<noteq> species angelTwo) \<and> (hindered second \<and> \<not> (\<forall> x y. capacity x < capacity y \<longrightarrow> exercise x < exercise y))"
  using assms by (meson less_asym)

end
