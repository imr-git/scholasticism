theory Aquinas_TheThreeSensesOfOrderInTheFallenAngels
  imports Aquinas_MembershipByGraceAndThePersistenceOfCreatedNatures Lombard_First_Evil_And_Privation_Arguments
begin

lemma the_disorder_of_a_fault_can_damage_one_good_without_removing_every_measure_form_and_order_of_the_subject:
  fixes fallen :: "'spirit"
    and being choice :: "'respect"
    and orderly :: "'spirit \<Rightarrow> 'respect \<Rightarrow> bool"
  assumes "orderly fallen being"
    "\<not> orderly fallen choice"
  shows "being \<noteq> choice \<and> \<not> (\<forall> s r t. \<not> orderly s r \<longrightarrow> \<not> orderly s t)"
  using assms by metis

lemma exclusion_from_a_holy_order_requires_no_exclusion_from_precedence_by_nature:
  fixes rebel :: "'spirit"
    and ranked heavenly holy :: "'spirit \<Rightarrow> bool"
  assumes "\<not> holy rebel"
    "\<forall> a. heavenly a \<longrightarrow> holy a"
    "ranked rebel"
  shows "(ranked rebel \<and> \<not> heavenly rebel) \<and> \<not> (\<forall> a. ranked a \<longrightarrow> heavenly a)"
  using assms by blast

lemma the_report_of_a_fall_from_every_rank_only_distributes_the_names_if_every_rank_of_origin_confers_its_present_title:
  fixes former :: "'spirit"
    and seraphim :: "'rank"
    and fallsFrom namesNow :: "'spirit \<Rightarrow> 'rank \<Rightarrow> bool"
  assumes "fallsFrom former seraphim"
    "\<not> namesNow former seraphim"
  shows "(\<exists> a r. fallsFrom a r \<and> \<not> namesNow a r) \<and> \<not> (\<forall> a r. fallsFrom a r \<longrightarrow> namesNow a r)"
  using assms by blast

lemma the_struggle_in_ephesians_attests_titles_for_hostile_powers_without_calling_them_blessed:
  fixes adversary :: "'spirit"
    and opponent princely fallen blessed :: "'spirit \<Rightarrow> bool"
  assumes "opponent adversary \<and> princely adversary"
    "\<forall> x. opponent x \<longrightarrow> fallen x"
    "\<forall> x. fallen x \<longrightarrow> \<not> blessed x"
  shows "(\<exists> a. fallen a \<and> princely a) \<and> \<not> (\<forall> a. princely a \<longrightarrow> blessed a)"
  using assms by blast

lemma a_fallen_angel_can_retain_natural_rank_have_lost_initial_grace_and_never_have_held_a_grade_of_consummated_glory:
  fixes origin fallenState :: "'stage"
    and nature rank initialGift glory endReached :: "'stage \<Rightarrow> bool"
  assumes "\<forall> t. nature t"
    "\<forall> t. nature t \<longrightarrow> rank t"
    "\<forall> t. \<not> endReached t"
    "\<forall> t. glory t \<longrightarrow> endReached t"
    "initialGift origin \<and> \<not> initialGift fallenState"
  shows "(rank origin \<and> rank fallenState) \<and> (initialGift origin \<and> \<not> initialGift fallenState) \<and> (\<forall> t. \<not> glory t) \<and> origin \<noteq> fallenState"
  using natural_angelic_rank_survives_loss_of_grace[where angelicNature=nature and naturalRank=rank and perfectedInGlory=glory and attainedFinalEnd=endReached] assms by metis

lemma lombards_counterfactual_naming_and_aquinass_actual_initial_grace_are_different_readings_of_the_fallen_angels_prior_rank:
  fixes origin :: "'stage"
    and rebel :: "'spirit"
    and designation :: "'rank"
    and suited commonGift constituted :: "'stage \<Rightarrow> bool"
    and named wouldReceive actual :: "'spirit \<Rightarrow> 'rank \<Rightarrow> bool"
  assumes "suited origin"
    "\<not> commonGift origin"
    "\<forall> t. constituted t \<longrightarrow> commonGift t"
    "wouldReceive rebel designation"
    "\<forall> x r. wouldReceive x r \<longrightarrow> named x r"
    "\<forall> x r. actual x r \<longrightarrow> constituted origin"
  shows "(named rebel designation \<and> \<not> actual rebel designation) \<and> \<not> (\<forall> x r. named x r \<longrightarrow> actual x r)"
  using the_counterfactual_grant_if_they_had_stood_explains_the_title_without_actual_prior_membership[where initial=origin and rebel=rebel and rank=designation and suited=suited and commonGift=commonGift and orderEstablished=constituted and named=named and wouldReceiveIfSteadfast=wouldReceive and actualMember=actual, OF assms] by blast

lemma the_order_of_a_fallen_spirits_good_nature_can_remain_in_the_very_subject_that_is_wicked:
  fixes fallen innocent :: "'being"
    and naturallyGood defective wicked ranked :: "'being \<Rightarrow> bool"
  assumes "wicked fallen"
    "\<forall> x. wicked x \<longrightarrow> defective x"
    "\<forall> x. defective x \<longrightarrow> naturallyGood x"
    "\<forall> x. naturallyGood x \<longrightarrow> ranked x"
    "naturallyGood innocent \<and> \<not> wicked innocent"
  shows "(ranked fallen \<and> wicked fallen) \<and> (naturallyGood innocent \<and> \<not> wicked innocent) \<and> \<not> (\<forall> x. ranked x \<longrightarrow> wicked x)"
  using a_privative_fault_requires_the_good_nature_of_the_one_who_is_wicked[where human=fallen and goodNature=naturallyGood and defective=defective and wicked=wicked, OF assms(1-3)] assms(4,5) by blast

lemma the_order_intended_by_the_ruler_and_the_end_intended_by_the_agent_can_differ_in_one_and_the_same_operation:
  fixes god rebel :: "'agent"
    and divineEnd wickedEnd :: "'end"
    and intention :: "'agent \<Rightarrow> 'end"
  assumes "intention god = divineEnd"
    "intention rebel = wickedEnd"
    "divineEnd \<noteq> wickedEnd"
  shows "intention god \<noteq> intention rebel \<and> god \<noteq> rebel \<and> \<not> (\<forall> x. intention x = divineEnd)"
  using assms by metis

lemma the_three_names_requiring_charity_indwelling_or_freedom_are_excluded_by_their_three_opposed_defects:
  fixes fallen :: "'spirit"
    and seraph throne dominion prince charity indwelling free :: "'spirit \<Rightarrow> bool"
  assumes "(\<forall> a. seraph a \<longrightarrow> charity a) \<and> (\<forall> a. throne a \<longrightarrow> indwelling a) \<and> (\<forall> a. dominion a \<longrightarrow> free a)"
    "\<not> charity fallen \<and> \<not> indwelling fallen \<and> \<not> free fallen"
    "prince fallen"
  shows "(\<not> seraph fallen \<and> \<not> throne fallen \<and> \<not> dominion fallen) \<and> (\<exists> a. prince a \<and> \<not> dominion a)"
  using assms by blast

end
