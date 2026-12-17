theory Necessity_Under_An_End_And_Freedom_To_Choose_Means
  imports Lombard_Captivity_And_Agents_Of_Redemption_Arguments Lombard_Two_Wills_And_Merit_Arguments Aquinas_AngelicEnd Aquinas_TertiaPassion Witnesses_To_Glory_And_The_Two_Voices
begin

lemma a_necessity_incompatible_with_omnipotence_is_excluded_for_the_divine_savior:
  fixes savior :: "'p"
    and omnipotent externallyNecessitated :: "'p \<Rightarrow> bool"
  assumes "omnipotent savior"
    "\<forall> p. externallyNecessitated p \<longrightarrow> \<not> omnipotent p"
  shows "\<not> externallyNecessitated savior"
  using assms by blast

lemma the_exclusion_of_divine_coercion_leaves_open_a_necessity_relative_to_a_freely_fixed_ordinance:
  fixes actual alternative :: "'w"
    and ordained passion coercesGod :: "'w \<Rightarrow> bool"
  assumes "ordained actual"
    "\<forall> w. ordained w \<longrightarrow> passion w"
    "\<not> passion alternative"
    "\<not> coercesGod actual"
  shows "(passion actual \<and> \<not> (\<forall> w. passion w)) \<and> \<not> coercesGod actual"
proof -
  have relative: "passion actual \<and> \<not> (\<forall> w. passion w)" by (rule necessity_under_an_ordinance_does_not_establish_absolute_necessity[where actual=actual and alternative=alternative and ordained=ordained and passion=passion, OF assms(1-3)])
  with assms(4) show ?thesis by blast
qed

lemma isaiahs_willing_offering_excludes_necessity_in_the_sense_opposed_to_voluntariness:
  fixes passion :: "'e"
    and willing compelled :: "'e \<Rightarrow> bool"
  assumes "willing passion"
    "\<forall> e. compelled e \<longrightarrow> \<not> willing e"
  shows "\<not> compelled passion"
  using assms by blast

lemma the_requirement_of_a_means_for_a_chosen_end_does_not_establish_coercion_of_christs_human_will:
  fixes passion :: "'e"
    and requiredForEnd voluntarilyChosen coerced :: "'e \<Rightarrow> bool"
  assumes "requiredForEnd passion"
    "voluntarilyChosen passion"
    "\<forall> e. voluntarilyChosen e \<longrightarrow> \<not> coerced e"
  shows "(requiredForEnd passion \<and> \<not> coerced passion) \<and> \<not> (\<forall> e. requiredForEnd e \<longrightarrow> coerced e)"
  using assms by blast

lemma unassisted_inability_to_pay_and_the_possibility_of_pardon_leave_the_combination_of_justice_and_gift_open:
  fixes debtor :: "'p"
    and paysAlone releasedByJustice :: "'p \<Rightarrow> bool"
  assumes "\<not> paysAlone debtor"
    "\<forall> p. releasedByJustice p \<longrightarrow> paysAlone p"
  shows "\<not> releasedByJustice debtor"
  using assms by blast

lemma providing_the_satisfaction_a_debtor_cannot_supply_can_join_mercy_to_justice_in_one_release:
  fixes debtor :: "'p"
    and giftProvided debtSatisfied released paysAlone :: "'p \<Rightarrow> bool"
  assumes "giftProvided debtor"
    "\<forall> p. giftProvided p \<longrightarrow> debtSatisfied p"
    "\<forall> p. debtSatisfied p \<longrightarrow> released p"
    "\<not> paysAlone debtor"
  shows "(giftProvided debtor \<and> debtSatisfied debtor \<and> released debtor) \<and> \<not> (\<forall> p. released p \<longrightarrow> paysAlone p)"
  using assms by blast

lemma the_absence_of_a_passion_for_fallen_angels_extends_to_humans_only_if_rank_determines_the_same_remedy:
  fixes angel human :: "'n"
    and higher :: "'n \<Rightarrow> 'n \<Rightarrow> bool"
    and restoredByPassion :: "'n \<Rightarrow> bool"
  assumes "higher angel human"
    "\<not> restoredByPassion angel"
    "\<forall> a h. higher a h \<longrightarrow> restoredByPassion h \<longrightarrow> restoredByPassion a"
  shows "\<not> restoredByPassion human"
  using assms by blast

lemma the_fixity_of_the_fallen_angels_choice_changes_the_condition_of_possible_repair:
  fixes angel :: "'p"
    and first later :: "'t"
    and badEnd restored :: "'p \<Rightarrow> 't \<Rightarrow> bool"
    and follows :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "badEnd angel first"
    "follows first later"
    "\<forall> p t u. badEnd p t \<longrightarrow> follows t u \<longrightarrow> badEnd p u"
    "\<forall> p t. restored p t \<longrightarrow> \<not> badEnd p t"
  shows "badEnd angel later \<and> \<not> restored angel later"
proof -
  have history: "badEnd angel first \<and> badEnd angel later" by (rule a_fixed_angelic_choice_and_later_obstinacy[where a=angel and first=first and later=later and holdsBadEnd=badEnd and subsequent=follows, OF assms(1-3)])
  with assms(4) show ?thesis by blast
qed

lemma the_lifted_serpent_and_the_lifted_son_supply_a_typological_means_relative_to_an_end:
  fixes life cross :: "'e"
    and required :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and announced :: "'e \<Rightarrow> bool"
  assumes "announced life \<and> required life cross"
  shows "\<exists> e. announced e \<and> required e cross"
  using assms by blast

lemma johns_grain_image_makes_the_death_a_condition_of_the_announced_fruit:
  fixes actual :: "'w"
    and dies bearsFruit :: "'w \<Rightarrow> bool"
  assumes "\<forall> w. \<not> dies w \<longrightarrow> \<not> bearsFruit w"
    "bearsFruit actual"
  shows "\<not> \<not> dies actual"
  using assms by blast

lemma the_fruit_announced_in_john_is_conditioned_on_the_passage_to_death_in_the_order_foreknown:
  fixes other :: "'w"
    and possible otherWay sameDecree passion :: "'w \<Rightarrow> bool"
  assumes "possible other"
    "otherWay other"
    "\<forall> w. otherWay w \<longrightarrow> \<not> passion w"
    "\<forall> w. sameDecree w \<longrightarrow> passion w"
  shows "(possible other \<and> \<not> sameDecree other) \<and> \<not> (\<forall> w. possible w \<longrightarrow> sameDecree w)"
proof -
  have difference: "possible other \<and> \<not> sameDecree other" by (rule alternative_deliverance_is_consistent_with_power_but_not_with_the_same_fixed_decree[where alternative=other and possibleToGod=possible and savedByAnotherWay=otherWay and keepsSameDecree=sameDecree and passion=passion, OF assms(1-4)])
  then show ?thesis by blast
qed

lemma the_cup_prayer_gives_a_conditional_connection_between_its_requested_end_and_drinking_the_cup:
  fixes petition deliverance cup :: "bool"
  assumes "petition \<longrightarrow> deliverance"
    "deliverance \<longrightarrow> cup"
  shows "(petition \<longrightarrow> cup) \<and> \<not> (deliverance \<and> \<not> cup)"
  by (rule hilarys_reading_of_the_cup_requires_the_passion_as_a_condition_of_the_disciples_release[where petitionFulfilled=petition and deliverance=deliverance and drankCup=cup, OF assms(1,2)])

lemma the_prayer_conforms_to_the_fathers_disposition_while_leaving_the_question_of_absolute_possibility_distinct:
  fixes ordained passesWithoutDrinking :: "'w \<Rightarrow> bool"
  assumes "\<forall> w. ordained w \<longrightarrow> \<not> passesWithoutDrinking w"
  shows "\<not> (\<exists> w. ordained w \<and> passesWithoutDrinking w)"
  using assms by blast

lemma a_demand_of_divine_justice_would_exclude_other_ways_if_it_were_unconditional:
  fixes other :: "'w"
    and just satisfaction :: "'w \<Rightarrow> bool"
  assumes "just other"
    "\<forall> w. just w \<longrightarrow> satisfaction w"
  shows "satisfaction other"
  using assms by blast

lemma an_offense_against_the_one_who_waives_his_claim_does_not_impose_the_same_duties_as_a_judges_debt_to_another:
  fixes waiver :: "'e"
    and ownClaim thirdPartyWrong wrongInWaiving requiresPayment :: "'e \<Rightarrow> bool"
  assumes "ownClaim waiver \<and> \<not> thirdPartyWrong waiver"
    "\<forall> e. ownClaim e \<longrightarrow> \<not> thirdPartyWrong e \<longrightarrow> \<not> wrongInWaiving e"
    "\<not> requiresPayment waiver"
  shows "(\<not> wrongInWaiving waiver \<and> \<not> requiresPayment waiver) \<and> \<not> (\<forall> e. \<not> requiresPayment e \<longrightarrow> wrongInWaiving e)"
  using assms by blast

lemma the_ancient_fathers_belief_and_the_truth_of_faith_exclude_actual_falsity_of_the_predicted_passion:
  fixes passion :: "'c"
    and believed trueOf :: "'c \<Rightarrow> bool"
  assumes "believed passion"
    "\<forall> c. believed c \<longrightarrow> trueOf c"
  shows "trueOf passion"
  using assms by blast

lemma infallible_faith_about_the_decree_in_the_actual_order_does_not_assert_that_the_same_decree_is_absolutely_necessary:
  fixes actual other :: "'w"
    and foreknown passion :: "'w \<Rightarrow> bool"
  assumes "foreknown actual"
    "\<forall> w. foreknown w \<longrightarrow> passion w"
    "\<not> passion other"
  shows "(passion actual \<and> \<not> foreknown other) \<and> \<not> (\<forall> w. passion w)"
  using assms by blast

lemma augustines_assertion_of_another_possible_means_is_compatible_with_the_fittingness_of_the_way_chosen:
  fixes chosen other :: "'m"
    and canFree showsLove :: "'m \<Rightarrow> bool"
    and fitness :: "'m \<Rightarrow> nat"
  assumes "canFree chosen"
    "canFree other"
    "chosen \<noteq> other"
    "showsLove chosen"
    "\<forall> m. canFree m \<longrightarrow> fitness m \<le> fitness chosen"
  shows "(showsLove chosen \<and> canFree chosen) \<and> (\<exists> m. canFree m \<and> m \<noteq> chosen \<and> fitness m \<le> fitness chosen)"
proof -
  have augustine: "(showsLove chosen \<and> canFree chosen) \<and> (\<exists> m. canFree m \<and> m \<noteq> chosen \<and> fitness m \<le> fitness chosen) \<and> \<not> (\<forall> m. canFree m \<longrightarrow> m = chosen)" by (rule another_possible_means_of_liberation_is_compatible_with_the_special_fittingness_of_the_chosen_means[where chosen=chosen and alternative=other and canLiberate=canFree and showsLove=showsLove and fitness=fitness, OF assms(1-5)])
  then show ?thesis by blast
qed

end
