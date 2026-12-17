theory Aquinas_TheUniversalGoodAndAnInclinationReceivedWithinTheWill
  imports Aquinas_TheIntellectualLightTheReceivedLikenessAndTheActOfKnowing Moral_Voluntary Lombard_Grace_Virtue_And_Exercise_Arguments
begin

lemma external_origin_would_exclude_a_voluntary_act_if_every_external_source_were_coercive:
  fixes chosen :: "'act"
    and voluntary externalSource coerced :: "'act \<Rightarrow> bool"
  assumes "voluntary chosen"
    "\<forall> a. voluntary a \<longrightarrow> \<not> coerced a"
    "\<forall> a. externalSource a \<longrightarrow> coerced a"
  shows "\<not> externalSource chosen"
  using assms by blast

lemma an_act_from_an_internal_principle_conflicts_with_an_external_origin_only_when_both_are_predicated_of_the_same_explanatory_role:
  fixes deed :: "'act"
    and inclination :: "'principle"
    and fromWithin :: "'act \<Rightarrow> 'principle \<Rightarrow> bool"
    and received :: "'principle \<Rightarrow> bool"
  assumes "fromWithin deed inclination"
    "received inclination"
  shows "(\<exists> p. fromWithin deed p \<and> received p) \<and> \<not> (\<forall> a p. fromWithin a p \<longrightarrow> \<not> received p)"
  using assms by blast

lemma the_imputability_of_an_act_to_an_agent_who_chooses_it_does_not_pass_to_an_instrument_which_has_no_choice:
  fixes person tool :: "'being"
    and acted chooses responsible :: "'being \<Rightarrow> bool"
  assumes "acted person \<and> chooses person"
    "acted tool \<and> \<not> chooses tool"
    "\<forall> p. responsible p \<longrightarrow> chooses p"
    "\<forall> p. acted p \<longrightarrow> chooses p \<longrightarrow> responsible p"
  shows "(responsible person \<and> \<not> responsible tool) \<and> person \<noteq> tool"
  using assms by metis

lemma the_command_to_work_and_the_divine_work_in_willing_and_accomplishing_in_philippians_can_concern_the_same_people:
  fixes believer :: "'person"
    and addressed divineWilling divineDoing :: "'person \<Rightarrow> bool"
  assumes "addressed believer"
    "divineWilling believer \<and> divineDoing believer"
  shows "(addressed believer \<and> divineWilling believer \<and> divineDoing believer) \<and> \<not> (\<forall> p. addressed p \<longrightarrow> \<not> divineWilling p)"
  using assms by blast

lemma a_particular_good_can_attract_the_will_without_filling_the_whole_range_of_its_appetite:
  fixes created divine :: "'object"
    and unmet :: "'need"
    and attractive :: "'object \<Rightarrow> bool"
    and fills :: "'object \<Rightarrow> 'need \<Rightarrow> bool"
  assumes "attractive created"
    "\<not> fills created unmet"
    "\<forall> n. fills divine n"
  shows "(attractive created \<and> \<not> (\<forall> n. fills created n)) \<and> created \<noteq> divine"
  using assms by metis

lemma the_good_to_which_the_will_is_ordered_and_the_cause_of_its_power_to_will_give_two_distinct_grounds_for_divine_motion:
  fixes god :: "'being"
    and universalGood givesAppetite asObject withinWill :: "'being \<Rightarrow> bool"
  assumes "universalGood god"
    "givesAppetite god"
    "\<forall> a. universalGood a \<longrightarrow> asObject a"
    "\<forall> a. givesAppetite a \<longrightarrow> withinWill a"
  shows "(asObject god \<and> withinWill god) \<and> givesAppetite god"
  using movement_of_the_will_as_object_and_as_intrinsic_inclination[where god=god and universalGood=universalGood and causesAppetite=givesAppetite and movesAsObject=asObject and movesWithin=withinWill, OF assms] assms(2) by blast

lemma giving_the_will_its_own_inclination_and_moving_it_according_to_that_inclination_leave_no_ground_for_coercion_in_the_source_alone:
  fixes deed :: "'act"
    and elicited fromInclination coercive sourced :: "'act \<Rightarrow> bool"
  assumes "elicited deed"
    "\<forall> a. elicited a \<longrightarrow> fromInclination a"
    "\<forall> a. coercive a \<longrightarrow> \<not> fromInclination a"
    "sourced deed"
  shows "(sourced deed \<and> \<not> coercive deed) \<and> \<not> (\<forall> a. sourced a \<longrightarrow> coercive a)"
  using elicited_willing_excludes_coercion[where elicited=elicited and fromInclination=fromInclination and violent=coercive and a=deed] assms by blast

lemma acting_from_an_intrinsic_source_is_compatible_with_that_sources_being_received_from_another:
  fixes giver agent :: "'person"
    and power :: "'principle"
    and deed :: "'act"
    and gives :: "'person \<Rightarrow> 'person \<Rightarrow> 'principle \<Rightarrow> bool"
    and uses :: "'person \<Rightarrow> 'principle \<Rightarrow> 'act \<Rightarrow> bool"
  assumes "gives giver agent power"
    "uses agent power deed"
    "giver \<noteq> agent"
  shows "(\<exists> p. uses agent p deed \<and> gives giver agent p) \<and> \<not> (\<forall> g p. gives g agent p \<longrightarrow> g = agent)"
  using assms by blast

lemma divine_aid_and_a_persons_own_act_can_jointly_ground_merit_under_the_stated_conditions_for_imputation:
  fixes believing :: "'act"
    and aided human merits :: "'act \<Rightarrow> bool"
  assumes "aided believing"
    "human believing"
    "\<forall> a. aided a \<longrightarrow> human a \<longrightarrow> merits a"
  shows "(\<exists> a. merits a \<and> aided a \<and> human a) \<and> \<not> (\<forall> a. aided a \<longrightarrow> \<not> human a)"
  using grace_as_principal_source_and_the_wills_cooperation_do_not_compete_for_the_same_role[where believing=believing and graced=aided and human=human and merit=merits, OF assms] .

end
