theory Aquinas_TheDurationOfARespiteAfterResistance
  imports Aquinas_TheRealityOfASignAndTheSourceOfItsAuthority Lombard_Angelic_Creation
begin

lemma a_later_attack_in_the_passion_refutes_a_permanent_prohibition_but_does_not_measure_the_intervening_rest:
  fixes desert passion rest :: "'time"
    and attacks :: "'time \<Rightarrow> bool"
  assumes "attacks passion"
    "\<not> attacks rest"
    "desert \<noteq> passion"
  shows "(desert \<noteq> passion \<and> attacks passion \<and> passion \<noteq> rest) \<and> \<not> (\<forall> t. \<not> attacks t) \<and> \<not> (\<forall> t. attacks t)"
  using assms by metis

lemma a_stronger_desire_to_renew_an_attack_does_not_grant_the_permission_needed_to_renew_it:
  fixes earlier relief :: "'time"
    and eagerness :: "'time \<Rightarrow> nat"
    and permitted attacks :: "'time \<Rightarrow> bool"
  assumes "eagerness earlier < eagerness relief"
    "\<not> permitted relief"
    "\<forall> t. attacks t \<longrightarrow> permitted t"
  shows "(eagerness earlier < eagerness relief \<and> \<not> attacks relief) \<and> \<not> (\<forall> t. eagerness earlier < eagerness t \<longrightarrow> attacks t)"
  using assms by blast

lemma matthews_departure_supplies_a_time_with_no_continued_attack_without_fixing_the_length_of_the_interval:
  fixes contest departure :: "'time"
    and contests left :: "'time \<Rightarrow> bool"
  assumes "contests contest"
    "left departure"
    "\<forall> t. left t \<longrightarrow> \<not> contests t"
  shows "(contests contest \<and> \<not> contests departure \<and> contest \<noteq> departure) \<and> \<not> (\<forall> t. contests t)"
  using assms by metis

lemma a_restriction_indexed_by_the_vice_and_a_restriction_indexed_by_the_person_and_the_interval_have_different_consequences:
  fixes episode :: "'trial"
    and first :: "'person"
    and pride :: "'vice"
    and victim :: "'trial \<Rightarrow> 'person"
    and vice :: "'trial \<Rightarrow> 'vice"
    and during permitted attacks :: "'trial \<Rightarrow> bool"
  assumes "victim episode = first \<and> vice episode \<noteq> pride \<and> during episode"
    "\<forall> e. victim e = first \<and> during e \<longrightarrow> \<not> permitted e"
    "\<forall> e. attacks e \<longrightarrow> permitted e"
  shows "(victim episode = first \<and> during episode \<and> \<not> attacks episode) \<and> \<not> (vice episode = pride) \<and> (\<exists> e. victim e = first \<and> during e \<and> vice e \<noteq> pride)"
  using defeated_tempter_lacks_a_further_attempt_conditionally[where defeated="\<lambda>e. victim e = first \<and> during e" and permission=permitted and temptsAgain=attacks, OF assms(2,3)] assms(1) by blast

lemma the_case_of_the_man_who_is_left_and_later_revisited_permits_a_real_respite_under_either_account_of_its_cause:
  fixes rest returnTime :: "'time"
    and attacks permitted willing :: "'time \<Rightarrow> bool"
  assumes "\<forall> t. attacks t \<longrightarrow> permitted t \<and> willing t"
    "\<not> permitted rest \<or> \<not> willing rest"
    "attacks returnTime"
  shows "(\<not> attacks rest \<and> attacks returnTime \<and> rest \<noteq> returnTime) \<and> (permitted returnTime \<and> willing returnTime) \<and> \<not> (\<forall> t. \<not> attacks t)"
  using a_temporary_withdrawal_does_not_rule_out_a_later_return[where pause=rest and returnTime=returnTime and tempts=attacks] assms by blast

lemma a_respite_protects_the_person_in_the_interval_even_when_the_agent_remains_hostile_and_returns_afterwards:
  fixes respite later :: "'time"
    and canPress envies presses :: "'time \<Rightarrow> bool"
  assumes "\<not> canPress respite"
    "envies respite"
    "\<forall> t. presses t \<longrightarrow> canPress t"
    "presses later"
  shows "(envies respite \<and> \<not> presses respite) \<and> (canPress later \<and> presses later) \<and> respite \<noteq> later"
  using assms by metis

end
