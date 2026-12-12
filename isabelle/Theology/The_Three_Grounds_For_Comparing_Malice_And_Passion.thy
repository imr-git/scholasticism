theory The_Three_Grounds_For_Comparing_Malice_And_Passion
  imports Why_Choice_Can_Precede_Habit
begin

lemma worse_ignorance_of_the_practical_end_would_excuse_more_only_if_the_measure_of_error_always_measured_the_excuse:
  fixes malicious passionate :: "'a"
    and principleIgnorance worseError greaterExcuse :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "principleIgnorance malicious passionate"
    "\<forall> a b. principleIgnorance a b \<longrightarrow> worseError a b"
    "\<forall> a b. worseError a b \<longrightarrow> greaterExcuse a b"
  shows "greaterExcuse malicious passionate"
  using assms by blast

lemma error_in_ranking_the_loss_can_follow_a_deliberate_choice_without_absorbing_the_choice_into_an_excusing_ignorance:
  fixes chooser :: "'a"
    and knowsWrong acceptsLoss judgesWorthwhile judgesWell excusedForUnawareness :: "'a \<Rightarrow> bool"
  assumes "knowsWrong chooser \<and> acceptsLoss chooser"
    "\<forall> a. acceptsLoss a \<longrightarrow> judgesWorthwhile a"
    "\<forall> a. knowsWrong a \<longrightarrow> judgesWorthwhile a \<longrightarrow> \<not> judgesWell a"
    "\<forall> a. excusedForUnawareness a \<longrightarrow> \<not> knowsWrong a"
  shows "(\<not> judgesWell chooser \<and> \<not> excusedForUnawareness chooser) \<and> \<not> (\<forall> a. \<not> judgesWell a \<longrightarrow> excusedForUnawareness a)"
proof -
 note r = recognizing_what_is_wrong_and_choosing_it_as_worth_its_cost_can_coexist[where chooser=chooser and knowsWrong=knowsWrong and acceptsLoss=acceptsLoss and judgesWorthwhile=judgesWorthwhile and judgesWell=judgesWell, OF assms(1-3)]
 from r assms(4) show ?thesis by blast
qed

lemma a_stronger_habit_would_excuse_more_than_passion_if_every_stronger_inclination_counted_like_stronger_external_pressure:
  fixes habit feeling :: "'a"
    and stronger lessOwned lessCulpable :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "stronger habit feeling"
    "\<forall> x y. stronger x y \<longrightarrow> lessOwned x y"
    "\<forall> x y. lessOwned x y \<longrightarrow> lessCulpable x y"
  shows "lessCulpable habit feeling"
  using assms by blast

lemma an_inclination_from_within_the_will_can_be_stronger_than_a_passion_without_being_more_external:
  fixes habitual passionate :: "'a"
    and intrinsicSource quasiExternal :: "'a \<Rightarrow> bool"
    and stronger :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "intrinsicSource habitual \<and> quasiExternal passionate"
    "\<forall> a. intrinsicSource a \<longrightarrow> \<not> quasiExternal a"
    "stronger habitual passionate"
  shows "(stronger habitual passionate \<and> \<not> quasiExternal habitual) \<and> \<not> (\<forall> x y. stronger x y \<longrightarrow> quasiExternal y \<longrightarrow> quasiExternal x)"
  using assms by blast

lemma sharing_the_presence_of_choice_would_equalize_two_faults_only_if_the_presence_of_choice_exhausted_their_relevant_difference:
  fixes malicious passionate :: "'a"
    and chooses :: "'a \<Rightarrow> bool"
    and equalGravity :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "chooses malicious \<and> chooses passionate"
    "\<forall> x y. chooses x \<longrightarrow> chooses y \<longrightarrow> equalGravity x y"
  shows "equalGravity malicious passionate"
  using assms by blast

lemma a_wrong_choice_under_passion_can_be_made_by_the_agent_without_choice_being_its_first_principle:
  fixes malicious passionate :: "'a"
    and chooses wouldChooseApart inducedByPassion choiceFirst :: "'a \<Rightarrow> bool"
  assumes "(chooses malicious \<and> choiceFirst malicious) \<and> (chooses passionate \<and> \<not> wouldChooseApart passionate)"
    "\<forall> a. chooses a \<longrightarrow> \<not> wouldChooseApart a \<longrightarrow> inducedByPassion a"
    "\<forall> a. inducedByPassion a \<longrightarrow> \<not> choiceFirst a"
  shows "(choiceFirst malicious \<and> chooses passionate \<and> \<not> choiceFirst passionate) \<and> \<not> (\<forall> a. chooses a \<longrightarrow> choiceFirst a)"
  using assms by blast

lemma elihus_judgment_on_those_who_would_not_understand_reaches_greater_fault_only_with_a_principle_relating_increased_penalty_to_guilt:
  fixes person :: "'p"
    and couldKnow refuses turnsAway sins greaterPenalty greaterFault :: "'p \<Rightarrow> bool"
  assumes "couldKnow person \<and> refuses person \<and> turnsAway person"
    "\<forall> p. turnsAway p \<longrightarrow> sins p"
    "\<forall> p. couldKnow p \<longrightarrow> refuses p \<longrightarrow> sins p \<longrightarrow> greaterPenalty p"
    "\<forall> p. greaterPenalty p \<longrightarrow> greaterFault p"
  shows "\<exists> p. couldKnow p \<and> refuses p \<and> sins p \<and> greaterFault p"
proof -
 note r = elihus_description_of_those_who_turn_away_and_will_not_understand_supplies_a_case_of_deliberate_wrong[where person=person and couldKnow=couldKnow and refuses=refuses and turnsAway=turnsAway and sins=sins, OF assms(1,2)]
 from r assms(3,4) show ?thesis by blast
qed

lemma closer_voluntary_ownership_enduring_disposition_and_corruption_of_the_practical_end_supply_different_comparisons:
  fixes malicious passionate :: "'a"
    and otherThingsEqual closerToWill longer greaterGravity moreDanger :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and enduring passing corruptEnd interrupted :: "'a \<Rightarrow> bool"
  assumes "otherThingsEqual malicious passionate \<and> closerToWill malicious passionate"
    "\<forall> x y. otherThingsEqual x y \<longrightarrow> closerToWill x y \<longrightarrow> greaterGravity x y"
    "enduring malicious \<and> passing passionate"
    "\<forall> x y. enduring x \<longrightarrow> passing y \<longrightarrow> longer x y"
    "corruptEnd malicious \<and> interrupted passionate"
    "\<forall> x y. corruptEnd x \<longrightarrow> interrupted y \<longrightarrow> moreDanger x y"
  shows "greaterGravity malicious passionate \<and> longer malicious passionate \<and> moreDanger malicious passionate"
proof -
 have c: "corruptEnd malicious" and i: "interrupted passionate" using assms(5) by auto
 note danger = a_defect_at_the_end_is_graver_than_temporary_interruption[where corruptEnd=corruptEnd and temporarilyImpeded=interrupted and graver=moreDanger and malice=malicious and passion=passionate, OF c i assms(6)]
 from danger assms(1-4) show ?thesis by blast
qed

end
