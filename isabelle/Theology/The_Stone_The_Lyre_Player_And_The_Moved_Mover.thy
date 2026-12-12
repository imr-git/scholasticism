theory The_Stone_The_Lyre_Player_And_The_Moved_Mover
  imports Aquinas_Existence Moral_Habit_Causes The_Willing_Debtor_And_The_Act_Of_Repayment
begin

lemma repeatedly_throwing_a_stone_need_not_change_its_own_direction_of_motion:
  fixes tendency :: "nat \<Rightarrow> 'd"
  assumes initial: "tendency 0 = down" and unchanged: "\<forall>n. tendency (Suc n) = tendency n"
  shows "\<forall>n. tendency n = down"
proof
  fix n
  show "tendency n = down" using initial unchanged by (induction n) auto
qed

lemma distinct_principles_of_one_person_can_move_one_another_without_same_respect_self_actualization:
  fixes moves :: "'p \<Rightarrow> 'p \<Rightarrow> 'r \<Rightarrow> bool" and actual potential :: "'p \<Rightarrow> 'r \<Rightarrow> bool" and owner :: "'p \<Rightarrow> 'a"
  assumes inOne: "owner guide = owner recipient" and motion: "moves guide recipient aspect"
    and transition: "\<And>p q r. moves p q r \<Longrightarrow> actual p r \<and> potential q r"
    and exclusive: "\<And>p r. actual p r \<Longrightarrow> \<not> potential p r"
  shows "guide \<noteq> recipient \<and> (\<exists>p q. owner p = owner q \<and> moves p q aspect) \<and> \<not> moves recipient recipient aspect"
proof -
  have same: "\<forall>x r. \<not> moves x x r"
    by (rule Aquinas_Existence.no_self_actualization[where moves=moves and actual=actual and potential=potential, OF transition exclusive])
  show ?thesis using same inOne motion by metis
qed

lemma an_appetite_can_acquire_a_quality_through_the_direction_under_which_it_acts:
  fixes moves :: "'p \<Rightarrow> 'p \<Rightarrow> bool" and receives :: "'p \<Rightarrow> bool"
  assumes drawn: "moves object appetite" and orders: "moves appetite member"
    and affected: "\<forall>p. (\<exists>q. moves q p) \<longrightarrow> receives p"
  shows "receives appetite \<and> (\<exists>q. moves appetite q) \<and> \<not> (\<forall>p. (\<exists>q. moves p q) \<longrightarrow> \<not> receives p)"
proof -
  have directions: "(\<exists>x. moves x appetite) \<and> (\<exists>y. moves appetite y) \<and> \<not> (\<forall>p. (\<exists>y. moves p y) \<longrightarrow> \<not> (\<exists>x. moves x p))"
    by (rule The_Willing_Debtor_And_The_Act_Of_Repayment.an_appetite_moved_by_an_object_can_move_something_else_without_being_purely_active
      [where moves=moves and object=object and will=appetite and member=member, OF drawn orders])
  show ?thesis using directions affected by blast
qed

lemma the_direction_of_appetite_and_of_reasoning_can_produce_habits_in_different_powers:
  fixes moved practiced disposed habit :: "'p \<Rightarrow> bool"
  assumes distinct: "appetite \<noteq> intellect" and underReason: "moved appetite" and underPrinciples: "moved intellect"
    and moralActs: "practiced appetite" and inferences: "practiced intellect"
    and imprint: "\<forall>p. moved p \<longrightarrow> practiced p \<longrightarrow> disposed p" and settles: "\<forall>p. disposed p \<longrightarrow> practiced p \<longrightarrow> habit p"
  shows "habit appetite \<and> habit intellect \<and> (\<exists>p q. habit p \<and> habit q \<and> p \<noteq> q)"
proof -
  have moral: "habit appetite"
    by (rule Moral_Habit_Causes.repeated_acts_dispose_the_recipient
      [where moved=moved and repeated=practiced and disposed=disposed and stableHabit=habit and appetite=appetite, OF underReason moralActs imprint settles])
  have science: "habit intellect"
    by (rule Moral_Habit_Causes.repeated_acts_dispose_the_recipient
      [where moved=moved and repeated=practiced and disposed=disposed and stableHabit=habit and appetite=intellect, OF underPrinciples inferences imprint settles])
  show ?thesis using moral science distinct by blast
qed

fun effects_of_practice :: "bool list \<Rightarrow> nat \<times> nat" where
  "effects_of_practice [] = (0, 0)"
| "effects_of_practice (True # xs) = (Suc (fst (effects_of_practice xs)), snd (effects_of_practice xs))"
| "effects_of_practice (False # xs) = (fst (effects_of_practice xs), Suc (snd (effects_of_practice xs)))"

lemma equal_numbers_of_well_and_ill_executed_practices_can_form_different_dispositions:
  "effects_of_practice (replicate n True) = (n,0) \<and> effects_of_practice (replicate n False) = (0,n)"
  by (induction n) auto

lemma no_rule_using_only_the_count_recovers_the_result_of_every_practice:
  "\<not> (\<exists>byCount :: nat \<Rightarrow> nat \<times> nat. \<forall>xs. byCount (length xs) = effects_of_practice xs)"
proof
  assume "\<exists>byCount :: nat \<Rightarrow> nat \<times> nat. \<forall>xs. byCount (length xs) = effects_of_practice xs"
  then obtain countResult where agrees: "\<forall>xs. countResult (length xs) = effects_of_practice xs" by blast
  have practice_values: "effects_of_practice (replicate 1 True) = (1,0) \<and> effects_of_practice (replicate 1 False) = (0,1)"
    by (rule equal_numbers_of_well_and_ill_executed_practices_can_form_different_dispositions)
  have a: "countResult (length (replicate 1 True)) = (1,0)"
    by (rule trans[OF agrees[rule_format, of "replicate 1 True"] conjunct1[OF practice_values]])
  have b: "countResult (length (replicate 1 False)) = (0,1)"
    by (rule trans[OF agrees[rule_format, of "replicate 1 False"] conjunct2[OF practice_values]])
  from a b show False by simp
qed

lemma an_imperfect_exercise_can_transmit_the_direction_of_a_principle_superior_to_the_acquired_habit:
  fixes rank :: "'c \<Rightarrow> nat" and guides produces :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
  assumes direction: "guides principle exercise" and effect: "produces exercise habit"
    and imperfect: "rank exercise < rank habit" and superior: "rank habit < rank principle"
  shows "(\<exists>c. guides c exercise \<and> produces exercise habit \<and> rank habit < rank c) \<and>
    \<not> (\<forall>c. guides c exercise \<longrightarrow> rank c \<le> rank exercise)"
  using assms by (meson less_trans not_less)

lemma a_firm_inclination_requires_rational_direction_to_count_as_a_moral_virtue:
  fixes settled chosenByRule moral :: "'d \<Rightarrow> bool"
  assumes "settled d" "\<not> chosenByRule d" "\<forall>x. moral x \<longrightarrow> chosenByRule x"
  shows "settled d \<and> \<not> moral d \<and> \<not> (\<forall>x. settled x \<longrightarrow> moral x)"
  using assms by blast

end

