theory The_Strength_Of_Sin_And_Power_In_Weakness
  imports Moral_Virtue The_Goodness_Of_The_Mosaic_Law_And_The_Office_Of_Its_Messengers The_Habit_Of_Fortitude_And_Its_Proper_Matter_Disputed Sobriety_And_Reason
begin

lemma the_due_perfection_of_a_rational_power_makes_its_proper_works_good:
  fixes proper full defective evil good :: "'a \<Rightarrow> bool"
  assumes perfects: "\<forall>a. proper a \<longrightarrow> full a" and integrity: "\<forall>a. full a \<longrightarrow> \<not> defective a"
    and privation: "\<forall>a. evil a \<longrightarrow> defective a" and division: "\<forall>a. proper a \<longrightarrow> good a \<or> evil a"
  shows "(\<forall>a. proper a \<longrightarrow> good a) \<and> \<not> (\<exists>a. proper a \<and> evil a)"
proof -
  have excludes: "\<forall>a. proper a \<longrightarrow> \<not> evil a"
    by (intro allI impI; rule evil_cannot_be_the_perfection_of_power[where full=full and deficient=defective and evil=evil]; use assms in blast)
  then show ?thesis using division by blast
qed

lemma reaching_a_thiefs_proximate_end_can_leave_the_rational_measure_unsatisfied:
  defines "reaches \<equiv> (\<lambda>s :: bool \<times> bool. fst s = True)" and "just \<equiv> (\<lambda>s :: bool \<times> bool. snd s = True)"
    and "good \<equiv> (\<lambda>s :: bool \<times> bool. fst s = True \<and> snd s = True)"
  shows "(reaches (True,False) \<and> \<not> good (True,False)) \<and>
    (good (True,True) \<and> \<not> (\<forall>s. reaches s \<longrightarrow> good s))"
  unfolding good_def reaches_def just_def by (auto dest: spec[where x="(True,False)"])

lemma the_good_command_can_aggravate_the_breach_while_sin_is_the_source_of_transgression:
  fixes sin law :: "'x" and occasion :: "'x \<Rightarrow> 'x \<Rightarrow> bool" and forbids causes aggravates upright :: "'x \<Rightarrow> bool"
  assumes taking: "occasion sin law" and command: "forbids law"
    and gravity: "\<forall>x. forbids x \<longrightarrow> aggravates x" and cause: "causes sin \<and> \<not> causes law" and good: "upright law"
  shows "(\<exists>x. upright x \<and> occasion sin x \<and> aggravates x \<and> \<not> causes x) \<and> sin \<noteq> law"
proof -
  have sourced: "(occasion sin law \<and> aggravates law \<and> \<not> causes law) \<and> sin \<noteq> law"
    by (rule sin_taking_occasion_from_a_prohibition_can_explain_increased_guilt_without_assigning_the_efficient_cause_of_sin_to_the_command[where sin=sin and command=law and takesOccasion=occasion and prohibits=forbids and efficientlyCauses=causes and aggravatesBreach=aggravates, OF taking command gravity cause])
  show ?thesis using sourced good by blast
qed

lemma adding_a_prohibition_can_aggravate_a_wrong_without_making_its_observance_a_wrong:
  defines "gravity \<equiv> (\<lambda>known disobeys::bool. if disobeys then (if known then 2 else 1) else (0::nat))"
  shows "gravity False True < gravity True True \<and> gravity True False = 0 \<and>
    \<not> (\<forall>choice. gravity False choice < gravity True choice)"
  unfolding gravity_def by (auto dest: spec[where x=False])

lemma the_drinkers_bodily_capacity_does_not_supply_the_rational_virtue_required_of_a_judge:
  fixes capable ordered humanVirtue judges clarity duty :: "'p \<Rightarrow> bool"
  assumes strength: "capable j" and disorder: "\<not> ordered j" and measure: "\<forall>p. humanVirtue p \<longrightarrow> ordered p"
    and office: "judges j" and needs: "\<forall>p. judges p \<longrightarrow> clarity p" and sobriety: "\<forall>p. clarity p \<longrightarrow> duty p"
  shows "duty j \<and> (capable j \<and> \<not> humanVirtue j) \<and> \<not> (\<forall>p. capable p \<longrightarrow> humanVirtue p)"
proof -
  have "duty j" by (rule an_office_requiring_clear_judgment_gives_a_distinct_reason_for_sobriety[where responsibleForJudgment=judges and needsClarity=clarity and particularReasonForSobriety=duty and officeholder=j, OF office needs sobriety])
  then show ?thesis using strength disorder measure by blast
qed

lemma the_same_bodily_infirmity_can_be_borne_with_or_without_firmness_of_mind:
  fixes weak strong :: "'p \<Rightarrow> bool"
  assumes frailty: "weak paul" and endures: "strong paul" and same: "weak other" and fails: "\<not> strong other"
  shows "\<not> (\<forall>p. weak p \<longrightarrow> \<not> strong p) \<and> \<not> (\<forall>p. weak p \<longrightarrow> strong p) \<and> paul \<noteq> other"
proof -
  have coexist: "\<not> (\<forall>p. weak p \<longrightarrow> \<not> strong p)"
    by (rule paul_can_describe_bodily_weakness_in_someone_who_endures_it_with_strength_of_mind[where weakInBody=weak and strongInMind=strong and sufferer=paul, OF frailty endures])
  then show ?thesis using endures same fails by blast
qed

lemma enduring_a_greater_difficulty_rules_out_capacities_still_open_after_the_lesser:
  fixes less greater strength :: nat
  assumes strict: "less < greater" and endures: "greater \<le> strength"
  shows "less \<le> strength \<and> \<not> strength = less \<and> (\<exists>c. less \<le> c \<and> \<not> greater \<le> c)"
proof -
  have candidate: "\<exists>c. less \<le> c \<and> \<not> greater \<le> c" using strict by (intro exI[of _ less]; simp)
  show ?thesis using candidate strict endures by arith
qed

lemma an_occasion_for_practising_endurance_need_not_by_itself_produce_increased_practice:
  fixes prior :: nat
  defines "count \<equiv> (\<lambda>level::nat. \<lambda>occasion responds::bool. if occasion \<and> responds then level + 1 else level)"
  shows "count prior True True > prior \<and> count prior True False = prior \<and> \<not> (\<forall>responds. count prior True responds > prior)"
  unfolding count_def by (auto dest: spec[where x=False])

end
