theory The_Fruit_Of_The_Earlier_Baptism
  imports Aquinas_TertiaBaptismalReception Lombard_Baptismal_Form_And_Reception_Arguments
begin

lemma augustines_original_baptism_can_begin_to_profit_the_recipient_at_a_distinct_time:
  fixes first later :: "'stage"
    and baptism :: "'rite"
    and held fruit :: "'stage \<Rightarrow> 'rite \<Rightarrow> bool"
    and insincere sincere repeated :: "'stage \<Rightarrow> bool"
  assumes received: "held first baptism"
    and retained: "held later baptism"
    and feigning: "insincere first"
    and barrier: "(\<forall> t. insincere t \<longrightarrow> \<not> fruit t baptism)"
    and conversion: "sincere later"
    and goodFaith: "(\<forall> t. held t baptism \<longrightarrow> sincere t \<longrightarrow> fruit t baptism)"
    and oneRite: "(\<forall> t. held t baptism \<longrightarrow> \<not> repeated t)"
  shows "(first \<noteq> later \<and> \<not> repeated later) \<and> \<not> ((\<forall> t. held t baptism \<longrightarrow> fruit t baptism)) \<and> fruit later baptism"
proof -
  have stages: "(held first baptism \<and> \<not> fruit first baptism) \<and> (held later baptism \<and> fruit later baptism \<and> \<not> repeated later) \<and> first \<noteq> later" by (rule when_sincerity_removes_the_impediment_the_same_baptism_can_bear_its_fruit_without_repetition[where reception=first and conversion=later and firstRite=baptism and held=held and feigns=insincere and sincere=sincere and bearsFruit=fruit and repeated=repeated, OF received retained feigning barrier conversion goodFaith oneRite])
  then show ?thesis by blast
qed

lemma absence_of_charity_in_a_recipient_does_not_make_the_sacrament_a_dead_human_work:
  fixes rite humanChoice :: "'work"
    and divineWork deadHumanWork :: "'work \<Rightarrow> bool"
  assumes divine: "divineWork rite"
    and disordered: "deadHumanWork humanChoice"
    and distinction: "(\<forall> w. divineWork w \<longrightarrow> \<not> deadHumanWork w)"
  shows "\<not> deadHumanWork rite \<and> rite \<noteq> humanChoice"
using assms by blast

lemma repentance_can_remove_the_impediment_to_an_already_retained_baptismal_character:
  fixes first later :: "'stage"
    and mark impediment effect :: "'stage \<Rightarrow> bool"
  assumes initialMark: "mark first"
    and barrier: "impediment first"
    and blocked: "(\<forall> s. impediment s \<longrightarrow> \<not> effect s)"
    and retained: "mark later"
    and penance: "\<not> impediment later"
    and causal: "(\<forall> s. mark s \<longrightarrow> \<not> impediment s \<longrightarrow> effect s)"
  shows "(mark first \<and> \<not> effect first) \<and> (mark later \<and> effect later) \<and> first \<noteq> later"
proof -
  have yes: "effect later" by (rule a_persistent_character_allows_the_effect_to_follow_when_an_obstacle_ceases[where subject=later and retainsCharacter=mark and obstacle=impediment and receivesEffect=effect, OF retained penance causal])
  show ?thesis using initialMark barrier blocked retained yes by metis
qed

lemma the_baptismal_cutoff_in_augustines_list_includes_the_instant_of_reception:
  fixes reception :: nat
  shows "(\<forall>t. t < reception \<longrightarrow> t \<le> reception) \<and> reception \<le> reception \<and> \<not> Suc reception \<le> reception"
  by simp

lemma a_later_fault_can_be_remitted_by_penance_outside_the_scope_of_the_prior_baptism:
  fixes laterFault :: "'fault"
    and subsequent remittedByPenance remittedByBaptism :: "'fault \<Rightarrow> bool"
  assumes late: "subsequent laterFault"
    and restored: "remittedByPenance laterFault"
    and cutoff: "(\<forall> f. subsequent f \<longrightarrow> \<not> remittedByBaptism f)"
  shows "remittedByPenance laterFault \<and> \<not> remittedByBaptism laterFault \<and> \<not> ((\<forall> f. remittedByPenance f \<longrightarrow> remittedByBaptism f))"
using assms by blast

end
