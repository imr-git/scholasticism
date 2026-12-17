theory Augustines_Definition_Of_The_Final_Good_And_Aquinas_Account_Of_Desire
  imports Attainment_Of_The_End
begin

lemma an_order_of_goods_worth_seeking_does_not_by_itself_correct_a_mistaken_identification_of_fulfilment:
  fixes p :: "'p" and highest :: "'g" and chosen :: "'p \<Rightarrow> 'g"
    and takesAsComplete :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and fulfils eligible :: "'g \<Rightarrow> bool"
    and oughtToSeekFor :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes definitionOfEnd: "\<forall>g. eligible g \<longrightarrow> g \<noteq> highest \<longrightarrow> oughtToSeekFor g highest"
    and eligibleGood: "eligible (chosen p)" and pursuit: "takesAsComplete p (chosen p)"
    and real: "fulfils highest" and mistake: "\<not> fulfils (chosen p)"
  shows "oughtToSeekFor (chosen p) highest \<and> (\<exists>g. takesAsComplete p g) \<and>
    \<not> (\<forall>g. takesAsComplete p g \<longrightarrow> fulfils g)"
proof -
  have limits: "(\<exists>g. takesAsComplete p g) \<and> chosen p \<noteq> highest \<and> \<not> fulfils (chosen p)"
    by (rule an_erroneous_choice_can_preserve_the_aim_at_fulfilment[where p=p and real_good=highest and chosen=chosen and takes_as_complete=takesAsComplete and fulfils=fulfils, OF pursuit real mistake])
  from limits definitionOfEnd eligibleGood pursuit show ?thesis by blast
qed

end
