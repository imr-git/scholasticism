theory The_Three_Interior_Powers_And_The_Command_Of_Exterior_Acts_Disputed
  imports Wholehearted_Love_And_Its_Fulfillment_Disputed Lombard_Two_Commands_And_Neighbor_Arguments
begin

lemma the_gloss_on_the_three_interior_powers_and_the_obedience_of_exterior_acts_have_distinct_scopes:
  fixes intellect will memory :: "'faculty"
    and power :: "'inner \<Rightarrow> 'faculty" and inward :: "'inner \<Rightarrow> bool"
    and executes :: "'outer \<Rightarrow> 'inner" and outward :: "'outer \<Rightarrow> bool"
  assumes ranger: "\<forall>i. power i = intellect \<or> power i = will \<or> power i = memory"
    and knowing: "\<forall>i. power i = intellect \<longrightarrow> inward i"
    and willing: "\<forall>i. power i = will \<longrightarrow> inward i"
    and recalling: "\<forall>i. power i = memory \<longrightarrow> inward i"
    and obedience: "\<forall>e. inward (executes e) \<longrightarrow> outward e"
  shows "(\<forall>i. inward i) \<and> (\<forall>e. outward e)"
proof -
  have joint: "(\<forall>i. inward i) \<and> \<not>(\<exists>i. \<not>inward i)"
    by (rule referring_the_whole_intellect_will_and_memory_to_god_leaves_no_act_of_these_powers_outside_the_command[where intellect=intellect and will=will and memory=memory and power=power and refersToGod=inward, OF ranger knowing willing recalling])
  from joint obedience show ?thesis by blast
qed

end
