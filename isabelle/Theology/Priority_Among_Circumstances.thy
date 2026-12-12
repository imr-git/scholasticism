theory Priority_Among_Circumstances
  imports The_Seven_And_Eight_Circumstances Circumstances_In_Theological_Judgment
begin

lemma the_question_what_was_done_is_distinct_from_both_measures_of_the_act:
  "rhetorical_head Result = HWhat \<and> rhetorical_head WhereAt \<noteq> HWhat \<and>
   rhetorical_head WhenAt \<noteq> HWhat \<and> bearing_of Result = Effect"
proof -
  have heading: "rhetorical_head Result = HWhat"
    using every_rhetorical_heading_has_a_representative_and_only_the_patient_adds_a_case by blast
  have effect: "bearing_of Result = Effect" using effect_or_action[where c=Result] by blast
  have measures: "rhetorical_head WhereAt \<noteq> HWhat \<and> rhetorical_head WhenAt \<noteq> HWhat" by simp
  from heading effect measures show ?thesis by blast
qed

lemma an_end_outside_the_constituents_of_the_deed_can_still_specify_its_moral_character:
  fixes why :: "'condition"
    and endGood :: "'good"
    and bearsOn :: "'condition \<Rightarrow> 'good \<Rightarrow> bool"
    and movesWill :: "'good \<Rightarrow> bool"
    and specifies constituent :: "'condition \<Rightarrow> bool"
  assumes finality: "bearsOn why endGood"
    and motive: "movesWill endGood"
    and humanAct: "(\<forall> c g. bearsOn c g \<longrightarrow> movesWill g \<longrightarrow> specifies c)"
    and external: "\<not> constituent why"
  shows "specifies why \<and> \<not> constituent why \<and> \<not> ((\<forall> c. specifies c \<longrightarrow> constituent c))"
proof -
  have spec: "specifies why" by (rule priority_of_the_final_circumstance[where why=why and endGood=endGood and bearsOn=bearsOn and movesWill=movesWill and specifiesHuman=specifies, OF finality motive humanAct])
  with external show ?thesis by blast
qed

lemma the_order_of_the_remaining_circumstances_is_relative_to_the_two_principal_considerations:
  fixes why what nearer farther :: "'condition"
    and prior closer :: "'condition \<Rightarrow> 'condition \<Rightarrow> bool"
  assumes firstRank: "prior why what"
    and secondRank: "prior what nearer"
    and compared: "closer nearer farther"
    and relevance: "(\<forall> c d. closer c d \<longrightarrow> prior c d)"
    and orderTrans: "(\<forall> a b c. prior a b \<longrightarrow> prior b c \<longrightarrow> prior a c)"
    and orderIrrefl: "(\<forall> c. \<not> prior c c)"
  shows "prior why farther \<and> prior what farther \<and> prior nearer farther \<and> why \<noteq> farther"
proof -
  have rest: "prior nearer farther" using relevance compared by blast
  have second: "prior what farther" using orderTrans secondRank rest by blast
  have first: "prior why farther" using orderTrans firstRank second by blast
  have separate: "why \<noteq> farther" using first orderIrrefl by auto
  from first second rest separate show ?thesis by blast
qed

lemma one_agent_and_one_manner_can_accompany_different_intended_ends:
  fixes x y :: "'act"
    and agent :: "'act \<Rightarrow> 'person"
    and manner :: "'act \<Rightarrow> 'mode"
    and object endOf :: "'act \<Rightarrow> 'good"
    and material formal :: "'good \<Rightarrow> 'species"
  assumes samePerson: "agent x = agent y"
    and sameManner: "manner x = manner y"
    and sameObject: "object x = object y"
    and differentEnds: "formal (endOf x) \<noteq> formal (endOf y)"
  shows "material (object x) = material (object y) \<and> \<not> ((\<forall> a b. agent a = agent b \<longrightarrow> manner a = manner b \<longrightarrow> formal (endOf a) = formal (endOf b)))"
proof -
  have both: "material (object x) = material (object y) \<and> formal (endOf x) \<noteq> formal (endOf y)"
    by (rule inner_and_outer_specification[where x=x and y=y and object=object and endOf=endOf and material=material and formal=formal, OF sameObject differentEnds])
  then show ?thesis using samePerson sameManner by blast
qed

end
