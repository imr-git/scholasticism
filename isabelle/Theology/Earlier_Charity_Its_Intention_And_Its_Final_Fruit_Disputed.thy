theory Earlier_Charity_Its_Intention_And_Its_Final_Fruit_Disputed
  imports Stages_And_Loss_Of_Charity_Disputed Lombard_Perseverance_And_Divine_Love_Arguments
begin

lemma a_case_of_charity_lost_by_changed_choice_can_lack_final_fruit_without_an_initial_plan_to_cease:
  fixes disciple :: "'person"
    and justThen hadCharity perseveres finallyGood attainedBeatitude :: "'person \<Rightarrow> bool"
    and intendedContinuance intendedCessation laterChoseAgainst laterCeased :: "'person \<Rightarrow> bool"
  assumes earlierJustice: "justThen disciple"
    and possession: "\<forall>p. justThen p \<longrightarrow> hadCharity p"
    and endState: "\<not> finallyGood disciple"
    and completion: "\<forall>p. perseveres p \<longrightarrow> finallyGood p"
    and fruit: "\<forall>p. attainedBeatitude p \<longrightarrow> finallyGood p"
    and charitysPurpose: "\<forall>p. hadCharity p \<longrightarrow> intendedContinuance p"
    and contraryIntentions: "\<forall>p. intendedContinuance p \<longrightarrow> \<not> intendedCessation p"
    and changedChoice: "laterChoseAgainst disciple"
    and effectOfChange: "\<forall>p. laterChoseAgainst p \<longrightarrow> laterCeased p"
  shows "((hadCharity disciple \<and> \<not> attainedBeatitude disciple) \<and>
      laterCeased disciple \<and> \<not> intendedCessation disciple) \<and>
    \<not> (\<forall>p. laterCeased p \<longrightarrow> intendedCessation p)"
proof -
  have earlier: "(hadCharity disciple \<and> \<not> attainedBeatitude disciple) \<and>
    \<not> (\<forall>p. hadCharity p \<longrightarrow> attainedBeatitude p) \<and> \<not> (\<forall>p. hadCharity p \<longrightarrow> perseveres p)"
    by (rule once_possessed_charity_can_be_real_without_bringing_its_possessor_to_beatitude[where disciple=disciple and justNow=justThen and hasCharity=hadCharity and perseveres=perseveres and finallyGood=finallyGood and broughtToBeatitude=attainedBeatitude, OF earlierJustice possession endState completion fruit])
  have original: "intendedContinuance disciple" using earlier charitysPurpose by blast
  have loss: "laterCeased disciple" using changedChoice effectOfChange by blast
  show ?thesis
  proof
    show "(hadCharity disciple \<and> \<not> attainedBeatitude disciple) \<and> laterCeased disciple \<and> \<not> intendedCessation disciple"
      using earlier loss original contraryIntentions by blast
    show "\<not> (\<forall>p. laterCeased p \<longrightarrow> intendedCessation p)"
      by (rule a_later_failure_can_contradict_an_original_intention_without_being_part_of_that_original_intention[where person=disciple and intendedToContinue=intendedContinuance and laterCeased=laterCeased and intendedToCease=intendedCessation, OF original contraryIntentions loss])
  qed
qed
end
