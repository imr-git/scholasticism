theory The_Blind_Horse_And_The_Prudent_Dove
  imports Moral_Virtue_Division Moral_Habit_Causes
begin

lemma the_end_and_means_of_choice_require_prudence_and_understanding_without_requiring_every_art:
  fixes moral chooses dueEnd fitMeans prudent understands learnedArt :: "'a \<Rightarrow> bool"
  assumes formed: "moral person" and election: "\<forall>a. moral a \<longrightarrow> chooses a"
    and parts: "\<forall>a. chooses a \<longrightarrow> dueEnd a \<and> fitMeans a" and direction: "\<forall>a. fitMeans a \<longrightarrow> prudent a"
    and principles: "\<forall>a. prudent a \<longrightarrow> understands a" and ordinary: "\<not> learnedArt person"
  shows "(dueEnd person \<and> fitMeans person) \<and> (prudent person \<and> understands person) \<and> \<not> (\<forall>a. moral a \<longrightarrow> learnedArt a)"
proof -
  have means: "\<forall>a. chooses a \<longrightarrow> fitMeans a" using parts by blast
  have needs: "prudent person \<and> understands person"
    by (rule good_choice_requires_prudence_and_first_principles[where moral=moral and choosesWell=chooses and judgesMeans=fitMeans and prudent=prudent and graspsPrinciples=understands and agent=person, OF formed election means direction principles])
  show ?thesis using parts formed election needs ordinary by auto
qed

lemma being_ordered_from_without_does_not_show_that_the_agent_can_choose_well_without_reason:
  fixes ordered chooses moral inward :: "'s \<Rightarrow> bool"
  assumes natural: "ordered stone \<and> \<not> chooses stone" and virtue: "moral person"
    and elective: "\<forall>s. moral s \<longrightarrow> chooses s" and rational: "\<forall>s. moral s \<longrightarrow> inward s"
  shows "(ordered stone \<and> \<not> moral stone) \<and> (chooses person \<and> inward person) \<and> \<not> (\<forall>s. ordered s \<longrightarrow> moral s)"
  using assms by auto

lemma the_prudent_and_simple_agent_is_a_counterexample_to_the_need_for_universal_cleverness:
  fixes judges :: "'a \<Rightarrow> 'f \<Rightarrow> bool" and prudent crafty :: "'a \<Rightarrow> bool"
  assumes necessary: "prudent person" and simple_agent: "\<not> crafty person" and in_action: "judges person deed"
    and untrained: "\<not> judges person trade"
  shows "(prudent person \<and> \<not> crafty person) \<and> deed \<noteq> trade \<and> \<not> (\<forall>a. prudent a \<longrightarrow> (\<forall>f. judges a f))"
  using assms by auto

lemma a_stronger_natural_impulse_need_not_improve_an_unseeing_course:
  fixes apt begins needsPractice complete :: "'p \<Rightarrow> bool"
  assumes present: "apt learner" and start: "\<forall>p. apt p \<longrightarrow> begins p" and lacks: "needsPractice learner"
    and formed: "\<forall>p. complete p \<longrightarrow> \<not> needsPractice p"
  shows "(begins learner \<and> \<not> complete learner) \<and>
    (\<exists>harm::nat \<Rightarrow> nat. harm 1 < harm 2 \<and> \<not> (\<forall>s t. s < t \<longrightarrow> harm t \<le> harm s))"
proof -
  have beginning: "begins learner \<and> \<not> complete learner" by (rule natural_beginning_and_acquired_completion[where naturalAptitude=apt and beginning=begins and needsExercise=needsPractice and complete=complete and p=learner, OF present start lacks formed])
  have counter: "\<exists>harm::nat \<Rightarrow> nat. harm 1 < harm 2 \<and> \<not> (\<forall>s t. s < t \<longrightarrow> harm t \<le> harm s)"
  proof (rule exI[of _ id])
    show "id (1::nat) < id 2 \<and> \<not> (\<forall>s t::nat. s < t \<longrightarrow> id t \<le> id s)" by auto
  qed
  show ?thesis by (rule conjI[OF beginning counter])
qed

end
