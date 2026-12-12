theory The_Ploughman_And_The_Delayed_Harvest
  imports Moral_Hope Moral_Delight_Effects The_Psalm_Of_Remembrance_And_Hope_Deferred
begin

lemma attentiveness_and_perseverance_can_help_the_work_even_if_the_outcome_fails:
  fixes hopes arduous attainable attends persists succeeds :: "'a \<Rightarrow> bool"
  assumes hoped: "hopes act" and obj: "\<forall>a. hopes a \<longrightarrow> arduous a \<and> attainable a"
    and attention: "\<forall>a. arduous a \<longrightarrow> attends a" and effort: "\<forall>a. attainable a \<longrightarrow> persists a" and loss: "\<not> succeeds act"
  shows "(attends act \<and> persists act) \<and> \<not> (\<forall>a. attends a \<and> persists a \<longrightarrow> succeeds a)"
  using hope_supports_attentive_effort[OF obj attention effort hoped] loss by blast

lemma pleasure_in_the_work_can_transmit_the_effect_of_hope_to_diligent_performance:
  fixes hopes enjoys attends diligent :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
  assumes hope: "hopes p task" and joy: "\<forall>s a. hopes s a \<longrightarrow> enjoys s a"
    and attention: "\<forall>s a. enjoys s a \<longrightarrow> attends s a" and industry: "\<forall>s a. attends s a \<longrightarrow> diligent s a"
  shows "enjoys p task \<and> attends p task \<and> diligent p task"
proof -
  have glad: "enjoys p task" using hope joy by blast
  show ?thesis using delight_indirectly_perfects_operation[OF glad attention industry] glad attention by blast
qed

lemma safety_from_a_particular_harm_can_coexist_with_effort_for_a_difficult_good:
  fixes secure difficult attends neglects :: "'a \<Rightarrow> bool"
  assumes "secure careful \<and> secure careless" "difficult careful" "\<not> difficult careless"
    "\<And>a. difficult a \<Longrightarrow> attends a" "\<And>a. attends a \<Longrightarrow> \<not> neglects a" "neglects careless"
  shows "(secure careful \<and> \<not> neglects careful) \<and> (secure careless \<and> \<not> difficult careless \<and> neglects careless) \<and>
    \<not> (\<forall>a. secure a \<longrightarrow> neglects a)"
  using assms by blast

lemma sorrow_at_delay_leaves_room_for_pleasure_in_the_prospect_and_its_effect_on_work:
  fixes expected delayed held glad grieves diligent :: "'g \<Rightarrow> bool"
  assumes prospect: "expected g" and waiting: "delayed g" and absent: "\<not> held g"
    and joy: "\<forall>x. expected x \<longrightarrow> glad x" and sorrow: "\<forall>x. delayed x \<longrightarrow> \<not> held x \<longrightarrow> grieves x"
    and work: "\<forall>x. glad x \<longrightarrow> diligent x"
  shows "(glad g \<and> grieves g \<and> diligent g) \<and> \<not> (\<forall>x. grieves x \<longrightarrow> \<not> diligent x)"
proof -
  have j: "\<And>x. expected x \<Longrightarrow> glad x" using joy by blast
  have s: "\<And>x. delayed x \<Longrightarrow> \<not> held x \<Longrightarrow> grieves x" using sorrow by blast
  show ?thesis using hope_can_gladden_through_an_estimate_and_afflict_through_delay_in_the_same_person[where g=g and goodExpected=expected and waiting=delayed and held=held and glad=glad and grieves=grieves, OF prospect waiting absent j s] work by blast
qed

lemma despair_about_one_end_and_hope_about_another_can_explain_two_different_acts:
  fixes hopes despairs pursues :: "'g \<Rightarrow> bool" and first second :: "'g"
  assumes "despairs first" "hopes second" "\<And>g. despairs g \<Longrightarrow> \<not> pursues g" "\<And>g. hopes g \<Longrightarrow> pursues g"
  shows "(despairs first \<and> \<not> pursues first) \<and> (hopes second \<and> pursues second) \<and>
    first \<noteq> second \<and> \<not> (\<forall>g. despairs g \<longrightarrow> pursues g)"
  using assms by blast

lemma a_workers_warrant_to_hope_for_a_share_is_distinct_from_present_receipt:
  fixes labors warranted received :: "'p \<Rightarrow> bool"
  assumes "labors ploughman" "labors thresher" "\<And>p. labors p \<Longrightarrow> warranted p" "\<not> received ploughman"
  shows "(warranted ploughman \<and> warranted thresher) \<and> \<not> (\<forall>p. warranted p \<longrightarrow> received p)"
  using assms by blast

end
