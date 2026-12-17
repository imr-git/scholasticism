theory The_New_Predicate_And_The_Unchanged_Subject
  imports Concrete_Predication Aquinas_TheColumnAndTheNewRelation
begin

lemma a_beginning_of_humanity_can_accompany_either_a_new_subject_or_an_eternal_subject:
  fixes human existsAt :: "'p \<Rightarrow> bool \<Rightarrow> bool"
  assumes birth: "begins_between (human child) \<and> begins_between (existsAt child)"
    and eternal: "\<And>t. existsAt word t" and prior: "\<not> human word False" and now: "human word True"
  shows "(begins_between (human child) \<and> begins_between (existsAt child)) \<and>
    (begins_between (human word) \<and> \<not> begins_between (existsAt word)) \<and> child \<noteq> word"
proof -
  have assumption: "begins_between (human word) \<and> \<not> begins_between (existsAt word)"
    by (rule becoming_human_presupposes_no_beginning_of_the_subject[where exists_at="existsAt word" and human="human word", OF eternal prior now])
  from birth assumption show ?thesis by auto
qed

lemma the_other_partys_motion_can_make_a_person_newly_on_the_right_while_he_stays_still:
  fixes otherNowOnLeft onRight :: "bool \<Rightarrow> bool" and ownState :: "bool \<Rightarrow> bool"
  assumes before: "\<not> otherNowOnLeft False" and after: "otherNowOnLeft True"
    and rel: "\<forall>t. onRight t \<longleftrightarrow> otherNowOnLeft t" and still: "ownState False = ownState True"
  shows "begins_between onRight \<and> ownState False = ownState True \<and>
    \<not> (begins_between onRight \<longrightarrow> ownState False \<noteq> ownState True)"
proof -
  have result: "(\<not> onRight False \<and> onRight True \<and> ownState False = ownState True) \<and> False \<noteq> True"
    by (rule the_animal_changes_the_columns_right_hand_designation_without_a_change_in_the_column
      [where earlier=False and later=True and subjectExists=otherNowOnLeft and titleApplies=onRight
       and divineState=ownState, OF before after rel still])
  then show ?thesis by (simp add: begins_between_def)
qed

lemma two_designations_true_of_the_same_son_now_need_not_have_begun_together:
  fixes isSon subsistsHumanly :: "bool \<Rightarrow> bool"
  assumes "\<And>t. isSon t" "\<not> subsistsHumanly False" "subsistsHumanly True"
  shows "(isSon True \<and> subsistsHumanly True) \<and> begins_between (\<lambda>t. isSon t \<and> subsistsHumanly t) \<and> \<not> begins_between isSon"
  using assms by (simp add: begins_between_def)

lemma the_reading_of_flesh_as_humanity_carries_the_johannine_becoming_to_the_human_predicate:
  fixes flesh human :: "bool \<Rightarrow> bool"
  assumes "begins_between flesh" "\<And>t. flesh t \<longleftrightarrow> human t"
  shows "begins_between human \<and> \<not> (\<forall>t. human t)"
  using assms unfolding begins_between_def by blast

end
