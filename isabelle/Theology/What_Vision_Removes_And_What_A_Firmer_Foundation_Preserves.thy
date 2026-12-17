theory What_Vision_Removes_And_What_A_Firmer_Foundation_Preserves
  imports Moral_Virtues_In_Glory Aquinas_AngelicKnowledge
begin

lemma an_order_of_objects_does_not_transfer_compatibility_with_vision:
  "\<exists>(nobility :: bool \<Rightarrow> nat) (compatible :: bool \<Rightarrow> bool).
    nobility False < nobility True \<and> compatible False \<and> \<not> compatible True \<and>
    \<not> (\<forall>x y. nobility x < nobility y \<longrightarrow> compatible x \<longrightarrow> compatible y)"
  by (rule exI[where x="\<lambda>f. if f then (2::nat) else 1"], rule exI[where x="\<lambda>x. \<not> x"], simp add: all_bool_eq ex_bool_eq)

lemma a_foundation_in_knowledge_can_survive_the_cessation_of_unseen_assent:
  fixes faith sees knows supported :: "'s \<Rightarrow> bool"
  assumes "faith way" "sees glory" "\<And>s. faith s \<Longrightarrow> \<not> sees s" "\<And>s. faith s \<Longrightarrow> knows s"
    "\<And>s. sees s \<Longrightarrow> knows s" "\<And>s. knows s \<Longrightarrow> supported s"
  shows "(supported way \<and> supported glory) \<and> \<not> faith glory"
  using assms by blast

lemma removal_of_an_essential_privation_and_waking_from_sleep_have_different_consequences:
  assumes "\<And>s. kind s \<Longrightarrow> lacks s" "\<not> lacks later" "human earlier \<and> \<not> usesReason earlier"
    "human later \<and> usesReason later"
  shows "\<not> kind later \<and> (human earlier \<and> human later) \<and> \<not> (\<forall>s. human s \<longrightarrow> usesReason s)"
  using assms by blast

lemma morning_and_evening_can_concern_one_creature_under_distinct_respects:
  assumes source: "origin creature inWord" and realized: "realization creature createdNature"
    and first: "\<forall>a obj. origin a obj \<longrightarrow> morning a obj" and second: "\<forall>a obj. realization a obj \<longrightarrow> evening a obj"
    and different: "inWord \<noteq> createdNature"
  shows "\<exists>a b. a \<noteq> b \<and> morning creature a \<and> evening creature b"
proof -
  have both: "morning creature inWord \<and> evening creature createdNature"
    by (rule morning_and_evening_knowledge_of_one_creature[where x=creature and exemplar=inWord and ownNature=createdNature and originates=origin and terminates=realization and morning=morning and evening=evening, OF source realized first second])
  from both different show ?thesis by blast
qed

lemma two_arguments_for_a_single_conclusion_need_not_be_one_and_the_same_ground:
  "\<exists>(supports :: bool \<Rightarrow> unit \<Rightarrow> bool) (conclusive :: bool \<Rightarrow> bool).
    (supports False () \<and> \<not> conclusive False) \<and> (supports True () \<and> conclusive True) \<and>
    \<not> (\<forall>a b c. supports a c \<longrightarrow> supports b c \<longrightarrow> a = b)"
  by (rule exI[where x="\<lambda>a c. True"], rule exI[where x="\<lambda>a. a"], simp add: all_bool_eq ex_bool_eq)

lemma firm_assent_without_vision_cannot_be_the_beatified_subjects_vision:
  assumes glory: "enjoys p g" and vision: "\<forall>a obj. enjoys a obj \<longrightarrow> sees a obj"
    and unseen: "\<forall>a obj. faith a obj \<longrightarrow> \<not> sees a obj" and steadfast: "\<And>a obj. faith a obj \<Longrightarrow> firm a obj"
    and hesitates: "\<And>a obj. opinion a obj \<Longrightarrow> \<not> firm a obj"
  shows "(sees p g \<and> \<not> faith p g) \<and> (\<forall>a obj. faith a obj \<longrightarrow> \<not> opinion a obj)"
proof -
  have excluded: "\<not> faith p g" by (rule faith_and_vision_exclude_each_other_for_the_same_object[where faith=faith and vision=sees and beatified=enjoys and a=p and g=g, OF glory vision unseen])
  from excluded glory vision steadfast hesitates show ?thesis by blast
qed

end
