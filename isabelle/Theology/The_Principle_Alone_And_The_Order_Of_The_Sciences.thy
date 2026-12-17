theory The_Principle_Alone_And_The_Order_Of_The_Sciences
  imports Moral_Intellectual_Virtues Willing_The_Good_And_Its_Means
begin

datatype 'f access_mode = Immediate | InField 'f | Highest
datatype 'f speculative_habit = Understanding | Science 'f | Wisdom
fun perfects :: "'f access_mode \<Rightarrow> 'f speculative_habit" where
  "perfects Immediate = Understanding" | "perfects (InField f) = Science f" | "perfects Highest = Wisdom"

lemma many_sciences_can_be_distinguished_by_field_while_the_highest_resolution_has_one_office:
  fixes left right :: "'f"
  assumes different: "left \<noteq> right"
  shows "perfects (InField left) \<noteq> perfects (InField right) \<and>
    (\<forall>a::'f access_mode. perfects a = Wisdom \<longleftrightarrow> a = Highest) \<and>
    (\<forall>a::'f access_mode. perfects a = Understanding \<longleftrightarrow> a = Immediate)"
proof -
  have w: "\<forall>a::'f access_mode. perfects a = Wisdom \<longleftrightarrow> a = Highest" by (intro allI; rename_tac a; case_tac a; simp)
  have u: "\<forall>a::'f access_mode. perfects a = Understanding \<longleftrightarrow> a = Immediate" by (intro allI; rename_tac a; case_tac a; simp)
  show ?thesis using w u different by simp
qed

lemma a_demonstrative_science_of_first_causes_can_judge_what_a_special_science_presupposes:
  fixes highest resolves judgesAll demonstrates :: "'h \<Rightarrow> bool"
  assumes first: "highest wisdom" and order: "\<forall>h. highest h \<longrightarrow> resolves h" and judges: "\<forall>h. resolves h \<longrightarrow> judgesAll h"
    and common: "demonstrates wisdom \<and> demonstrates localStudy" and limited: "\<not> judgesAll localStudy"
  shows "(demonstrates wisdom \<and> judgesAll wisdom) \<and> wisdom \<noteq> localStudy \<and> \<not> (\<forall>h. demonstrates h \<longrightarrow> judgesAll h)"
proof -
  have scope: "judgesAll wisdom"
    by (rule wisdom_judges_by_highest_causes[where knowsHighest=highest and resolves=resolves and judgesUniversally=judgesAll and wisdom=wisdom, OF first order judges])
  then show ?thesis using common limited by blast
qed

lemma a_ground_grasped_on_its_own_can_be_the_same_ground_used_with_a_conclusion_in_science:
  fixes grasps :: "'a \<Rightarrow> 'o \<Rightarrow> bool" and because :: "'a \<Rightarrow> 'o \<Rightarrow> 'o \<Rightarrow> bool"
  assumes known: "grasps simple principle" and stillOpen: "\<not> grasps simple result"
    and inference: "because proofAct result principle" and criterion: "\<forall>a x y. because a x y \<longrightarrow> grasps a x \<and> grasps a y"
  shows "(grasps simple principle \<and> \<not> grasps simple result) \<and> (grasps proofAct principle \<and> grasps proofAct result) \<and>
    simple \<noteq> proofAct \<and> \<not> (\<forall>a. grasps a principle \<longrightarrow> grasps a result)"
proof -
  have order: "principle \<noteq> result \<and> simple \<noteq> proofAct \<and> grasps proofAct principle \<and> grasps proofAct result \<and> \<not> (\<forall>a. grasps a principle \<longrightarrow> grasps a result)"
    by (rule an_assent_to_a_conclusion_can_include_its_principle_although_the_principle_can_be_grasped_alone[where simple=simple and demonstrative=proofAct and principle=principle and conclusion=result and grasps=grasps and because=because, OF known stillOpen inference criterion])
  then show ?thesis using known stillOpen by blast
qed

lemma joint_vision_of_color_and_light_does_not_force_joint_attention_to_a_principle_and_its_conclusion:
  fixes seesColor seesLight graspsGround seesResult :: "'a \<Rightarrow> bool"
  assumes color: "seesColor lit" and illumination: "\<forall>a. seesColor a \<longrightarrow> seesLight a"
    and ground: "graspsGround alone" and noResult: "\<not> seesResult alone"
  shows "(seesColor lit \<and> seesLight lit) \<and> \<not> (\<forall>a. graspsGround a \<longrightarrow> seesResult a)"
  using color illumination ground noResult by blast

lemma a_cause_can_be_learned_later_than_its_effect_although_it_is_prior_in_explanation:
  fixes learn explain :: "'o \<Rightarrow> nat"
  assumes later: "learn effect < learn cause" and prior: "explain cause < explain effect"
  shows "cause \<noteq> effect \<and> \<not> (\<forall>x y. learn x < learn y \<longrightarrow> explain x < explain y)"
  using later prior by (metis less_asym)

lemma the_same_valid_syllogistic_step_can_carry_a_true_or_a_false_dialectical_premise:
  fixes admits premiseTrue conclusionTrue :: "bool \<Rightarrow> bool"
  defines admitted: "admits \<equiv> (\<lambda>x. True)" and premise: "premiseTrue \<equiv> (\<lambda>x. x = True)"
    and conclusion: "conclusionTrue \<equiv> (\<lambda>x. x = True)"
  shows "(\<forall>x. premiseTrue x \<longrightarrow> conclusionTrue x) \<and>
    (admits True \<and> premiseTrue True \<and> conclusionTrue True) \<and>
    (admits False \<and> \<not> premiseTrue False \<and> \<not> conclusionTrue False) \<and>
    \<not> (\<forall>x. admits x \<longrightarrow> conclusionTrue x)"
proof -
  have example: "admits False \<and> \<not> conclusionTrue False" unfolding admitted conclusion by simp
  hence counter: "\<not> (\<forall>x. admits x \<longrightarrow> conclusionTrue x)" by blast
  show ?thesis using counter unfolding admitted premise conclusion by simp
qed

end
