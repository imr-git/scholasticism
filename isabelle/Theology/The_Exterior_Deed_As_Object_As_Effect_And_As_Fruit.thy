theory The_Exterior_Deed_As_Object_As_Effect_And_As_Fruit
  imports Lombard_Object_Motive_And_Voluntariness_Arguments Moral_Exterior
begin

lemma the_alms_considered_the_choice_and_the_gift_delivered_have_a_three_stage_order:
  fixes conceived choice completed :: "'stage"
    and before :: "'stage \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes presented: "before conceived choice"
    and performed: "before choice completed"
    and strict: "(\<forall> x y. before x y \<longrightarrow> \<not> before y x)"
    and transitive: "(\<forall> x y z. before x y \<longrightarrow> before y z \<longrightarrow> before x z)"
  shows "(before conceived choice \<and> before choice completed \<and> conceived \<noteq> completed) \<and> before conceived completed \<and> \<not> before completed choice"
proof -
  have h: "before conceived choice \<and> before choice completed \<and> conceived \<noteq> completed" by (rule apprehended_deed_and_executed_deed[where prior=before and judged=conceived and chosen=choice and executed=completed, OF presented performed strict])
  show ?thesis using h transitive strict by blast
qed

lemma what_comes_first_in_intention_can_come_last_in_execution:
  fixes goal means :: "'object"
    and inIntention inExecution :: "'object \<Rightarrow> 'object \<Rightarrow> bool"
  assumes purpose: "inintention goal means"
    and completion: "inExecution means goal"
    and strict: "(\<forall> x y. inExecution x y \<longrightarrow> \<not> inExecution y x)"
  shows "(inintention goal means \<and> inExecution means goal) \<and> \<not> ((\<forall> a b. inintention a b \<longrightarrow> inExecution a b))"
using assms by blast

lemma the_form_as_present_in_the_agent_can_precede_the_work_that_receives_it:
  fixes material received agentForm work :: "'stage"
    and precedes :: "'stage \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes generation: "precedes material received"
    and agency: "precedes agentForm work"
    and asym: "(\<forall> x y. precedes x y \<longrightarrow> \<not> precedes y x)"
  shows "(precedes material received \<and> precedes agentForm work) \<and> \<not> precedes work agentForm"
using assms by blast

lemma augustines_claim_about_living_rightly_allows_the_need_of_grace_in_the_will:
  fixes agent :: "'person"
    and livesRightly willsRightly aided :: "'person \<Rightarrow> bool"
  assumes life: "livesRightly agent"
    and byWill: "(\<forall> a. livesRightly a \<longrightarrow> willsRightly a)"
    and liberation: "(\<forall> a. livesRightly a \<longrightarrow> aided a)"
  shows "(willsRightly agent \<and> aided agent) \<and> \<not> ((\<exists> a. livesRightly a \<and> \<not> aided a))"
using assms by blast

lemma the_good_tree_in_the_gloss_includes_the_goodness_of_the_deed_chosen:
  fixes unsuitable :: "'choice"
    and goodAim fitting goodTree goodFruit :: "'choice \<Rightarrow> bool"
  assumes aim: "goodAim unsuitable"
    and fault: "\<not> fitting unsuitable"
    and whole: "(\<forall> a. goodTree a \<longleftrightarrow> fitting a \<and> goodAim a)"
    and outward: "(\<forall> a. goodFruit a \<longleftrightarrow> fitting a \<and> goodAim a)"
  shows "((\<forall> a. goodTree a \<longrightarrow> goodFruit a)) \<and> \<not> ((\<forall> a. goodAim a \<longrightarrow> goodTree a)) \<and> \<not> goodFruit unsuitable"
proof -
  have req: "\<forall>a. goodFruit a \<longrightarrow> fitting a \<and> goodAim a" using outward by blast
  have h: "goodAim unsuitable \<and> \<not> goodFruit unsuitable" by (rule a_good_end_does_not_repair_defective_matter[where dueMatter=fitting and intendsGood=goodAim and whollyGood=goodFruit and a=unsuitable, OF aim fault req])
  show ?thesis using h aim whole outward by blast
qed

lemma augustines_case_of_theft_for_alms_preserves_the_difference_between_a_good_end_and_permissible_means:
  fixes theft :: "'act"
    and worthy permitted right :: "'act \<Rightarrow> bool"
  assumes alms: "worthy theft"
    and theftWrong: "\<not> permitted theft"
    and needBoth: "(\<forall> a. right a \<longrightarrow> permitted a \<and> worthy a)"
  shows "(((\<forall> a. right a \<longrightarrow> worthy a)) \<and> \<not> ((\<forall> a. worthy a \<longrightarrow> right a))) \<and> \<not> right theft"
proof -
  have h: "(\<forall>a. right a \<longrightarrow> worthy a) \<and> \<not> (\<forall>a. worthy a \<longrightarrow> right a)" by (rule good_performance_requires_more_than_a_worthy_further_end[where deed=theft and worthyEnd=worthy and permitted=permitted and wellDone=right, OF alms theftWrong needBoth])
  show ?thesis using h theftWrong needBoth by blast
qed

lemma a_voluntary_exterior_action_falls_under_moral_differences_through_reason_and_will:
  fixes deed :: "'act"
    and proceedsFromReason proceedsFromWill exterior voluntary morallyAppraisable :: "'act \<Rightarrow> bool"
  assumes execution: "exterior deed \<and> proceedsFromReason deed \<and> proceedsFromWill deed"
    and proceeds: "(\<forall> a. proceedsFromReason a \<longrightarrow> proceedsFromWill a \<longrightarrow> voluntary a)"
    and genus: "(\<forall> a. voluntary a \<longrightarrow> morallyAppraisable a)"
  shows "(voluntary deed \<and> morallyAppraisable deed) \<and> \<not> ((\<forall> a. morallyAppraisable a \<longrightarrow> \<not> exterior a))"
using assms by blast

lemma mercy_and_vainglory_can_move_choices_of_the_same_outward_kind:
  fixes merciful boastful :: "'act"
    and alms :: "'kind"
    and kind :: "'act \<Rightarrow> 'kind"
    and right forMercy forPraise dueCircumstances :: "'act \<Rightarrow> bool"
  assumes firstKind: "kind merciful = alms"
    and secondKind: "kind boastful = alms"
    and compassion: "forMercy merciful"
    and vanity: "forPraise boastful"
    and circumstances: "dueCircumstances merciful \<and> dueCircumstances boastful"
    and fit: "(\<forall> a. kind a = alms \<longrightarrow> dueCircumstances a \<longrightarrow> forMercy a \<longrightarrow> right a)"
    and disorder: "(\<forall> a. forPraise a \<longrightarrow> \<not> right a)"
  shows "((\<exists> a b. kind a = kind b \<and> right a \<and> \<not> right b)) \<and> \<not> ((\<forall> a b. kind a = kind b \<longrightarrow> (right a \<longleftrightarrow> right b)))"
by (rule the_same_kind_of_almsgiving_can_be_good_from_mercy_or_corrupt_from_vainglory[where merciful=merciful and vainglorious=boastful and almsgiving=alms and kind=kind and rightlyDone=right, OF firstKind secondKind]) (use compassion fit firstKind circumstances vanity disorder in auto)

end
