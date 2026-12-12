theory The_Willing_Debtor_And_The_Act_Of_Repayment
  imports Moral_Habit_Subjects Moral_Use Justice_As_Virtue
begin

lemma equal_representation_of_a_debt_can_accompany_opposed_inclinations_toward_repayment:
  "\<exists>understands inclined :: bool \<Rightarrow> bool. (\<forall>p. understands p) \<and> inclined True \<and> \<not> inclined False \<and>
    \<not> (\<forall>a b. (understands a \<longleftrightarrow> understands b) \<longrightarrow> (inclined a \<longleftrightarrow> inclined b))"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>p. p"], auto)

lemma an_appetite_moved_by_an_object_can_move_something_else_without_being_purely_active:
  fixes moves :: "'p \<Rightarrow> 'p \<Rightarrow> bool" and object will member :: "'p"
  assumes "moves object will" "moves will member"
  shows "(\<exists>x. moves x will) \<and> (\<exists>y. moves will y) \<and> \<not> (\<forall>p. (\<exists>y. moves p y) \<longrightarrow> \<not> (\<exists>x. moves x p))"
  using assms by blast

lemma the_general_good_can_be_determinate_while_the_actions_open_to_will_require_further_direction:
  fixes rational needs :: "'p \<Rightarrow> bool" and available :: "'p \<Rightarrow> 'a \<Rightarrow> bool" and good :: "'a \<Rightarrow> bool"
  assumes orientation: "\<forall>a. available will a \<longrightarrow> good a" and one: "available will repay"
    and two: "available will assist" and distinct: "repay \<noteq> assist" and reason: "rational will"
    and openPower: "\<forall>p. rational p \<longrightarrow> (\<exists>a b. available p a \<and> available p b \<and> a \<noteq> b)"
    and order: "\<forall>p. (\<exists>a b. available p a \<and> available p b \<and> a \<noteq> b) \<longrightarrow> needs p"
  shows "good repay \<and> good assist \<and> needs will \<and> \<not> (\<forall>a b. available will a \<longrightarrow> available will b \<longrightarrow> a = b)"
proof -
  have needed: "needs will"
    by (rule Moral_Habit_Subjects.rational_will_needs_operative_disposition
      [where rational=rational and multiple="\<lambda>p. \<exists>a b. available p a \<and> available p b \<and> a \<noteq> b"
        and requiresDisposition=needs and will=will, OF reason openPower order])
  show ?thesis using needed orientation one two distinct by blast
qed

lemma the_appetite_which_wills_what_is_owed_cannot_be_confined_to_particular_sensible_objects:
  fixes reaches :: "'p \<Rightarrow> 'o \<Rightarrow> bool" and sensible :: "'o \<Rightarrow> bool" and sense will seat :: "'p"
  assumes rangeOfSense: "\<forall>obj. reaches sense obj \<longrightarrow> sensible obj" and relation: "\<not> sensible due"
    and aim: "reaches seat due" and division: "seat = sense \<or> seat = will"
  shows "seat = will \<and> seat \<noteq> sense"
proof -
  have excluded: "\<not> reaches sense due"
    by (rule Justice_As_Virtue.a_relational_object_requires_the_appetite_informed_by_reason
      [where reaches=reaches and senseAppetite=sense and dueRelation=due and sensible=sensible, OF rangeOfSense relation])
  show ?thesis using excluded aim division by auto
qed

lemma voluntary_application_of_a_skill_and_the_subject_of_that_skill_can_be_distinct:
  fixes applies :: "'p \<Rightarrow> 'p \<Rightarrow> 'a \<Rightarrow> bool" and executes principal :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and bearsSkill :: "'p \<Rightarrow> bool"
  assumes move: "applies will trained writing" and perform: "executes trained writing"
    and agency: "\<forall>p i a. applies p i a \<longrightarrow> executes i a \<longrightarrow> principal p a"
    and skill: "bearsSkill trained" and different: "\<not> bearsSkill will"
  shows "principal will writing \<and> bearsSkill trained \<and> will \<noteq> trained"
proof -
  have user: "\<exists>i. executes i writing \<and> principal will writing"
    by (rule Moral_Use.use_belongs_principally_to_will
      [where appliesTo=applies and executes=executes and principalUser=principal and will=will and instrument=trained and a=writing, OF move perform agency])
  show ?thesis using user skill different by auto
qed

lemma an_exterior_repayment_by_itself_does_not_identify_the_debtors_settled_willingness:
  "\<exists>pays willing just :: bool \<Rightarrow> bool. (\<forall>d. pays d) \<and> (\<forall>d. just d \<longrightarrow> willing d \<and> pays d) \<and>
    just True \<and> \<not> willing False \<and> \<not> (\<forall>d. pays d \<longrightarrow> just d)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>d. d"], rule exI[of _ "\<lambda>d. d"], auto)

lemma a_habit_can_make_the_same_possible_good_act_more_prompt_without_first_making_it_possible:
  "let effort = (\<lambda>trained. if trained then (1::nat) else 3) in
    \<exists>canRepay hasHabit :: bool \<Rightarrow> bool. canRepay True \<and> canRepay False \<and> hasHabit True \<and> \<not> hasHabit False \<and>
      effort True < effort False \<and> \<not> (\<forall>p. canRepay p \<longrightarrow> hasHabit p)"
  unfolding Let_def by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>p. p"], auto)

lemma a_quality_needed_for_a_particular_pursuit_need_not_be_needed_for_every_natural_inclination:
  fixes byNature forEnd needsQuality :: "'a \<Rightarrow> bool"
  assumes "byNature first" "forEnd particular" "\<not> byNature particular"
    "\<forall>a. byNature a \<longrightarrow> \<not> needsQuality a" "\<forall>a. forEnd a \<longrightarrow> \<not> byNature a \<longrightarrow> needsQuality a"
  shows "\<not> needsQuality first \<and> needsQuality particular \<and> first \<noteq> particular"
  using assms by metis

end
