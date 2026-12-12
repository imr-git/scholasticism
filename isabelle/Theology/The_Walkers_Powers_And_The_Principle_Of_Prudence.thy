theory The_Walkers_Powers_And_The_Principle_Of_Prudence
  imports The_Geometer_Who_Also_Knows_Arithmetic One_Human_Deed_And_Its_Distinct_Acts Moral_Virtue_Division
begin

lemma distinct_fields_of_power_separate_habits_but_the_finer_division_does_not_reverse:
  fixes field :: "'s \<Rightarrow> 'p"
  assumes diff: "geometry \<noteq> arithmetic" and same: "field geometry = field arithmetic"
  shows "(\<forall>x y. field x \<noteq> field y \<longrightarrow> x \<noteq> y) \<and> (\<exists>x y. x \<noteq> y \<and> field x = field y) \<and>
    \<not> (\<forall>x y. x \<noteq> y \<longrightarrow> field x \<noteq> field y)"
proof -
  have pair: "(\<forall>x y. field x \<noteq> field y \<longrightarrow> x \<noteq> y) \<and> \<not> (\<forall>x y. x \<noteq> y \<longrightarrow> field x \<noteq> field y)"
    by (rule the_partition_by_species_can_be_finer_than_the_partition_by_genus[where genus=field and a=geometry and b=arithmetic, OF diff same])
  then show ?thesis using diff same by blast
qed

lemma one_principal_subject_can_receive_from_one_power_and_extend_to_another:
  fixes seat :: "'h \<Rightarrow> 'p" and reaches receivesFrom :: "'h \<Rightarrow> 'p \<Rightarrow> bool"
  assumes located: "seat v = p" and supplied_by: "receivesFrom v source" and diffusion: "reaches v executor"
    and prior: "p \<noteq> source" and later: "p \<noteq> executor"
  shows "(receivesFrom v source \<and> seat v \<noteq> source) \<and> (reaches v executor \<and> seat v \<noteq> executor)"
proof -
  have acted: "reaches v executor \<and> seat v \<noteq> executor"
    by (rule one_principal_subject_multiple_effects[where primarySubject=seat and main=p and subordinate=executor and reaches=reaches and v=v, OF located diffusion later])
  then show ?thesis using supplied_by located prior by simp
qed

datatype walking_power = DirectingReason | MovingWill | MotorPower
datatype walking_function = GivingDirection | MovingToAct | ExecutingStep

fun walking_office :: "walking_power \<Rightarrow> walking_function" where
  "walking_office DirectingReason = GivingDirection"
| "walking_office MovingWill = MovingToAct"
| "walking_office MotorPower = ExecutingStep"

lemma the_one_walk_can_depend_on_three_powers_while_distinguishing_all_three_offices:
  "(\<forall>p q. walking_office p = walking_office q \<longrightarrow> p = q) \<and>
   (\<exists>p q. walking_office p = GivingDirection \<and> walking_office q = ExecutingStep \<and> p \<noteq> q) \<and>
   walking_office MovingWill \<noteq> walking_office MotorPower"
proof -
  have unique: "\<forall>p q. walking_office p = walking_office q \<longrightarrow> p = q"
    by (intro allI; rename_tac p q; case_tac p; case_tac q; simp)
  have witness: "\<exists>p q. walking_office p = GivingDirection \<and> walking_office q = ExecutingStep \<and> p \<noteq> q"
    by (intro exI[of _ DirectingReason] exI[of _ MotorPower]; simp)
  show ?thesis using unique witness by simp
qed

lemma an_intended_walk_can_be_blocked_without_dividing_a_successful_walk_into_two_deeds:
  fixes orders wills steps oneDeed :: "'t \<Rightarrow> bool"
  assumes blocked: "orders failed \<and> wills failed \<and> \<not> steps failed" and success: "orders finished \<and> steps finished"
    and unity: "\<forall>t. orders t \<longrightarrow> steps t \<longrightarrow> oneDeed t"
  shows "oneDeed finished \<and> failed \<noteq> finished \<and> \<not> (\<forall>t. orders t \<longrightarrow> wills t \<longrightarrow> steps t)"
proof -
  have failure: "orders failed \<and> \<not> steps failed" using blocked by simp
  have whole: "(failed \<noteq> finished \<and> oneDeed finished) \<and> \<not> (\<forall>t. orders t \<longrightarrow> steps t)"
    by (rule a_command_can_be_issued_without_execution_although_both_belong_to_one_completed_deed[where failed=failed and completed=finished and issues=orders and executes=steps and oneWhole=oneDeed, OF failure success unity])
  show ?thesis using whole blocked by blast
qed

lemma knowing_what_one_should_choose_can_be_present_when_settled_good_choice_is_absent:
  defines "qualifies \<equiv> (\<lambda>k c s::bool. k = True \<and> c = True \<and> s = True)"
  shows "qualifies True True True \<and> \<not> qualifies True False True \<and> \<not> qualifies True True False \<and>
    (\<forall>k c s. qualifies k c s \<longrightarrow> k = True)"
  unfolding qualifies_def by simp

lemma the_right_end_required_for_prudence_can_supply_a_principle_distinct_from_its_subject:
  fixes prudent judges rightlyWills moral :: "'a \<Rightarrow> bool" and seat :: "'a \<Rightarrow> 'p"
  assumes located: "seat p = reason" and distinct: "reason \<noteq> will" and has: "prudent p"
    and particular: "\<forall>x. prudent x \<longrightarrow> judges x" and ends: "\<forall>x. judges x \<longrightarrow> rightlyWills x"
    and inclination: "\<forall>x. rightlyWills x \<longrightarrow> moral x"
  shows "rightlyWills p \<and> moral p \<and> seat p \<noteq> will"
proof -
  have formation: "moral p" by (rule practical_reason_requires_well_disposed_ends[where prudent=prudent and habituallyJudgesParticulars=judges and habituallyRightEnd=rightlyWills and moral=moral and agent=p, OF has particular ends inclination])
  then show ?thesis using has particular ends located distinct by blast
qed

end
