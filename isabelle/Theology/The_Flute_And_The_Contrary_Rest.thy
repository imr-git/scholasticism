theory The_Flute_And_The_Contrary_Rest
  imports Moral_Delight The_Absent_Good_And_The_Unnamed_Aversion
begin

lemma repose_at_opposed_termini_gives_two_distinct_opposed_delights:
  assumes up: "endOf p = high" and down: "endOf q = low" and ends: "opposite high low"
    and carry: "\<forall>a b. opposite (endOf a) (endOf b) \<longrightarrow> opposed a b"
    and irreflexive: "\<And>g. \<not> opposite g g"
  shows "opposed p q \<and> p \<noteq> q"
proof -
  have result: "opposed p q"
    by (rule contrary_delights_from_contrary_ends[where rests=endOf and opposedEnds=opposite
      and contrary=opposed and p=p and q=q and x=high and y=low, OF up down ends carry])
  from result up down ends irreflexive show ?thesis by auto
qed

lemma two_opposite_qualities_can_each_be_fitting_without_fitting_the_same_recipient:
  shows "\<exists>(goodFor::bool \<Rightarrow> bool \<Rightarrow> bool) opposite.
    (\<forall>r q. goodFor r q \<longleftrightarrow> r = q) \<and> opposite True False \<and>
    goodFor True True \<and> goodFor False False \<and> \<not> (\<exists>r. goodFor r True \<and> goodFor r False)"
  by (rule exI[of _ "(=)"], rule exI[of _ "(\<noteq>)"]) auto

lemma changing_the_mode_of_repose_and_changing_its_end_define_two_different_oppositions:
  shows "\<exists>(modeEnd::(bool \<times> bool) \<Rightarrow> bool \<times> bool) otherEnd.
    (\<forall>p. modeEnd (modeEnd p) = p \<and> otherEnd (otherEnd p) = p) \<and>
    (\<forall>p. modeEnd p \<noteq> otherEnd p) \<and>
    modeEnd (True,True) = (True,False) \<and> otherEnd (True,True) = (False,True)"
  by (rule exI[of _ "\<lambda>(x,y). (x,\<not>y)"], rule exI[of _ "\<lambda>(x,y). (\<not>x,y)"]) auto

lemma a_welcome_competing_activity_can_exclude_the_attention_needed_for_an_argument:
  assumes "enjoysMusic now" "\<And>t. enjoysMusic t \<Longrightarrow> listening t"
    "\<And>t. listening t \<Longrightarrow> \<not> attentive t" "\<And>t. followsArgument t \<Longrightarrow> attentive t"
  shows "enjoysMusic now \<and> \<not> followsArgument now \<and> \<not> (\<forall>t. enjoysMusic t \<longrightarrow> followsArgument t)"
  using assms by blast

lemma material_difference_can_leave_desire_of_one_kind_while_an_opposed_ground_differentiates_delight:
  assumes toward: "\<forall>x g. desires x g \<longrightarrow> \<not> present x g"
    and rest: "\<forall>x g. enjoys x g \<longrightarrow> present x g"
    and first: "desires p a" and second: "desires p b" and diff: "a \<noteq> b"
    and sameMode: "aspect a = aspect b" and contrast: "opposed (aspect upper) (aspect lower)"
    and irreflexive: "\<And>k. \<not> opposed k k"
  shows "((p,a) \<noteq> (p,b) \<and> aspect a = aspect b \<and> \<not> enjoys p a) \<and> aspect upper \<noteq> aspect lower"
proof -
  have old: "(\<not> enjoys p a \<and> \<not> enjoys p b) \<and> (p,a) \<noteq> (p,b) \<and> (\<exists>g. desires p g \<and> \<not> present p g)"
    by (rule possession_can_change_the_kind_of_affection_while_a_change_of_absent_object_need_not
      [where p=p and a=a and b=b and desires=desires and enjoys=enjoys and present=present, OF toward rest first second diff])
  from old sameMode contrast irreflexive show ?thesis by auto
qed

lemma opposing_excess_and_defect_do_not_make_two_virtuous_reposes_contrary:
  fixes degree :: "'a \<Rightarrow> nat"
  assumes "\<And>a. virtuous a \<Longrightarrow> degree a = mean"
    "degree tooLittle < mean" "mean < degree tooMuch"
  shows "\<not> virtuous tooLittle \<and> \<not> virtuous tooMuch \<and> (\<forall>a b. virtuous a \<longrightarrow> virtuous b \<longrightarrow> degree a = degree b)"
  using assms by auto

end
