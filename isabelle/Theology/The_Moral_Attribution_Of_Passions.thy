theory The_Moral_Attribution_Of_Passions
  imports Moral_Measured_Passion
begin

lemma the_same_kind_of_sensitive_movement_can_differ_in_rational_government:
  "\<exists>(sensitive :: bool \<Rightarrow> bool) (governed :: bool \<Rightarrow> bool) (assessable :: bool \<Rightarrow> bool).
     sensitive True \<and> sensitive False \<and> governed True \<and> \<not> governed False \<and>
     (\<forall>p. assessable p = (sensitive p \<and> governed p)) \<and> assessable True \<and> \<not> assessable False"
  by (intro exI[of _ "\<lambda>p. True"] exI[of _ id] exI[of _ id]; simp)

lemma participation_in_a_rational_rule_does_not_require_identity_with_reason:
  fixes limb appetite reason :: "'power"
  assumes limb: "canReceive limb" and closer: "asClose appetite limb"
    and transfer: "\<And>p q. asClose p q \<Longrightarrow> canReceive q \<Longrightarrow> canReceive p" and diff: "appetite \<noteq> reason"
  shows "(canReceive appetite \<and> appetite \<noteq> reason) \<and> \<not> (\<forall>p. canReceive p \<longrightarrow> p = reason)"
  using assms by blast

lemma a_preventable_passion_left_unchecked_can_be_assessed_with_no_positive_command:
  assumes possible: "canCheck p" and omission: "leavesUnchecked p" and none: "\<not> orders p"
    and permits: "\<And>x. canCheck x \<Longrightarrow> leavesUnchecked x \<Longrightarrow> allows x"
    and direct: "\<forall>x. orders x \<longrightarrow> voluntary x" and indirect: "\<forall>x. allows x \<longrightarrow> voluntary x"
    and moral: "\<forall>x. voluntary x \<longrightarrow> assessable x"
  shows "assessable p \<and> \<not> orders p"
proof -
  have control: "orders p \<or> allows p" using permits possible omission by blast
  from control direct indirect moral have "assessable p"
    by (rule passions_evaluated_through_voluntariness)
  with none show ?thesis by blast
qed

lemma praise_and_blame_can_distinguish_two_instances_of_the_same_passion:
  "\<exists>(fear :: bool \<Rightarrow> bool) (measured :: bool \<Rightarrow> bool) (praised :: bool \<Rightarrow> bool) (blamed :: bool \<Rightarrow> bool).
      (\<forall>x. fear x) \<and> (\<forall>x. praised x = measured x) \<and> (\<forall>x. blamed x = (\<not> measured x)) \<and>
      praised True \<and> blamed False \<and> \<not> (\<forall>x y. fear x \<longrightarrow> fear y \<longrightarrow> (praised x = praised y))"
  apply (rule exI[of _ "\<lambda>p. True"])
  apply (rule exI[of _ id])
  apply (rule exI[of _ id])
  apply (rule exI[of _ "\<lambda>p. \<not> p"])
  by (simp; rule exI[of _ True]; rule exI[of _ False]; simp)

lemma augustines_criterion_tracks_the_underlying_love_within_a_single_affective_kind:
  fixes root :: "'episode \<Rightarrow> 'love" and kind :: "'episode \<Rightarrow> 'kind"
  assumes criterion: "\<And>e. good e = right (root e)" and same: "kind x = kind y"
    and one: "right (root x)" and other: "\<not> right (root y)"
  shows "good x \<and> \<not> good y \<and> \<not> (\<exists>verdict. \<forall>e. good e = verdict (kind e))"
  using assms by metis

end
