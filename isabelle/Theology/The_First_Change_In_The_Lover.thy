theory The_First_Change_In_The_Lover
  imports Moral_Love
begin

lemma a_received_affection_can_initiate_action_without_being_a_settled_virtue:
  fixes received prompts powerPassion passion virtue habit :: "'e \<Rightarrow> bool"
  assumes "received p" "prompts p" "\<forall>x. prompts x \<longrightarrow> powerPassion x" "\<forall>x. received x \<longrightarrow> passion x"
    "\<forall>x. virtue x \<longrightarrow> habit x" "\<not> habit p"
  shows "(powerPassion p \<and> passion p) \<and> \<not> virtue p \<and> \<not> (\<forall>x. powerPassion x \<longrightarrow> virtue x)"
  using assms by blast

lemma being_changed_by_the_good_and_moving_toward_it_are_distinguishable:
  fixes pleases seeks changed passion :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "seeks lover absent" "\<forall>p x. seeks p x \<longrightarrow> pleases p x"
    "\<forall>p x. pleases p x \<longrightarrow> changed p x" "\<forall>p x. changed p x \<longrightarrow> passion p x"
    "pleases lover present" "\<not> seeks lover present"
  shows "(pleases lover absent \<and> passion lover absent) \<and> passion lover present \<and>
    \<not> (\<forall>x. passion lover x \<longrightarrow> seeks lover x)"
proof -
  have prior: "pleases lover absent \<and> passion lover absent"
    by (rule love_as_first_affection[where complacent=pleases and desiresAbsent=seeks and receivesChange=changed and undergoes=passion and person=lover and g=absent, OF assms(1-4)])
  have rest: "passion lover present" using assms(3-5) by blast
  from prior rest assms(6) show ?thesis by blast
qed

lemma one_good_can_be_first_in_intention_and_last_in_real_possession:
  fixes intended possessed :: "'g \<Rightarrow> bool \<Rightarrow> bool"
  assumes "intended good False" "\<not> possessed good False" "possessed good True"
  shows "(\<exists>x. intended x False \<and> \<not> possessed x False \<and> possessed x True) \<and>
    \<not> (\<forall>x t. intended x t \<longrightarrow> possessed x t)"
  using assms by blast

lemma the_unity_love_effects_need_not_erase_the_distinction_between_lover_and_beloved:
  fixes pleases asSelf joined :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "lover \<noteq> friend" "pleases lover friend" "\<forall>x y. pleases x y \<longrightarrow> asSelf x y" "\<forall>x y. asSelf x y \<longrightarrow> joined x y"
  shows "(asSelf lover friend \<and> joined lover friend) \<and> \<not> (\<forall>x y. joined x y \<longrightarrow> x = y)"
  using assms by blast

lemma the_bond_can_persist_beyond_the_first_alteration_of_appetite:
  shows "\<exists>(onset :: bool \<Rightarrow> bool) bond. onset False \<and> bond False \<and> \<not> onset True \<and> bond True \<and>
    \<not> (\<forall>t. onset t = bond t)"
  by (rule exI[where x="\<lambda>t. t = False"], rule exI[where x="\<lambda>t. True"], auto)

end
