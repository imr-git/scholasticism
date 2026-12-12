theory Inherited_Loss
  imports Main
begin

datatype 'g penalty = Loss 'g | Sensible

lemma penalty_proportionate_to_inherited_loss:
  assumes scope: "\<And>g. due (Loss g) \<Longrightarrow> \<exists>gift. deprived gift \<and> end_of gift = g"
    and only_gift: "\<And>gift. deprived gift \<Longrightarrow> gift = original_justice"
    and missing: "deprived original_justice"
    and target: "end_of original_justice = vision"
    and loss_of_end: "\<And>gift. deprived gift \<Longrightarrow> due (Loss (end_of gift))"
    and personal: "due Sensible \<Longrightarrow> personal_fault" and inherited: "\<not> personal_fault"
  shows "\<forall>p. due p = (p = Loss vision)"
proof (intro allI iffI)
  fix p assume due: "due p"
  show "p = Loss vision"
  proof (cases p)
    case (Loss g)
    with due scope obtain gift where dep: "deprived gift" and e: "end_of gift = g" by blast
    have "gift = original_justice" by (rule only_gift[OF dep])
    with Loss e target show ?thesis by simp
  next
    case Sensible
    with due personal inherited show ?thesis by blast
  qed
next
  fix p assume same: "p = Loss vision"
  from loss_of_end[OF missing] show "due p" by (simp only: same target)
qed

lemma passibility_without_an_acting_cause:
  "\<exists>(capacity :: bool \<Rightarrow> bool) external_cause suffers.
   (\<forall>b. suffers b = (capacity b \<and> external_cause b)) \<and>
   (capacity False \<and> \<not> external_cause False \<and> \<not> suffers False) \<and>
   (\<not> capacity True \<and> \<not> suffers True)"
  apply (rule exI[of _ "\<lambda>b. \<not> b"])
  apply (rule exI[of _ "\<lambda>_. False"])
  apply (rule exI[of _ "\<lambda>_. False"])
  by simp

lemma knowledge_of_loss_without_grief:
  assumes "known_absent vision" "\<And>g. grieved g \<Longrightarrow> aptitude g"
    "\<And>g. aptitude g \<Longrightarrow> natural g \<or> personal g"
    "\<not> natural vision" "\<not> personal vision"
  shows "known_absent vision \<and> \<not> grieved vision"
  using assms by blast

lemma reception_by_another_does_not_entail_personal_aptitude:
  "\<exists>(received_by_another :: bool \<Rightarrow> bool) naturally_due own_act.
    received_by_another True \<and> \<not> naturally_due True \<and> \<not> own_act True \<and>
    (\<forall>x. own_act x \<longrightarrow> \<not> received_by_another x)"
  apply (rule exI[of _ "\<lambda>x. x"])
  apply (rule exI[of _ "\<lambda>_. False"])
  apply (rule exI[of _ "\<lambda>x. \<not> x"])
  by simp

lemma two_respects_of_union:
  assumes "shares_natural_goods" "shares_natural_goods \<Longrightarrow> united natural" "\<not> united glory"
  shows "natural \<noteq> glory \<and> \<not> (\<forall>r. \<not> united r)"
  using assms by blast

end
