theory The_Mourner_And_The_Cheerful_Giver
  imports Moral_Sorrow_Value How_A_Human_Will_Conforms_To_The_Divine_Will Aquinas_WillingPermissionAndGoodsAttendantOnLoss
begin

lemma the_two_perfections_of_nature_do_not_by_themselves_supply_the_two_moral_premises:
  fixes senses recoils judges rejects honorable :: "'t \<Rightarrow> bool"
  assumes body: "senses wound \<and> recoils wound" and noJudgment: "\<not> judges wound"
    and discerns: "judges repentance" and refuses: "rejects repentance" and norm: "\<forall>t. judges t \<longrightarrow> rejects t \<longrightarrow> honorable t"
  shows "(\<exists>t. judges t \<and> rejects t \<and> honorable t) \<and> \<not> (\<forall>t. senses t \<longrightarrow> recoils t \<longrightarrow> judges t \<and> rejects t)"
  using right_judgment_and_will_make_sorrow_honorable[OF discerns refuses norm] body noJudgment by blast

lemma promised_consolation_can_witness_an_honorable_mourning:
  fixes mourns beatified meritsReward honorable :: "'t \<Rightarrow> bool"
  assumes "mourns person \<and> beatified person" "\<And>t. mourns t \<Longrightarrow> beatified t \<Longrightarrow> meritsReward t"
    "\<And>t. meritsReward t \<Longrightarrow> honorable t"
  shows "\<exists>t. mourns t \<and> meritsReward t \<and> honorable t"
  using assms by blast

lemma jacobs_fear_of_excess_does_not_condemn_every_mourner:
  "\<exists>feared excessive occurred regulated :: bool \<Rightarrow> bool.
    (\<forall>t. excessive t \<longrightarrow> \<not> regulated t) \<and> (feared True \<and> excessive True \<and> \<not> occurred True) \<and>
    (occurred False \<and> regulated False \<and> \<not> excessive False)"
  by (rule exI[of _ "\<lambda>t. t"], rule exI[of _ "\<lambda>t. t"], rule exI[of _ "\<lambda>t. \<not> t"], rule exI[of _ "\<lambda>t. \<not> t"], simp)

lemma the_reluctant_giver_and_the_penitent_grieve_at_different_objects:
  fixes grievesAtGood grievesAtFault withinReason reluctant upright :: "'t \<Rightarrow> bool"
  assumes "grievesAtGood giver" "grievesAtFault penitent \<and> withinReason penitent" "\<And>t. grievesAtGood t \<Longrightarrow> reluctant t"
    "\<And>t. reluctant t \<Longrightarrow> \<not> upright t" "\<And>t. grievesAtFault t \<Longrightarrow> withinReason t \<Longrightarrow> upright t"
  shows "(reluctant giver \<and> \<not> upright giver) \<and> upright penitent \<and> giver \<noteq> penitent"
  using assms by blast

lemma rejecting_a_fault_that_occurs_under_permission_need_not_oppose_a_divine_command:
  fixes occurs willsOccurrence willsAbsence authors permits humanRejects clashes :: "'t \<Rightarrow> bool"
  assumes actual: "occurs fault" and notAuthor: "\<not> authors fault"
    and production: "\<forall>e. willsOccurrence e \<longrightarrow> authors e" and prevention: "\<forall>e. willsAbsence e \<longrightarrow> \<not> occurs e"
    and permission: "permits fault" and grief: "humanRejects fault"
    and disagreement: "\<And>e. humanRejects e \<Longrightarrow> clashes e \<Longrightarrow> willsOccurrence e"
  shows "(permits fault \<and> occurs fault \<and> humanRejects fault) \<and> \<not> clashes fault"
  using permitting_a_fault_is_compatible_with_neither_willing_it_as_author_nor_willing_its_nonoccurrence[where fault=fault and occurs=occurs and willsOccurrence=willsOccurrence and willsAbsence=willsAbsence and authors=authors and permits=permits, OF actual notAuthor production prevention permission] grief disagreement by blast

lemma sorrow_at_a_penal_loss_can_coexist_with_willing_its_just_order:
  fixes justice order desiresLoss fulfills mourns :: "'t \<Rightarrow> bool"
  assumes assent: "justice person \<and> order person" and aversion: "\<not> desiresLoss person"
    and rightness: "\<forall>t. justice t \<longrightarrow> order t \<longrightarrow> fulfills t" and grief: "mourns person"
  shows "(mourns person \<and> fulfills person) \<and> \<not> (\<forall>t. fulfills t \<longrightarrow> desiresLoss t)"
  using willing_justice_and_the_preservation_of_order_does_not_require_wishing_for_death_as_death[where person=person and approvesJustice=justice and approvesOrder=order and desiresDeath=desiresLoss and fulfills=fulfills, OF assent aversion rightness] grief by blast

end
