theory Gennadius_On_Dispositions_For_Communion
  imports Lombard_Fraction_Sacrifice_And_Minister_Arguments
begin

lemma the_burden_on_someone_who_persists_in_wrongdoing_does_not_extend_to_every_penitent_still_experiencing_weakness:
  fixes penitent attached :: "'p"
    and weak intends mortal satisfies ready receives burdened :: "'p \<Rightarrow> bool"
  assumes "weak penitent"
    "\<not> intends penitent"
    "\<not> mortal penitent"
    "satisfies penitent"
    "\<forall> p. weak p \<longrightarrow> \<not> intends p \<longrightarrow> \<not> mortal p \<longrightarrow> satisfies p \<longrightarrow> ready p"
    "intends attached"
    "\<forall> p. intends p \<longrightarrow> \<not> ready p"
    "receives attached"
    "\<forall> p. receives p \<longrightarrow> intends p \<longrightarrow> burdened p"
  shows "(weak penitent \<and> ready penitent) \<and> (receives attached \<and> burdened attached \<and> \<not> ready attached) \<and> \<not> (\<forall> p. receives p \<longrightarrow> ready p)"
proof -
  have comparison: "ready penitent \<and> \<not> ready attached \<and> burdened attached \<and> penitent \<noteq> attached"
    by (rule persevering_intent_at_reception_increases_the_burden_while_a_penitents_existing_weakness_can_coexist_with_readiness[where penitent=penitent and attached=attached and dailyWeakness=weak and intendsSin=intends and mortalFault=mortal and makesSatisfaction=satisfies and readyForReception=ready and receives=receives and burdensMoreThanPurifies=burdened, OF assms(1-9)])
  from comparison assms(1,8) show ?thesis by blast
qed

end
