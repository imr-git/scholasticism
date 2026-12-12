theory Aquinas_WorldlyAdherenceAndNamesAppliedToCreatedThings
  imports Aquinas_SubstantialGenerationAndTheMediationOfCreatedMovers Lombard_Prologues
begin

lemma a_worldly_adherents_title_for_the_tempter_and_pauls_parallel_about_the_belly_have_no_power_to_make_either_a_creator:
  fixes god tempter belly :: "'person"
    and adherent :: "'kind"
    and worldly :: "'kind \<Rightarrow> bool"
    and follows :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and calledGod madeWorld trueGod :: "'person \<Rightarrow> bool"
  assumes "tempter \<noteq> god \<and> belly \<noteq> god"
    "worldly adherent \<and> follows adherent tempter"
    "\<forall> a p. worldly p \<longrightarrow> follows p a \<longrightarrow> calledGod a"
    "madeWorld god"
    "\<forall> a. madeWorld a \<longrightarrow> a = god"
    "\<forall> a. trueGod a \<longrightarrow> madeWorld a"
    "calledGod belly"
  shows "(calledGod tempter \<and> \<not> madeWorld tempter) \<and> (calledGod belly \<and> \<not> madeWorld belly) \<and> \<not> (\<forall> x. calledGod x \<longrightarrow> trueGod x)"
  proof -
  have t: "tempter \<noteq> god" and w: "worldly adherent" and f: "follows adherent tempter" using assms(1,2) by auto
  note h = being_called_god_of_this_age_on_account_of_the_worldly_who_follow_a_tempter_does_not_give_the_tempter_the_work_of_the_creator[where creator=god and tempter=tempter and adherent=adherent and worldly=worldly and follows=follows and calledGodOfAge=calledGod and madeTheWorld=madeWorld and trueGod=trueGod, OF t w f assms(3,4,5,6)]
  show ?thesis using h assms(1,5,7) by blast
qed

end
