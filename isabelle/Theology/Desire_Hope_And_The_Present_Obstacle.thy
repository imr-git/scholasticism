theory Desire_Hope_And_The_Present_Obstacle
  imports Moral_Sorrow_Causes The_Absent_Good_And_The_Unnamed_Aversion The_Psalm_Of_Remembrance_And_Hope_Deferred
begin

lemma love_of_one_good_can_explain_both_its_pursuit_and_rejection_of_what_obstructs_it:
  assumes "loved g" "harms e g" "g \<noteq> e" "\<And>x. loved x \<Longrightarrow> sought x" "\<And>x y. sought x \<Longrightarrow> harms y x \<Longrightarrow> rejected y"
  shows "(sought g \<and> rejected e \<and> g \<noteq> e) \<and> \<not> (\<forall>x y. sought x \<longrightarrow> rejected y \<longrightarrow> x = y)"
  using assms by blast

lemma a_delayed_good_and_an_entirely_removed_good_can_each_give_desire_an_obstacle_to_grieve_over:
  fixes desires :: "'p \<Rightarrow> 'g \<Rightarrow> bool" and delays removes prevents :: "'e \<Rightarrow> 'g \<Rightarrow> bool"
    and contrary grieves :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
  assumes want: "desires p g" and postponed: "delays delay g" and lost: "removes loss g"
    and obstruction: "\<And>e x. delays e x \<or> removes e x \<Longrightarrow> prevents e x"
    and motion: "\<forall>a x e. desires a x \<longrightarrow> prevents e x \<longrightarrow> contrary a e"
    and felt: "\<forall>a e. contrary a e \<longrightarrow> grieves a e"
  shows "grieves p delay \<and> grieves p loss"
proof -
  have delay: "prevents delay g" using postponed obstruction by blast
  have loss: "prevents loss g" using lost obstruction by blast
  from thwarted_desire_can_cause_sorrow[where desires=desires and prevents=prevents and contrary=contrary and grievesAt=grieves and p=p and g=g and e=delay, OF want delay motion felt]
    thwarted_desire_can_cause_sorrow[where desires=desires and prevents=prevents and contrary=contrary and grievesAt=grieves and p=p and g=g and e=loss, OF want loss motion felt]
    show ?thesis by blast
qed

lemma the_universality_of_love_as_a_principle_does_not_make_strict_desire_a_principle_of_every_sorrow:
  assumes "sorrow deferred \<and> fromStrictDesire deferred" "sorrow stripped \<and> wasEnjoyed stripped"
    "\<And>s. sorrow s \<Longrightarrow> fromLove s" "\<not> absentBefore stripped" "\<And>s. fromStrictDesire s \<Longrightarrow> absentBefore s"
  shows "(fromLove deferred \<and> fromStrictDesire deferred) \<and>
    (fromLove stripped \<and> wasEnjoyed stripped \<and> \<not> fromStrictDesire stripped) \<and> \<not> (\<forall>s. sorrow s \<longrightarrow> fromStrictDesire s)"
  using assms by blast

lemma a_future_end_can_be_present_in_estimation_while_its_impediment_is_present_in_fact:
  assumes "expected endGood" "\<not> present endGood" "\<And>x. expected x \<Longrightarrow> represented x"
    "present obstacle \<and> frustrates obstacle endGood" "\<And>x. present x \<Longrightarrow> frustrates x endGood \<Longrightarrow> grieves x"
  shows "(represented endGood \<and> \<not> present endGood) \<and> (present obstacle \<and> grieves obstacle) \<and> endGood \<noteq> obstacle"
  using assms by auto

lemma hope_can_please_during_delay_and_its_loss_can_remove_that_ground_of_joy:
  assumes prospect: "expected waiting" and delay: "delayed waiting" and notYet: "\<not> held waiting"
    and h_fromHope: "\<And>x. expected x \<Longrightarrow> glad x" and h_fromDelay: "\<And>x. delayed x \<Longrightarrow> \<not> held x \<Longrightarrow> grieves x"
    and block: "delayed blocked \<and> \<not> held blocked" and despair: "\<not> expected blocked"
    and requiresHope: "\<And>x. joyThroughHope x \<Longrightarrow> expected x"
  shows "(glad waiting \<and> grieves waiting) \<and> (grieves blocked \<and> \<not> joyThroughHope blocked)"
  using hope_can_gladden_through_an_estimate_and_afflict_through_delay_in_the_same_person[where g=waiting and goodExpected=expected and waiting=delayed and held=held and glad=glad and grieves=grieves, OF prospect delay notYet h_fromHope h_fromDelay] block despair requiresHope h_fromDelay by blast

lemma the_two_companions_in_the_enchiridion_require_a_causal_parallel_for_the_scholastic_inference:
  "\<exists>(accompanies::bool \<Rightarrow> bool \<Rightarrow> bool) causes. accompanies False False \<and> accompanies True True \<and>
    causes False False \<and> \<not> causes True True \<and> \<not> (\<forall>x y. accompanies x y \<longrightarrow> causes x y)"
  by (rule exI[of _ "(=)"], rule exI[of _ "\<lambda>x y. \<not> x \<and> \<not> y"]) (simp add: all_bool_eq)

lemma obtaining_and_being_thwarted_can_yield_different_affects_in_harmful_desire:
  assumes "craves thwarted \<and> prevented thwarted" "craves successful \<and> attained successful \<and> mistaken successful"
    "\<And>s. craves s \<Longrightarrow> prevented s \<Longrightarrow> pained s" "\<And>s. craves s \<Longrightarrow> attained s \<Longrightarrow> mistaken s \<Longrightarrow> elated s"
    "\<And>s. prevented s \<Longrightarrow> \<not> attained s"
  shows "(pained thwarted \<and> elated successful) \<and> thwarted \<noteq> successful"
  using assms by auto

lemma a_broad_name_for_the_source_of_every_sorrow_can_cover_love_without_making_every_source_strict_desire:
  fixes arisesFrom :: "'s \<Rightarrow> passion \<Rightarrow> bool"
  assumes loveFirst: "\<And>s. sorrow s \<Longrightarrow> arisesFrom s Love"
  shows "\<exists>wide. (\<forall>s. sorrow s \<longrightarrow> (\<exists>p. wide p \<and> arisesFrom s p)) \<and> \<not> (\<forall>p. wide p \<longrightarrow> p = Desire)"
proof -
  obtain wide where included: "wide Love" and proper: "\<not> (\<forall>p. wide p \<longrightarrow> p = Desire)"
    using a_name_covering_love_and_hope_supplies_no_identity_of_their_species by blast
  have all: "\<forall>s. sorrow s \<longrightarrow> (\<exists>p. wide p \<and> arisesFrom s p)" using included loveFirst by blast
  from all proper show ?thesis by blast
qed


end
