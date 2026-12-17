theory The_Kingdom_At_Both_Ends_And_The_Guest_At_The_Royal_Table
  imports Moral_Beatitudes The_Object_Of_Jeremiahs_Promise_And_The_Kingdom_At_Both_Ends
begin

lemma distinct_descriptions_can_refer_to_one_reward_and_explain_different_merits:
  shows "\<exists>(denotes :: bool \<Rightarrow> unit) (fits :: bool \<Rightarrow> bool \<Rightarrow> bool).
    denotes True = denotes False \<and> fits True True \<and> fits False False \<and> \<not> fits True False \<and> \<not> (\<forall>a b. denotes a = denotes b \<longrightarrow> (\<forall>work. fits a work \<longleftrightarrow> fits b work))"
  by (rule exI[where x="\<lambda>w. ()"], rule exI[where x="(=)"], auto)

lemma repetition_of_the_kingdom_at_the_ends_does_not_imply_verbal_repetition_at_every_stage:
  shows "kingdom_at 0 \<and> kingdom_at 7 \<and> \<not> kingdom_at 1 \<and> \<not> (\<forall>i<8. kingdom_at i)"
proof -
  have middle: "\<not> kingdom_at 1" by (simp add: kingdom_at_def)
  have one: "(1::nat) < 8" by simp
  have notall: "\<not> (\<forall>i<8. kingdom_at i)" using middle one by (metis lessThan_iff bspec)
  have ends: "kingdom_at 0 \<and> kingdom_at 7" by (simp add: kingdom_at_def)
  show ?thesis using middle notall ends by blast
qed

lemma a_secure_possession_adds_something_to_having_and_consolation_adds_something_to_possession:
  fixes has secure joyful :: "'p \<Rightarrow> bool"
  assumes "has disputed \<and> \<not> secure disputed" "secure sorrowful \<and> \<not> joyful sorrowful" "\<And>p. secure p \<Longrightarrow> has p"
  shows "(\<exists>p. has p \<and> \<not> secure p) \<and> (\<exists>p. has p \<and> secure p \<and> \<not> joyful p) \<and> disputed \<noteq> sorrowful" using assms by blast

lemma the_lords_promise_and_its_explanation_have_distinct_roles_in_the_argument:
  shows "\<exists>(promised :: bool \<Rightarrow> bool) explained. (\<forall>p. promised p) \<and> explained True \<and> \<not> explained False \<and> \<not> (\<forall>p. promised p \<longrightarrow> explained p)"
  by (rule exI[where x="\<lambda>p. True"], rule exI[where x=id], auto)

lemma the_end_promised_to_the_meek_is_security_without_the_harm_used_to_seek_it:
  fixes secure peaceful harms :: "'a \<Rightarrow> bool"
  assumes "peaceful inheritance" "\<And>a. peaceful a \<Longrightarrow> secure a" "\<And>a. peaceful a \<Longrightarrow> \<not> harms a"
  shows "(secure inheritance \<and> \<not> harms inheritance) \<and> \<not> (\<forall>a. secure a \<longrightarrow> harms a)" using assms by blast

lemma the_peacemakers_likeness_can_explain_filiation_without_an_inference_to_natural_sonship:
  fixes makesPeace imitates fitting naturallyBegotten :: "'p \<Rightarrow> bool"
  assumes "makesPeace p" "\<And>x. makesPeace x \<Longrightarrow> imitates x" "\<And>x. imitates x \<Longrightarrow> fitting x" "\<not> naturallyBegotten p"
  shows "(fitting p \<and> \<not> naturallyBegotten p) \<and> \<not> (\<forall>x. fitting x \<longrightarrow> naturallyBegotten x)"
  using the_peacemakers_reward_fits_imitation_of_god[where makesPeace=makesPeace and imitatesUnity=imitates and fittingFiliation=fitting and a=p] assms by blast

lemma the_same_kingdom_can_be_promised_to_a_separated_soul_and_to_a_resurrected_person:
  fixes kingdom :: "'s \<Rightarrow> 'r" and bodily :: "'s \<Rightarrow> bool"
  assumes "kingdom separated = kingdom reunited" "\<not> bodily separated" "bodily reunited"
  shows "(kingdom separated = kingdom reunited \<and> separated \<noteq> reunited) \<and> \<not> (\<forall>x y. kingdom x = kingdom y \<longrightarrow> (bodily x \<longleftrightarrow> bodily y))" using assms by blast

lemma admission_to_the_royal_table_and_sight_of_the_king_do_not_alone_establish_the_status_of_a_son:
  shows "\<exists>(dines :: nat \<Rightarrow> bool) (sees :: nat \<Rightarrow> bool) (filial :: nat \<Rightarrow> bool).
    dines 0 \<and> \<not> sees 0 \<and> dines 1 \<and> sees 1 \<and> \<not> filial 1 \<and> (dines 2 \<and> sees 2 \<and> filial 2) \<and> \<not> (\<forall>g. dines g \<longrightarrow> sees g \<longrightarrow> filial g)"
proof -
  have outside: "\<not> (\<forall>g::nat. 1 \<le> g \<longrightarrow> 2 \<le> g)" by (intro notI, drule spec[where x=1], simp)
  have low: "\<not> (1 \<le> (0::nat))" and middle: "1 \<le> (1::nat)" and guest: "\<not> (2 \<le> (1::nat))" and high: "1 \<le> (2::nat)" and son: "2 \<le> (2::nat)" by simp_all
  show ?thesis
    apply (rule exI[where x="\<lambda>g::nat. True"], rule exI[where x="\<lambda>g::nat. 1 \<le> g"], rule exI[where x="\<lambda>g::nat. 2 \<le> g"])
    using low middle guest high son outside by blast
qed

lemma firmness_in_the_preceding_works_transmits_their_rewards_to_the_eighth_saying:
  fixes earlier held :: "'g \<Rightarrow> bool" and promised :: "'g \<Rightarrow> 'r \<Rightarrow> bool" and due :: "'r \<Rightarrow> bool"
  assumes "firm \<Longrightarrow> \<forall>g. earlier g \<longrightarrow> held g" "\<And>g r. held g \<Longrightarrow> promised g r \<Longrightarrow> due r"
  shows "firm \<longrightarrow> (\<forall>r. (\<exists>g. earlier g \<and> promised g r) \<longrightarrow> due r)" using assms by blast

lemma the_goods_that_tempt_someone_to_withhold_justice_or_mercy_can_be_promised_to_the_just_and_merciful:
  fixes just merciful satisfaction relief :: "'p \<Rightarrow> bool"
  assumes "just p \<and> merciful p" "\<And>x. just x \<Longrightarrow> satisfaction x" "\<And>x. merciful x \<Longrightarrow> relief x"
  shows "(satisfaction p \<and> relief p) \<and> \<not> (\<forall>x. satisfaction x \<longrightarrow> \<not> just x) \<and> \<not> (\<forall>x. relief x \<longrightarrow> \<not> merciful x)" using assms by blast

end
