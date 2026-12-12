theory Perceiving_The_Good_Already_Possessed
  imports Moral_Delight Passion_And_Its_Subject
begin

lemma reaching_a_fitting_state_does_not_by_itself_supply_the_perception_needed_for_pleasure:
  assumes settled: "attains animal \<and> attains stone" and aware: "senses animal" and inert: "\<not> senses stone"
    and affect: "\<forall>x. attains x \<and> senses x \<longrightarrow> motion x" and kind: "\<forall>x. motion x \<longrightarrow> passion x"
    and needsSense: "\<And>x. enjoys x \<Longrightarrow> senses x"
  shows "passion animal \<and> attains stone \<and> \<not> enjoys stone \<and> animal \<noteq> stone"
proof -
  have reached: "attains animal \<and> senses animal" using settled aware by blast
  have p: "passion animal" by (rule sensible_perception_of_attainment[where
    perceivesAttainment="\<lambda>x. attains x \<and> senses x" and sensoryMotion=motion and properlyPassion=passion and x=animal,
    OF reached affect kind])
  from p settled aware inert needsSense show ?thesis by blast
qed

lemma an_operation_can_cause_delight_and_be_perfected_by_it_without_identity_or_reversed_causation:
  assumes "causes activity pleasure" "completes pleasure activity" "\<And>a b. causes a b \<Longrightarrow> \<not> causes b a"
  shows "activity \<noteq> pleasure \<and> completes pleasure activity \<and> \<not> causes pleasure activity"
  using assms by blast

lemma the_cessation_of_pursuit_does_not_entail_the_cessation_of_appetitive_response:
  assumes "longing before" "\<And>t. longing t \<Longrightarrow> \<not> possessed t" "possessed after"
    "\<And>t. possessed t \<Longrightarrow> \<not> pursuing t" "enjoys after" "\<And>t. enjoys t \<Longrightarrow> affected t"
  shows "before \<noteq> after \<and> \<not> pursuing after \<and> \<not> longing after \<and> affected after \<and>
    \<not> (\<forall>t. \<not> pursuing t \<longrightarrow> \<not> affected t)"
  using assms by blast

lemma perfection_in_receiving_a_good_excludes_only_the_destructive_sense_of_passion:
  assumes "affected delight \<and> gains delight" "affected sickness \<and> destroys sickness"
    "\<And>a. gains a \<Longrightarrow> \<not> destroys a"
  shows "(\<exists>a. affected a \<and> \<not> destroys a) \<and> (\<exists>a. affected a \<and> destroys a) \<and>
    delight \<noteq> sickness \<and> \<not> (\<forall>a. affected a \<longrightarrow> destroys a)"
  using assms by blast

lemma knowing_a_good_and_possessing_it_do_not_imply_knowing_of_its_possession:
  shows "\<exists>(known::bool \<Rightarrow> bool) held aware enjoys.
    (\<forall>t. aware t \<longrightarrow> held t) \<and> (\<forall>t. enjoys t \<longleftrightarrow> known t \<and> aware t) \<and>
    (known False \<and> held False \<and> \<not> enjoys False) \<and> (held True \<and> enjoys True)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>t. t"],
      rule exI[of _ "\<lambda>t. t"]) simp

lemma a_recovery_that_displaces_a_condition_rebuts_the_identification_of_all_change_with_deterioration:
  assumes a: "receives light" and b: "\<not> displaces light"
    and c: "receives recovery \<and> displaces recovery \<and> gains recovery" and d: "\<not> loses recovery"
    and e: "receives illness \<and> displaces illness \<and> loses illness" and f: "\<forall>x. loses x \<longrightarrow> displaces x"
  shows "(\<exists>x. displaces x \<and> gains x \<and> \<not> loses x) \<and> \<not> (\<forall>x. displaces x \<longrightarrow> loses x)"
proof -
  note prior = light_recovery_and_illness_separate_three_senses_of_being_affected[where
    light=light and recovery=recovery and illness=illness and receives=receives and displaces=displaces
    and losesFitting=loses and gainsFitting=gains, OF a b c d e f]
  from prior show ?thesis by blast
qed

end
