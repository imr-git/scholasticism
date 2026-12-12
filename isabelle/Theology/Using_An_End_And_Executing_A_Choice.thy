theory Using_An_End_And_Executing_A_Choice
  imports Lombard_Ends_Of_Love_Arguments Moral_Use
begin

lemma augustines_broad_use_of_an_end_and_strict_application_as_a_means_diverge:
  fixes instrument last :: "'good"
    and taken rests enjoys :: "'good \<Rightarrow> bool"
    and applied subordinate :: "'good \<Rightarrow> 'good \<Rightarrow> bool"
  assumes atHand: "taken instrument"
    and further: "\<not> rests instrument"
    and analysis: "(\<forall> x. enjoys x \<longrightarrow> taken x \<and> rests x)"
    and joy: "enjoys last"
    and application: "(\<forall> x y. applied x y \<longrightarrow> subordinate x y)"
    and finality: "(\<forall> y. \<not> subordinate last y)"
  shows "(taken last \<and> \<not> ((\<exists> y. applied last y))) \<and> ((\<exists> x. taken x \<and> \<not> enjoys x))"
proof -
  have wide: "(\<forall>x. enjoys x \<longrightarrow> taken x) \<and> (\<exists>x. taken x \<and> \<not> enjoys x)"
    by (rule broad_use_includes_but_exceeds_enjoyment[where rests=rests and instrument=instrument, OF atHand further analysis])
  have fg: "final_good subordinate last" using finality unfolding final_good_def by blast
  have strictUse: "\<not> (\<exists>y. applied last y)"
    by (rule an_absolute_end_cannot_be_used_as_a_means[where appliedFor=applied and subordinate=subordinate and last=last, OF application fg])
  with wide joy show ?thesis by blast
qed

lemma money_and_having_it_can_explain_one_another_in_different_respects:
  fixes money possession :: "'good"
    and valuableThrough soughtFor :: "'good \<Rightarrow> 'good \<Rightarrow> bool"
  assumes worth: "valuableThrough possession money"
    and pursuit: "soughtFor money possession"
    and asymmetry: "(\<forall> x y. valuableThrough x y \<longrightarrow> \<not> valuableThrough y x)"
  shows "(valuableThrough possession money \<and> soughtFor money possession) \<and> \<not> ((\<forall> x y. soughtFor x y \<longrightarrow> valuableThrough x y))"
using assms by blast

lemma use_in_the_gift_can_name_rest_and_love_without_instrumentalizing_the_spirit:
  fixes spirit :: "'good"
    and divine rests broad :: "'good \<Rightarrow> bool"
    and strictUse subordinate :: "'good \<Rightarrow> 'good \<Rightarrow> bool"
  assumes gift: "divine spirit \<and> rests spirit"
    and gloss: "(\<forall> x. rests x \<longrightarrow> broad x)"
    and endRule: "(\<forall> x y. divine x \<longrightarrow> \<not> subordinate x y)"
    and useRule: "(\<forall> x y. strictUse x y \<longrightarrow> subordinate x y)"
  shows "(broad spirit \<and> \<not> ((\<exists> y. strictUse spirit y))) \<and> \<not> ((\<forall> x. broad x \<longrightarrow> (\<exists> y. strictUse x y)))"
using assms by blast

lemma considering_a_means_and_applying_an_executive_power_bracket_its_choice:
  fixes deliberation choice activation execution :: "'act"
    and prior :: "'act \<Rightarrow> 'act \<Rightarrow> bool"
  assumes reasoning: "prior deliberation choice"
    and move: "prior choice activation"
    and performance: "prior activation execution"
    and asymmetry: "(\<forall> x y. prior x y \<longrightarrow> \<not> prior y x)"
    and chain: "(\<forall> x y z. prior x y \<longrightarrow> prior y z \<longrightarrow> prior x z)"
  shows "(prior choice execution \<and> prior activation execution) \<and> (prior deliberation choice \<and> deliberation \<noteq> activation)"
proof -
  have h: "prior deliberation choice \<and> prior choice activation \<and> deliberation \<noteq> activation"
    by (rule executive_use_follows_choice[where precedes=prior and considering=deliberation and choice=choice and acting=activation, OF reasoning move asymmetry])
  with assms show ?thesis by blast
qed

lemma the_number_of_relations_attributed_to_an_act_does_not_fix_its_priority:
  fixes first second :: "'cause"
    and count :: "'cause \<Rightarrow> nat"
    and prior :: "'cause \<Rightarrow> 'cause \<Rightarrow> bool"
  assumes sourceFirst: "prior first second"
    and effects: "count second < count first"
    and ordered: "(\<forall> x y. prior x y \<longrightarrow> \<not> prior y x)"
  shows "\<not> ((\<forall> x y. count x < count y \<longrightarrow> prior x y))"
using assms by blast

lemma use_of_reason_for_an_earlier_act_can_precede_the_choice_of_another_object:
  fixes earlierAct laterAct :: "'object"
    and choice use :: "'object \<Rightarrow> 'event"
    and before :: "'event \<Rightarrow> 'event \<Rightarrow> bool"
  assumes same: "(\<forall> x. before (choice x) (use x))"
    and usesToPrepare: "before (use earlierAct) (choice laterAct)"
    and strict: "(\<forall> e f. before e f \<longrightarrow> \<not> before f e)"
  shows "(earlierAct \<noteq> laterAct \<and> before (choice laterAct) (use laterAct)) \<and> \<not> ((\<forall> x y. before (choice x) (use y)))"
using assms by metis

end
