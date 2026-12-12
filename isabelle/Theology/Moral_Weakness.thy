theory Moral_Weakness
  imports Moral_Ignorance
begin

lemma passion_can_move_the_will_through_judgment:
  fixes imaginationFixed alteredJudgment willMoved :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "imaginationFixed a"
    "\<forall> x. imaginationFixed x \<longrightarrow> alteredJudgment x"
    "\<forall> x. alteredJudgment x \<longrightarrow> willMoved x"
  shows "willMoved a"
  using assms by blast

lemma knowledge_in_habit_does_not_entail_particular_application:
  fixes knowsUniversal passionInterferes appliesHere :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "knowsUniversal a"
    "passionInterferes a"
    "\<forall> x. passionInterferes x \<longrightarrow> \<not> appliesHere x"
  shows "\<not> (\<forall> x. knowsUniversal x \<longrightarrow> appliesHere x)"
  using assms by blast

lemma weakness_is_the_impairment_of_due_governance:
  fixes resistsRule obstructsDueAct weakness :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "resistsRule a"
    "\<forall> x. resistsRule x \<longrightarrow> obstructsDueAct x"
    "\<forall> x. obstructsDueAct x \<longrightarrow> weakness x"
  shows "weakness a"
  using assms by blast

lemma inordinate_self_love_underlies_the_appropriation_of_apparent_good:
  fixes sins wantsTemporalWrongly inordinateSelfLove :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "sins a"
    "\<forall> x. sins x \<longrightarrow> wantsTemporalWrongly x"
    "\<forall> x. wantsTemporalWrongly x \<longrightarrow> inordinateSelfLove x"
  shows "inordinateSelfLove a"
  using assms by blast

lemma the_threefold_division_follows_the_good_sought:
  fixes bodily imagined arduous flesh eyes pride :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "bodily a \<or> imagined a \<or> arduous a"
    "\<forall> x. bodily x \<longrightarrow> flesh x"
    "\<forall> x. imagined x \<longrightarrow> eyes x"
    "\<forall> x. arduous x \<longrightarrow> pride x"
  shows "flesh a \<or> eyes a \<or> pride a"
  using assms by blast

lemma the_order_of_passion_to_choice_changes_its_significance:
  fixes diminishesControl manifestsChoice mitigates indicatesIntensity :: "'a \<Rightarrow> bool"
    and antecedent consequent :: "'a"
  assumes "diminishesControl antecedent"
    "manifestsChoice consequent"
    "\<forall> x. diminishesControl x \<longrightarrow> mitigates x"
    "\<forall> x. manifestsChoice x \<longrightarrow> indicatesIntensity x"
  shows "mitigates antecedent \<and> indicatesIntensity consequent"
  using assms by blast

lemma unwilled_total_loss_of_reason_excuses:
  fixes unwilled totalLoss whollyInvoluntary voluntary culpable :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "unwilled a"
    "totalLoss a"
    "\<forall> x. unwilled x \<longrightarrow> totalLoss x \<longrightarrow> whollyInvoluntary x"
    "\<forall> x. whollyInvoluntary x \<longrightarrow> \<not> voluntary x"
    "\<forall> x. culpable x \<longrightarrow> voluntary x"
  shows "\<not> culpable a"
proof -
  have lost: "whollyInvoluntary a" using assms by blast
  show ?thesis by (rule complete_involuntariness_excludes_sin[OF lost assms(4) assms(5)])
qed

lemma passion_can_coexist_with_deliberate_mortal_choice:
  fixes passion graveMatter deliberates consents mortal :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "passion a"
    "graveMatter a \<and> deliberates a \<and> consents a"
    "\<forall> x. graveMatter x \<longrightarrow> deliberates x \<longrightarrow> consents x \<longrightarrow> mortal x"
  shows "\<exists> x. passion x \<and> mortal x"
  using assms by blast

end
