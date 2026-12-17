theory Degrees_Of_Prophecy
  imports Modes_Of_Prophetic_Knowledge
begin

lemma a_true_conditional_warning_need_not_be_an_unconditional_forecast:
  "\<exists>ruin :: bool \<Rightarrow> bool. (\<forall>persists. persists \<longrightarrow> ruin persists) \<and> \<not> (\<forall>persists. ruin persists)"
  proof (rule exI[where x=id], rule conjI)
  show "\<forall>persists. persists \<longrightarrow> id persists" by simp
  show "\<not> (\<forall>persists. id persists)"
  proof
    assume all: "\<forall>persists. id persists"
    from all have "id False" by (rule spec)
    then show False by simp
  qed
qed

lemma when_the_truth_is_the_same_a_clearer_manifestation_better_attains_the_end:
  fixes manifests :: "'m \<Rightarrow> 'p \<Rightarrow> bool"
    and clearer betterForEnd :: "'m \<Rightarrow> 'm \<Rightarrow> bool"
    and direct figurative :: "'m"
    and truth :: "'p"
  assumes "manifests direct truth"
    "manifests figurative truth"
    "clearer direct figurative"
    "\<forall> a b p. manifests a p \<longrightarrow> manifests b p \<longrightarrow> clearer a b \<longrightarrow> betterForEnd a b"
  shows "betterForEnd direct figurative"
  using assms by blast

lemma the_imaginative_mode_is_intermediate_between_two_kinds_of_disclosure:
  fixes above :: "'m \<Rightarrow> 'm \<Rightarrow> bool"
    and guidance image direct :: "'m"
  assumes "above image guidance"
    "above direct image"
    "\<forall> a b c. above a b \<longrightarrow> above b c \<longrightarrow> above a c"
  shows "above direct image \<and> above direct guidance"
  using assms by blast

lemma preeminence_overall_does_not_require_supremacy_in_every_particular:
  fixes excelsIn :: "'p \<Rightarrow> 'p \<Rightarrow> 'r \<Rightarrow> bool"
    and leadsOverall :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and moses other :: "'p"
    and respect :: "'r"
  assumes "excelsIn other moses respect"
    "leadsOverall moses other"
  shows "\<exists> p q. leadsOverall p q \<and> (\<exists> r. excelsIn q p r)"
  using assms by blast

lemma direct_vision_in_the_fulfilled_state_removes_both_senses_of_prophetic_distance:
  fixes imageMediated stillOnWay prophetic :: "'p \<Rightarrow> bool"
    and blessed :: "'p"
  assumes "\<not> imageMediated blessed"
    "\<not> stillOnWay blessed"
    "\<forall> p. prophetic p \<longrightarrow> imageMediated p \<or> stillOnWay p"
  shows "\<not> prophetic blessed"
  using assms by blast

lemma guidance_for_conduct_can_continue_after_a_stage_of_doctrinal_manifestation:
  fixes needsDirection suppliedDirection furtherArticle :: "'t \<Rightarrow> bool"
    and later :: "'t"
  assumes "needsDirection later"
    "\<forall> t. needsDirection t \<longrightarrow> suppliedDirection t"
    "\<not> furtherArticle later"
  shows "\<exists> t. suppliedDirection t \<and> \<not> furtherArticle t"
  using assms by blast

end
