theory Aquinas_SupplementConscienceAndEvidence
  imports Aquinas_SupplementIntegrityAndSuffering Lombard_Resurrection_Memory_And_Suffrages_Arguments
begin

lemma a_forgotten_past_deed_is_unavailable_if_present_sense_and_existing_memory_exhaust_every_source:
  fixes deed :: "'kind"
    and past sensed retained known :: "'kind \<Rightarrow> bool"
  assumes "past deed \<and> \<not> retained deed"
    "\<forall> x. past x \<longrightarrow> \<not> sensed x"
    "\<forall> x. known x \<longrightarrow> sensed x \<or> retained x"
  shows "\<not> known deed"
  using assms by auto

lemma removing_guilt_blocks_reading_the_deed_only_if_it_erases_every_possible_trace_in_conscience:
  fixes deed :: "'kind"
    and guilt stain trace readable :: "'kind \<Rightarrow> bool"
  assumes "\<not> guilt deed \<and> \<not> stain deed"
    "\<forall> x. trace x \<longrightarrow> guilt x \<or> stain x"
    "\<forall> x. readable x \<longrightarrow> trace x"
  shows "\<not> readable deed"
  using assms by auto

lemma the_conclusion_from_perfect_charity_to_no_memory_depends_on_sorrow_following_recall_in_every_state:
  fixes memory charity sorrow :: "bool"
  assumes "charity"
    "charity \<longrightarrow> memory \<longrightarrow> sorrow"
    "\<not> sorrow"
  shows "\<not> memory"
  using assms by auto

lemma the_analogy_between_the_two_groups_needs_the_claim_that_knowledge_of_past_good_always_relaxes_pain:
  fixes damnedKnow relief blessedRecall :: "bool"
  assumes "damnedKnow \<longrightarrow> relief"
    "\<not> relief"
    "blessedRecall \<longrightarrow> damnedKnow"
  shows "\<not> damnedKnow \<and> \<not> blessedRecall"
  using assms by auto

lemma augustines_divine_recall_includes_a_deed_lost_to_ordinary_recollection:
  fixes deed :: "'kind"
    and sin forgotten recalled :: "'kind \<Rightarrow> bool"
  assumes "sin deed \<and> forgotten deed"
    "\<forall> x. sin x \<longrightarrow> recalled x"
  shows "\<exists> x. forgotten x \<and> recalled x"
  using assms by auto

lemma universal_judgment_and_complete_testimony_require_evidence_of_good_and_bad_deeds_alike:
  fixes good bad judged evidence :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. good x \<or> bad x \<longrightarrow> judged x"
    "\<forall> x. judged x \<longrightarrow> evidence x"
  shows "(\<forall> x. good x \<longrightarrow> evidence x) \<and> (\<forall> x. bad x \<longrightarrow> evidence x)"
  using assms by blast

lemma conscience_must_know_each_deed_on_which_it_is_called_to_testify_at_universal_judgment:
  fixes did tried testifies knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p d. did p d \<longrightarrow> tried p d"
    "\<forall> p d. tried p d \<longrightarrow> testifies p d"
    "\<forall> p d. testifies p d \<longrightarrow> knows p d"
  shows "\<forall> p d. did p d \<longrightarrow> knows p d"
  using assms by auto

lemma the_two_readings_of_the_opened_books_distinguish_norms_individual_deeds_and_the_judges_sentence:
  fixes plural singular :: "'kind"
    and firstDeeds secondDeeds :: "'kind \<Rightarrow> bool"
  assumes "firstDeeds singular \<and> \<not> firstDeeds plural"
    "secondDeeds plural \<and> \<not> secondDeeds singular"
  shows "(\<exists> b. firstDeeds b) \<and> (\<exists> b. secondDeeds b) \<and> \<not> (\<forall> b. firstDeeds b \<longleftrightarrow> secondDeeds b)"
  using assms by auto

datatype remembered_deed_case = LivingMerit | MortifiedMerit | UnforgivenSin | ForgivenSin
datatype evidence_of_deed = RewardTrace | IngratitudeTrace | LiabilityTrace | PenanceTrace

fun evidence_of :: "remembered_deed_case \<Rightarrow> evidence_of_deed" where
  "evidence_of LivingMerit = RewardTrace"
| "evidence_of MortifiedMerit = IngratitudeTrace"
| "evidence_of UnforgivenSin = LiabilityTrace"
| "evidence_of ForgivenSin = PenanceTrace"

lemma the_four_cases_of_past_action_retain_distinguishable_kinds_of_evidence_in_the_authors_account:
  shows "inj evidence_of \<and> evidence_of ForgivenSin \<noteq> evidence_of UnforgivenSin"
  proof
  show "inj evidence_of" by (rule injI, rename_tac a b, case_tac a, case_tac [!] b, simp_all)
  show "evidence_of ForgivenSin \<noteq> evidence_of UnforgivenSin" by simp
qed

lemma forgiven_sin_has_a_trace_distinct_from_the_liability_assigned_to_unforgiven_sin:
  shows "evidence_of ForgivenSin \<noteq> evidence_of UnforgivenSin"
  using the_four_cases_of_past_action_retain_distinguishable_kinds_of_evidence_in_the_authors_account by blast

lemma gratitude_for_pardon_can_involve_remembering_the_sin_while_glory_excludes_sorrow:
  fixes saint :: "'person"
    and celebrates recalls blessed sorrowful :: "'person \<Rightarrow> bool"
  assumes "celebrates saint"
    "\<forall> p. celebrates p \<longrightarrow> recalls p"
    "blessed saint"
    "\<forall> p. blessed p \<longrightarrow> \<not> sorrowful p"
  shows "recalls saint \<and> \<not> (\<forall> p. recalls p \<longrightarrow> sorrowful p)"
  using remembered_misery_can_explain_praise_without_renewing_the_affliction[where saint=saint and celebratesMercy=celebrates and recallsMisery=recalls and blessed=blessed and afflicted=sorrowful] assms by blast

lemma recalling_a_lost_good_can_increase_the_measure_of_grief_instead_of_reducing_it:
  fixes standing griefAtLoss :: "nat"
  assumes "0 < griefAtLoss"
  shows "standing < standing + griefAtLoss"
  using assms by arith

end
