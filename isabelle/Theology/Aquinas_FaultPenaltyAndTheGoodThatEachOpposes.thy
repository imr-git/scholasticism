theory Aquinas_FaultPenaltyAndTheGoodThatEachOpposes
  imports Aquinas_DefectsOfIntegrityAndDefectsInVoluntaryAction Participation_And_Attainment
begin

lemma the_structural_analogy_of_merit_and_reward_with_fault_and_penalty_needs_a_shared_ranking_of_their_ends:
  fixes merit reward fault penalty :: "'kind"
    and follows higher :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "follows reward merit \<and> follows penalty fault"
    "\<forall> x y. follows x y \<longrightarrow> higher x y"
  shows "higher reward merit \<and> higher penalty fault"
  using assms by blast

lemma a_comparison_of_substances_with_operations_yields_the_proposed_order_only_if_the_goods_lost_are_ranked_that_way:
  fixes fault penalty :: "'kind"
    and harmTo score :: "'kind \<Rightarrow> nat"
  assumes "harmTo fault < harmTo penalty"
    "\<forall> x y. harmTo x < harmTo y \<longrightarrow> score x < score y"
  shows "score fault < score penalty \<and> \<not> (score penalty \<le> score fault)"
  using assms by (meson not_le)

lemma treating_only_penalty_as_loss_of_the_end_and_only_fault_as_loss_of_order_would_make_the_two_losses_exclusive:
  fixes fault penalty :: "'kind"
    and losesEnd losesOrder :: "'kind \<Rightarrow> bool"
  assumes "(losesEnd penalty \<and> \<not> losesOrder penalty) \<and> (losesOrder fault \<and> \<not> losesEnd fault)"
  shows "penalty \<noteq> fault \<and> \<not> (losesEnd penalty \<longrightarrow> losesOrder penalty)"
  using assms by metis

lemma a_penalty_chosen_as_a_lesser_loss_to_avert_fault_places_the_avoided_fault_higher_in_the_comparison:
  fixes fault penalty :: "'kind"
    and acceptedToAvert :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and gravity :: "'kind \<Rightarrow> nat"
  assumes "acceptedToAvert penalty fault"
    "\<forall> x y. acceptedToAvert x y \<longrightarrow> gravity x < gravity y"
  shows "gravity penalty < gravity fault \<and> penalty \<noteq> fault"
  using assms by (metis less_irrefl)

lemma knowledge_of_grammar_can_persist_while_a_speaker_voluntarily_uses_it_badly:
  fixes speaker sufferer :: "'person"
    and skilled speaksWell misuses suffers :: "'person \<Rightarrow> bool"
  assumes "skilled speaker \<and> \<not> speaksWell speaker"
    "misuses speaker"
    "suffers sufferer \<and> \<not> misuses sufferer"
  shows "(skilled speaker \<and> misuses speaker) \<and> (\<not> (\<forall> p. skilled p \<longrightarrow> speaksWell p) \<and> \<not> (\<forall> p. suffers p \<longrightarrow> misuses p))"
  using assms by blast

lemma loss_of_a_creatures_attainment_of_the_uncreated_good_does_not_remove_or_change_that_good:
  fixes god target enjoyment :: "'kind"
    and supreme :: "'kind \<Rightarrow> bool"
    and enjoys :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and retainedByCreature :: "'kind \<Rightarrow> bool"
  assumes "supreme god"
    "supreme target"
    "\<forall> x y. supreme x \<longrightarrow> supreme y \<longrightarrow> x = y"
    "enjoys enjoyment target"
    "enjoyment \<noteq> god"
    "\<not> retainedByCreature enjoyment"
  shows "(target = god \<and> supreme target) \<and> ((\<not> retainedByCreature enjoyment \<and> enjoyment \<noteq> target) \<and> \<not> supreme enjoyment)"
  using the_unique_supreme_object_can_be_attained_by_a_distinct_good[where god=god and target=target and enjoyment=enjoyment and supreme=supreme and enjoys=enjoys] assms by metis

lemma a_justly_imposed_loss_and_a_disordered_willing_have_different_relations_to_the_divine_good:
  fixes fault penalty :: "'kind"
    and directlyOpposes losesParticipation justlyImposed :: "'kind \<Rightarrow> bool"
    and gravity :: "'kind \<Rightarrow> nat"
  assumes "directlyOpposes fault"
    "losesParticipation penalty \<and> justlyImposed penalty"
    "\<forall> x. justlyImposed x \<longrightarrow> \<not> directlyOpposes x"
    "\<forall> x y. directlyOpposes x \<longrightarrow> losesParticipation y \<longrightarrow> \<not> directlyOpposes y \<longrightarrow> gravity y < gravity x"
  shows "(directlyOpposes fault \<and> \<not> directlyOpposes penalty) \<and> gravity penalty < gravity fault"
  using assms by blast

lemma a_penalty_that_follows_fault_need_not_be_the_end_for_which_the_fault_was_chosen:
  fixes fault penalty :: "'kind"
    and follows intendedFor averts :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "follows penalty fault"
    "\<not> intendedFor fault penalty \<and> averts penalty fault"
  shows "(follows penalty fault \<and> averts penalty fault) \<and> \<not> (\<forall> x y. follows y x \<longrightarrow> intendedFor x y)"
  using assms by blast

lemma a_subjects_completed_good_use_may_be_a_higher_perfection_of_that_subject_than_possessing_its_capacity:
  fixes capacity operation :: "'kind"
    and perfectsAgent :: "'kind \<Rightarrow> bool"
    and rank :: "'kind \<Rightarrow> nat"
  assumes "perfectsAgent capacity \<and> perfectsAgent operation"
    "rank capacity < rank operation"
  shows "(perfectsAgent capacity \<and> perfectsAgent operation) \<and> (operation \<noteq> capacity \<and> \<not> (rank operation \<le> rank capacity))"
  using assms by auto

lemma one_can_be_deprived_of_attaining_an_end_and_also_of_the_order_of_an_act_directed_to_it:
  fixes sufferer :: "'person"
    and act goal :: "'kind"
    and withdrawnFrom removedOrientation :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and dueEnd seeks :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "withdrawnFrom sufferer goal \<and> removedOrientation sufferer goal"
    "dueEnd act goal \<and> \<not> seeks act goal"
  shows "((withdrawnFrom sufferer goal \<and> removedOrientation sufferer goal) \<and> (dueEnd act goal \<and> \<not> seeks act goal)) \<and> \<not> (\<forall> p e. withdrawnFrom p e \<longrightarrow> \<not> removedOrientation p e)"
  using assms by blast

end
