theory Aquinas_LogicalConsequenceAndTheTimeOfDiscovery
  imports Aquinas_ManyContentsOfOneActOfUnderstanding
begin

lemma if_every_case_of_knowing_one_thing_through_another_were_discursive_then_knowing_in_the_word_would_be_discursive:
  fixes thing word :: "'kind"
    and through :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and discursive :: "'kind \<Rightarrow> bool"
  assumes "through thing word"
    "\<forall> x y. through x y \<longrightarrow> x \<noteq> y \<longrightarrow> discursive x"
    "thing \<noteq> word"
  shows "discursive thing \<and> \<not> (\<forall> x. \<not> discursive x)"
  using assms by blast

lemma superior_grasp_of_a_syllogisms_truth_transfers_the_achievement_without_necessarily_transferring_acquisition_from_ignorance:
  fixes conclusion :: "'kind"
    and humanReaches higherReaches previouslyUnknown acquiredByInference :: "'kind \<Rightarrow> bool"
  assumes "humanReaches conclusion"
    "\<forall> x. humanReaches x \<longrightarrow> higherReaches x"
    "\<not> previouslyUnknown conclusion"
    "\<forall> x. acquiredByInference x \<longrightarrow> previouslyUnknown x"
  shows "higherReaches conclusion \<and> \<not> acquiredByInference conclusion \<and> \<not> (\<forall> x. higherReaches x \<longrightarrow> acquiredByInference x)"
  using assms by blast

lemma the_argument_from_experience_depends_on_identifying_every_experiential_knowledge_with_the_acquisition_of_a_universal_from_repeated_memories:
  fixes event :: "'kind"
    and experienced acquiredFromMemories discursivelyLearned :: "'kind \<Rightarrow> bool"
  assumes "experienced event"
    "\<forall> x. experienced x \<longrightarrow> acquiredFromMemories x"
    "\<forall> x. acquiredFromMemories x \<longrightarrow> discursivelyLearned x"
  shows "discursivelyLearned event \<and> (\<exists> x. experienced x \<and> acquiredFromMemories x)"
  using assms by blast

lemma a_direct_disclosure_of_a_divine_truth_can_exclude_assembling_scattered_premises_and_progressing_from_a_common_account_to_its_application:
  fixes truth :: "'kind"
    and alreadyPresent assembled inferredFromCommon unknownAtStart :: "'kind \<Rightarrow> bool"
  assumes "alreadyPresent truth"
    "\<forall> x. alreadyPresent x \<longrightarrow> \<not> unknownAtStart x"
    "\<forall> x. assembled x \<longrightarrow> unknownAtStart x"
    "\<forall> x. inferredFromCommon x \<longrightarrow> unknownAtStart x"
  shows "\<not> assembled truth \<and> \<not> inferredFromCommon truth"
  using assms by blast

lemma grasping_the_first_principle_and_immediately_recognizing_each_valid_step_in_its_scope_covers_every_finite_stage_of_a_chain:
  fixes stepTerm :: "nat \<Rightarrow> 'kind"
    and validStep :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and seenAtFirst :: "'kind \<Rightarrow> bool"
  assumes "seenAtFirst (stepTerm 0)"
    "\<forall> n. validStep (stepTerm n) (stepTerm (n + 1))"
    "\<forall> x y. seenAtFirst x \<longrightarrow> validStep x y \<longrightarrow> seenAtFirst y"
  shows "\<forall> n. seenAtFirst (stepTerm n)"
  proof
  fix n
  show "seenAtFirst (stepTerm n)"
  proof (induction n)
    case 0 then show ?case using assms(1) by simp
  next
    case (Suc n)
    have "validStep (stepTerm n) (stepTerm (Suc n))" using assms(2) by simp
    with Suc.IH assms(3) show ?case by blast
  qed
qed

lemma a_conclusion_seen_in_its_principle_can_be_logically_dependent_without_becoming_known_later:
  fixes result :: "'kind"
    and follows seenInPrinciple unknownUntilInference humanLearnsLater :: "'kind \<Rightarrow> bool"
  assumes "follows result"
    "\<forall> p. follows p \<longrightarrow> seenInPrinciple p"
    "\<forall> p. seenInPrinciple p \<longrightarrow> \<not> unknownUntilInference p"
    "humanLearnsLater result"
  shows "(seenInPrinciple result \<and> humanLearnsLater result) \<and> \<not> unknownUntilInference result"
  using principles_contain_conclusions_without_acquisition_by_discourse[where follows=follows and seenInPrinciple=seenInPrinciple and unknownUntilInference=unknownUntilInference] assms by blast

lemma seeing_a_reflected_thing_at_the_same_time_as_its_image_excludes_the_strictly_later_stage_required_for_discourse:
  fixes image thing :: "'kind"
    and timeSeen :: "'kind \<Rightarrow> nat"
    and through :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "through thing image"
    "timeSeen thing = timeSeen image"
  shows "through thing image \<and> \<not> (timeSeen image < timeSeen thing)"
  using assms by auto

lemma validity_of_a_syllogism_and_a_knowers_prior_possession_of_its_conclusion_are_jointly_consistent:
  fixes premise conclusion beforehand newlyLearned :: "bool"
  assumes "premise \<longrightarrow> conclusion"
    "premise"
    "beforehand"
    "newlyLearned \<longrightarrow> \<not> beforehand"
  shows "(conclusion \<and> beforehand) \<and> \<not> newlyLearned"
  using assms by blast

lemma experience_of_a_present_fact_and_reception_of_another_through_a_holy_angel_leave_open_nondiscursive_knowledge_of_the_present_fact:
  fixes holy fallen :: "'person"
    and observed reported :: "'kind"
    and experienced knows instructed :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and goodWill :: "'person \<Rightarrow> bool"
    and communicates :: "'person \<Rightarrow> 'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and learnedByInduction :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "experienced fallen observed"
    "\<forall> a f. experienced a f \<longrightarrow> knows a f"
    "\<not> goodWill fallen"
    "goodWill holy"
    "instructed holy reported"
    "communicates holy fallen reported"
    "\<forall> h a f. instructed h f \<longrightarrow> communicates h a f \<longrightarrow> knows a f"
    "\<not> communicates holy fallen observed"
    "\<not> learnedByInduction fallen observed"
  shows "(knows fallen observed \<and> knows fallen reported \<and> observed \<noteq> reported) \<and> \<not> (\<forall> f. experienced fallen f \<longrightarrow> learnedByInduction fallen f)"
  using a_truth_known_by_experience_and_a_truth_disclosed_by_a_holy_angel_need_not_be_known_in_the_same_way[where holy=holy and fallen=fallen and observed=observed and reported=reported and experienced=experienced and knows=knows and taughtByGod=instructed and goodWill=goodWill and discloses=communicates] assms by blast

end
