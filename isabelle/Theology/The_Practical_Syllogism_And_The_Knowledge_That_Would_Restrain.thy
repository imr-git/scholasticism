theory The_Practical_Syllogism_And_The_Knowledge_That_Would_Restrain
  imports Moral_Ignorance The_Four_Causes_And_The_Middle_Fault_In_Gregory
begin

lemma treating_every_cause_as_a_positive_being_rules_out_the_causality_of_ignorance:
  fixes ignorance :: "'c"
    and positive causes :: "'c \<Rightarrow> bool"
  assumes "\<not> positive ignorance"
    "\<forall> c. causes c \<longrightarrow> positive c"
  shows "\<not> causes ignorance"
  using assms by blast

lemma a_lack_of_knowledge_can_remove_a_restraint_without_itself_being_a_positive_moving_power:
  fixes episode :: "'a"
    and lacksKnowledge losesRestraint directlyProduces incidental :: "'a \<Rightarrow> bool"
  assumes "lacksKnowledge episode \<and> \<not> directlyProduces episode"
    "\<forall> a. lacksKnowledge a \<longrightarrow> losesRestraint a"
    "\<forall> a. losesRestraint a \<longrightarrow> incidental a"
  shows "(incidental episode \<and> \<not> directlyProduces episode) \<and> \<not> (\<forall> a. incidental a \<longrightarrow> directlyProduces a)"
  using assms by blast

lemma placing_every_cause_on_the_side_of_turning_to_an_object_excludes_ignorance_only_if_ignorance_concerns_aversion_exclusively:
  fixes ignorance :: "'c"
    and concernsTurning concernsAversion cause :: "'c \<Rightarrow> bool"
  assumes "concernsAversion ignorance"
    "\<forall> c. concernsAversion c \<longrightarrow> \<not> concernsTurning c"
    "\<forall> c. cause c \<longrightarrow> concernsTurning c"
  shows "\<not> cause ignorance"
  using assms by blast

lemma removing_the_judgment_that_would_block_pursuit_of_an_object_can_explain_the_turning_to_that_object:
  fixes choice :: "'a"
    and knowledgeWouldPrevent ignorancePresent removesRestraint concernsPursuit :: "'a \<Rightarrow> bool"
  assumes "knowledgeWouldPrevent choice \<and> ignorancePresent choice"
    "\<forall> a. knowledgeWouldPrevent a \<longrightarrow> ignorancePresent a \<longrightarrow> removesRestraint a"
    "\<forall> a. removesRestraint a \<longrightarrow> concernsPursuit a"
  shows "(removesRestraint choice \<and> concernsPursuit choice) \<and> \<not> (\<forall> a. ignorancePresent a \<longrightarrow> \<not> concernsPursuit a)"
  using assms by blast

lemma the_wills_need_for_an_apprehended_object_excludes_a_wholly_unknown_object_of_choice:
  fixes item :: "'o"
    and knows :: "'o \<Rightarrow> 'r \<Rightarrow> bool"
    and wants :: "'o \<Rightarrow> bool"
  assumes "\<forall> r. \<not> knows item r"
    "\<forall> x. wants x \<longrightarrow> (\<exists> r. knows x r)"
  shows "\<not> wants item"
  using assms by blast

lemma knowing_an_object_as_pleasant_and_failing_to_recognize_its_wrongfulness_can_coexist_in_one_choice:
  fixes deed :: "'o"
    and pleasure wrongdoing :: "'r"
    and known :: "'o \<Rightarrow> 'r \<Rightarrow> bool"
    and wanted :: "'o \<Rightarrow> bool"
  assumes "known deed pleasure \<and> \<not> known deed wrongdoing"
    "\<forall> x. known x pleasure \<longrightarrow> wanted x"
  shows "(wanted deed \<and> pleasure \<noteq> wrongdoing) \<and> \<not> (\<forall> x r. wanted x \<longrightarrow> known x r)"
  using assms by metis

lemma augustines_correction_of_the_excerpt_from_free_choice_admits_human_faults_to_which_ignorance_contributes:
  fixes episode :: "'a"
    and throughIgnorance properlyBlamed faulty :: "'a \<Rightarrow> bool"
  assumes "throughIgnorance episode \<and> properlyBlamed episode"
    "\<forall> a. properlyBlamed a \<longrightarrow> faulty a"
  shows "(\<exists> a. throughIgnorance a \<and> faulty a) \<and> \<not> (\<forall> a. throughIgnorance a \<longrightarrow> \<not> faulty a)"
  using assms by blast

lemma the_practical_syllogism_needs_both_the_universal_rule_and_recognition_of_the_person_but_ignorance_is_causal_only_if_recognition_would_have_restrained_this_agent:
  fixes careful determined :: "'a"
    and ruleKnown fatherRecognized applies stillActsIfKnows recognitionWouldPrevent ignoranceCauses :: "'a \<Rightarrow> bool"
  assumes "ruleKnown careful \<and> fatherRecognized careful"
    "\<forall> a. ruleKnown a \<longrightarrow> fatherRecognized a \<longrightarrow> applies a"
    "\<not> fatherRecognized determined"
    "stillActsIfKnows determined"
    "\<forall> a. stillActsIfKnows a \<longrightarrow> \<not> recognitionWouldPrevent a"
    "\<forall> a. ignoranceCauses a \<longrightarrow> recognitionWouldPrevent a"
  shows "(applies careful \<and> \<not> fatherRecognized determined \<and> \<not> ignoranceCauses determined) \<and> \<not> (\<forall> a. \<not> fatherRecognized a \<longrightarrow> ignoranceCauses a)"
proof -
 note n = concomitant_ignorance_does_not_explain_the_choice[where stillActsIfKnows=stillActsIfKnows and knowledgeWouldPrevent=recognitionWouldPrevent and ignoranceCauses=ignoranceCauses and a=determined, OF assms(4-6)]
 from n assms(1-3) show ?thesis by blast
qed

end
