theory The_Gravity_Of_Ill_Will_And_The_Measure_Of_Spoken_Harm_Disputed
  imports Speech_Acts_Divine_Judgment_And_The_Creatures_Named_In_Scripture_Disputed
begin

lemma the_homily_attributed_to_augustine_establishes_a_minor_case_only_if_read_with_the_relevant_scope:
  fixes calledCurse lightFault mortal :: "'a \<Rightarrow> bool"
    and utterance :: "'a"
  assumes "calledCurse utterance"
    "lightFault utterance"
    "\<forall> a. lightFault a \<longrightarrow> \<not> mortal a"
  shows "\<not> (\<forall> a. calledCurse a \<longrightarrow> mortal a)"
  using assms by blast

lemma the_objection_from_a_light_movement_of_mind_depends_on_the_degree_of_deliberation:
  fixes graveKind deliberate fullyMortal :: "'a \<Rightarrow> bool"
    and utterance :: "'a"
  assumes "graveKind utterance"
    "\<not> deliberate utterance"
    "\<forall> a. fullyMortal a \<longrightarrow> deliberate a"
  shows "graveKind utterance \<and> \<not> fullyMortal utterance"
  using assms by (rule lack_of_deliberation_prevents_full_mortal_imputation)

lemma the_comparison_with_a_deed_cannot_make_every_speech_act_light_without_a_corresponding_comparison_of_instances:
  fixes wordGravity deedGravity threshold :: "nat"
  assumes "deedGravity < threshold"
    "wordGravity \<le> deedGravity"
  shows "wordGravity < threshold"
  using assms by arith

lemma the_pauline_warning_in_first_corinthians_is_joined_to_a_theological_condition_on_exclusion_from_the_kingdom:
  fixes excludedFromKingdom mortal :: "'c \<Rightarrow> bool"
    and caseInText :: "'c"
  assumes "excludedFromKingdom caseInText"
    "\<forall> c. excludedFromKingdom c \<longrightarrow> mortal c"
  shows "mortal caseInText"
  using assms by blast

lemma the_collective_reply_qualifies_the_general_gravity_by_the_smallness_of_the_evil_or_the_speakers_inadvertence:
  fixes slightMatter lacksPurpose canBeLight :: "'c \<Rightarrow> bool"
    and caseInPoint :: "'c"
  assumes "slightMatter caseInPoint \<or> lacksPurpose caseInPoint"
    "\<forall> c. slightMatter c \<longrightarrow> canBeLight c"
    "\<forall> c. lacksPurpose c \<longrightarrow> canBeLight c"
  shows "canBeLight caseInPoint"
  using assms by blast

lemma the_reading_of_jude_needs_a_distinction_between_a_term_used_for_blasphemy_and_its_extension_to_every_curse:
  fixes calledCurse blasphemy :: "'a \<Rightarrow> bool"
    and caseInText otherCase :: "'a"
  assumes "blasphemy caseInText"
    "calledCurse caseInText"
    "calledCurse otherCase"
    "\<not> blasphemy otherCase"
  shows "(\<exists> a. calledCurse a \<and> blasphemy a) \<and> \<not> (\<forall> a. calledCurse a \<longrightarrow> blasphemy a)"
  using assms by blast

lemma the_comparison_attributed_to_chrysostom_requires_agreement_on_the_respect_being_compared:
  fixes utterance deed detraction :: "nat"
  assumes "utterance = deed"
    "detraction < deed"
  shows "detraction < utterance"
  using assms by arith

lemma the_comparison_between_a_cause_and_a_sign_depends_on_the_utterance_having_causal_force:
  fixes merelyReports bringsAbout :: "'a \<Rightarrow> bool"
    and news :: "'a"
  assumes "merelyReports news"
    "\<not> bringsAbout news"
  shows "\<not> (\<forall> a. merelyReports a \<longrightarrow> bringsAbout a)"
  using assms by blast

lemma a_permissible_use_of_adverse_words_distinguishes_the_broad_expression_from_detraction_as_a_wrong:
  fixes adverseWords formalDetraction permissible :: "'a \<Rightarrow> bool"
    and justWarning :: "'a"
  assumes "adverseWords justWarning"
    "permissible justWarning"
    "\<forall> a. formalDetraction a \<longrightarrow> \<not> permissible a"
  shows "adverseWords justWarning \<and> \<not> formalDetraction justWarning"
  using assms by blast

lemma an_attack_on_creation_as_creation_has_a_different_formal_object_from_a_judgment_about_fault:
  fixes targetsDivineWork :: "'r \<Rightarrow> bool"
    and asCreated asFault :: "'r"
  assumes "targetsDivineWork asCreated"
    "\<not> targetsDivineWork asFault"
  shows "asCreated \<noteq> asFault"
  using assms by metis

lemma two_acts_can_agree_in_ill_will_while_differing_in_whether_the_external_loss_occurred:
  fixes willsInjury causedLoss :: "'a \<Rightarrow> bool"
    and wish act :: "'a"
  assumes "willsInjury wish"
    "willsInjury act"
    "\<not> causedLoss wish"
    "causedLoss act"
  shows "willsInjury wish \<and> willsInjury act \<and> wish \<noteq> act"
  using assms by metis

lemma restricting_the_causal_argument_to_commands_leaves_the_optative_case_separate:
  fixes command causalArgumentApplies wishOnly :: "'a \<Rightarrow> bool"
    and expression :: "'a"
  assumes "wishOnly expression"
    "\<forall> a. wishOnly a \<longrightarrow> \<not> command a"
    "\<forall> a. causalArgumentApplies a \<longrightarrow> command a"
  shows "\<not> causalArgumentApplies expression"
  using assms by blast

end
