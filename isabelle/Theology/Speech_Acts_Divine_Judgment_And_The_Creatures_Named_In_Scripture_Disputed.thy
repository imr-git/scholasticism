theory Speech_Acts_Divine_Judgment_And_The_Creatures_Named_In_Scripture_Disputed
  imports Shame_Conscience_And_The_Moral_Object_Of_Ridicule_Disputed Justice_And_Cursing
begin

lemma the_command_in_romans_depends_for_its_application_on_the_sense_given_to_cursing:
  fixes prohibitedByPaul withinSense lawful :: "'a \<Rightarrow> bool"
    and utterance :: "'a"
  assumes "withinSense utterance"
    "\<forall> a. withinSense a \<longrightarrow> prohibitedByPaul a"
    "\<forall> a. prohibitedByPaul a \<longrightarrow> \<not> lawful a"
  shows "\<not> lawful utterance"
  using assms by blast

lemma the_second_objection_joins_daniels_call_to_bless_with_jamess_teaching_about_the_same_mouth:
  fixes oughtBless mayCurseMaliciously :: "'p \<Rightarrow> bool"
    and speaker :: "'p"
  assumes "oughtBless speaker"
    "\<forall> p. oughtBless p \<longrightarrow> \<not> mayCurseMaliciously p"
  shows "\<not> mayCurseMaliciously speaker"
  using assms by blast

lemma the_third_objection_treats_every_occurrence_of_adverse_words_as_wishing_the_evil_it_names:
  fixes adverseWords wishesEvil charitable :: "'a \<Rightarrow> bool"
    and utterance :: "'a"
  assumes "adverseWords utterance"
    "\<forall> a. adverseWords a \<longrightarrow> wishesEvil a"
    "\<forall> a. charitable a \<longrightarrow> \<not> wishesEvil a"
  shows "\<not> charitable utterance"
  using assms by blast

lemma the_a_fortiori_argument_from_sirach_requires_a_comparison_between_its_two_targets:
  fixes mayCurse :: "'p \<Rightarrow> bool"
    and devil human :: "'p"
  assumes "\<not> mayCurse devil"
    "mayCurse human \<longrightarrow> mayCurse devil"
  shows "\<not> mayCurse human"
  using assms by blast

lemma the_gloss_on_numbers_blocks_judgment_where_the_intention_required_for_that_judgment_is_unknown:
  fixes knowsDisposition warranted :: "'c \<Rightarrow> bool"
    and hiddenMatter :: "'c"
  assumes "\<not> knowsDisposition hiddenMatter"
    "\<forall> c. warranted c \<longrightarrow> knowsDisposition c"
  shows "\<not> warranted hiddenMatter"
  using assms by blast

lemma the_examples_in_deuteronomy_and_kings_require_distinguishing_at_least_one_scriptural_use_from_a_malicious_wish:
  fixes foretells wishesHarm :: "'a \<Rightarrow> bool"
    and warning :: "'a"
  assumes "foretells warning"
    "\<not> wishesHarm warning"
  shows "\<not> (\<forall> a. foretells a \<longrightarrow> wishesHarm a)"
  using assms by (rule predicting_an_evil_and_wishing_it_are_distinct_acts_of_speech)

lemma romans_twelve_is_read_as_forbidding_a_malicious_intention_toward_the_neighbor:
  fixes willsHarm seeksNeighborsGood charitable :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "willsHarm act"
    "\<forall> a. willsHarm a \<longrightarrow> \<not> seeksNeighborsGood a"
    "\<forall> a. charitable a \<longrightarrow> seeksNeighborsGood a"
  shows "\<not> charitable act"
  using assms by (rule deliberately_willing_anothers_harm_conflicts_with_charitable_goodwill)

lemma the_same_intentional_qualification_carries_over_to_the_objection_from_james:
  fixes predictsLoss willsHarm withinProhibition :: "'a \<Rightarrow> bool"
    and warning :: "'a"
  assumes "predictsLoss warning"
    "\<not> willsHarm warning"
    "\<forall> a. withinProhibition a \<longrightarrow> willsHarm a"
  shows "predictsLoss warning \<and> \<not> withinProhibition warning"
  using assms by blast

lemma an_unwelcome_condition_ordered_to_amendment_can_be_considered_under_a_good_without_willing_harm_as_such:
  fixes aimsAt :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and act :: "'a"
    and amendment harmAsSuch :: "'e"
  assumes "aimsAt act amendment"
    "\<not> aimsAt act harmAsSuch"
  shows "amendment \<noteq> harmAsSuch"
  using assms by metis

lemma the_goodness_of_created_nature_and_the_blame_attaching_to_a_fault_are_distinct_respects:
  fixes blameworthyAsSuch :: "'r \<Rightarrow> bool"
    and nature fault :: "'r"
  assumes "\<not> blameworthyAsSuch nature"
    "blameworthyAsSuch fault"
  shows "nature \<noteq> fault"
  using assms by metis

lemma a_judgment_about_present_fault_does_not_supply_knowledge_of_final_reprobation:
  fixes knownPresentFault knownFinalJudgment :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "knownPresentFault person"
    "\<not> knownFinalJudgment person"
  shows "\<not> (\<forall> p. knownPresentFault p \<longrightarrow> knownFinalJudgment p)"
  using assms by blast

lemma inability_to_bear_personal_guilt_excludes_a_punitive_reading_directed_to_an_irrational_creature_itself:
  fixes bearsGuilt liableAsAgent :: "'b \<Rightarrow> bool"
    and creature :: "'b"
  assumes "\<not> bearsGuilt creature"
    "\<forall> b. liableAsAgent b \<longrightarrow> bearsGuilt b"
  shows "\<not> liableAsAgent creature"
  using assms by blast

lemma the_objection_from_created_nature_excludes_blaming_something_merely_for_being_created:
  fixes createdNature blameworthyAsCreated :: "'b \<Rightarrow> bool"
    and creature :: "'b"
  assumes "createdNature creature"
    "\<forall> b. createdNature b \<longrightarrow> \<not> blameworthyAsCreated b"
  shows "\<not> blameworthyAsCreated creature"
  using assms by blast

lemma gregorys_objection_about_a_day_turns_on_treating_the_day_itself_as_the_only_object_of_the_words:
  fixes pastTime ongoingTime addressSufficient :: "'t \<Rightarrow> bool"
    and day :: "'t"
  assumes "pastTime day \<or> ongoingTime day"
    "\<forall> t. pastTime t \<longrightarrow> \<not> addressSufficient t"
    "\<forall> t. ongoingTime t \<longrightarrow> \<not> addressSufficient t"
  shows "\<not> addressSufficient day"
  using assms by blast

lemma matthews_fig_tree_and_jobs_day_exemplify_two_different_relations_between_a_named_creature_and_a_human_meaning:
  fixes meaningOf :: "'x \<Rightarrow> 'm"
    and tree day :: "'x"
    and sign timeOfLife :: "'m"
  assumes "meaningOf tree = sign"
    "meaningOf day = timeOfLife"
    "sign \<noteq> timeOfLife"
  shows "tree \<noteq> day"
  using assms by metis

lemma a_lament_naming_gilboa_can_be_understood_through_the_loss_associated_with_that_place:
  fixes siteOf :: "'e \<Rightarrow> 'l"
    and lamented :: "'e \<Rightarrow> bool"
    and associatesWithLament :: "'l \<Rightarrow> bool"
    and event :: "'e"
    and place :: "'l"
  assumes "siteOf event = place"
    "lamented event"
    "\<forall> e. lamented e \<longrightarrow> associatesWithLament (siteOf e)"
  shows "associatesWithLament place"
  using assms by (rule the_biblical_reference_to_a_place_can_concern_what_happened_there)

end
