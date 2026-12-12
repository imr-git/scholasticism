theory Objects_Of_Injurious_Speech_Disputed
  imports Kinds_Of_Departure_Disputed Faith_Blasphemy
begin

lemma an_injurious_intention_gives_a_volitional_description_of_the_speech_act:
  fixes aimsAtDishonor displaysMalevolence :: "'a \<Rightarrow> bool"
    and utterance :: "'a"
  assumes "aimsAtDishonor utterance"
    "\<forall> a. aimsAtDishonor a \<longrightarrow> displaysMalevolence a"
  shows "\<exists> a. aimsAtDishonor a \<and> displaysMalevolence a"
  using assms by blast

lemma mentioning_a_saint_rather_than_god_challenges_a_classification_by_the_immediate_addressee:
  fixes addressedToSaint addressedDirectlyToGod fitsImmediateObjectRule :: "'u \<Rightarrow> bool"
    and utterance :: "'u"
  assumes "addressedToSaint utterance"
    "\<not> addressedDirectlyToGod utterance"
    "\<forall> u. fitsImmediateObjectRule u \<longrightarrow> addressedDirectlyToGod u"
  shows "\<exists> u. addressedToSaint u \<and> \<not> fitsImmediateObjectRule u"
  using assms by blast

lemma the_proposed_threefold_list_includes_a_statement_with_a_creature_as_its_subject:
  fixes aboutCreature attributesWhatIsDivine listedForm :: "'u \<Rightarrow> bool"
    and claim :: "'u"
  assumes "aboutCreature claim"
    "attributesWhatIsDivine claim"
    "\<forall> u. attributesWhatIsDivine u \<longrightarrow> listedForm u"
  shows "\<exists> u. aboutCreature u \<and> listedForm u"
  using assms by blast

lemma paul_connects_the_speech_he_regrets_with_his_earlier_unbelief:
  fixes describedAsBlasphemy inUnbelief :: "'a \<Rightarrow> bool"
    and pastAct :: "'a"
  assumes "describedAsBlasphemy pastAct"
    "inUnbelief pastAct"
  shows "\<exists> a. describedAsBlasphemy a \<and> inUnbelief a"
  using assms by blast

lemma one_utterance_can_oppose_a_truth_and_express_a_hostile_intention:
  fixes deniesDivineGoodness seeksDishonor :: "'a \<Rightarrow> bool"
    and utterance :: "'a"
  assumes "deniesDivineGoodness utterance"
    "seeksDishonor utterance"
  shows "\<not> (\<forall> a. seeksDishonor a \<longrightarrow> \<not> deniesDivineGoodness a)"
  using assms by blast

lemma speech_about_a_saint_can_refer_indirectly_to_the_divine_work_in_that_person:
  fixes speaksAbout :: "'u \<Rightarrow> 'w \<Rightarrow> bool"
    and divineWork :: "'w \<Rightarrow> bool"
    and indirectlyConcernsGod :: "'u \<Rightarrow> bool"
    and speech :: "'u"
    and work :: "'w"
  assumes "speaksAbout speech work"
    "divineWork work"
    "\<forall> u w. speaksAbout u w \<longrightarrow> divineWork w \<longrightarrow> indirectlyConcernsGod u"
  shows "indirectlyConcernsGod speech"
  using assms by blast

lemma affirmation_and_negation_can_be_judged_by_a_single_body_of_knowledge:
  fixes judgedBy :: "'c \<Rightarrow> 'h"
    and positive negative :: "'c"
    and science :: "'h"
  assumes "positive \<noteq> negative"
    "judgedBy positive = science"
    "judgedBy negative = science"
  shows "\<exists> x y. x \<noteq> y \<and> judgedBy x = judgedBy y"
  using assms by metis

lemma treating_every_later_item_in_the_epistle_as_minor_would_classify_the_named_offense_as_minor:
  fixes inLaterList minor :: "'a \<Rightarrow> bool"
    and speech :: "'a"
  assumes "inLaterList speech"
    "\<forall> a. inLaterList a \<longrightarrow> minor a"
  shows "minor speech"
  using assms by blast

lemma failure_to_identify_a_corresponding_commandment_would_exclude_mortal_fault_under_the_objections_rule:
  fixes opposes :: "'a \<Rightarrow> 'c \<Rightarrow> bool"
    and mortal :: "'a \<Rightarrow> bool"
    and speech :: "'a"
  assumes "\<forall> a. mortal a \<longrightarrow> (\<exists> c. opposes a c)"
    "\<not> (\<exists> c. opposes speech c)"
  shows "\<not> mortal speech"
  using assms by blast

lemma a_case_of_sudden_speech_without_deliberation_challenges_an_unqualified_imputation:
  fixes hasWording deliberated fullyImputable :: "'a \<Rightarrow> bool"
    and outburst :: "'a"
  assumes "hasWording outburst"
    "\<not> deliberated outburst"
    "\<forall> a. fullyImputable a \<longrightarrow> deliberated a"
  shows "\<exists> a. hasWording a \<and> \<not> fullyImputable a"
  using assms by blast

lemma the_classification_in_leviticus_functions_as_a_textual_premise_for_a_comparison_of_gravity:
  fixes bearsAncientSanction treatedAsGrave :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "bearsAncientSanction act"
    "\<forall> a. bearsAncientSanction a \<longrightarrow> treatedAsGrave a"
  shows "treatedAsGrave act"
  using assms by blast

lemma the_presence_of_some_minor_items_in_a_list_need_not_make_every_item_minor:
  fixes laterItem minor :: "'a \<Rightarrow> bool"
    and light grave :: "'a"
  assumes "laterItem light \<and> minor light"
    "laterItem grave \<and> \<not> minor grave"
  shows "(\<exists> a. laterItem a \<and> minor a) \<and> \<not> (\<forall> a. laterItem a \<longrightarrow> minor a)"
  using assms by blast

lemma a_case_can_come_under_a_commandment_by_its_relation_to_the_good_the_commandment_protects:
  fixes wrongs protects :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and fallsUnder :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and speech precept :: "'a"
    and divineName :: "'g"
  assumes "wrongs speech divineName"
    "protects precept divineName"
    "\<forall> a c g. wrongs a g \<longrightarrow> protects c g \<longrightarrow> fallsUnder a c"
  shows "fallsUnder speech precept"
  using assms by blast

lemma suddenness_of_speech_and_awareness_of_its_meaning_are_different_conditions:
  fixes sudden graspsMeaning :: "'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "sudden first \<and> \<not> graspsMeaning first"
    "sudden second \<and> graspsMeaning second"
  shows "(\<exists> a. sudden a \<and> \<not> graspsMeaning a) \<and> \<not> (\<forall> a. sudden a \<longrightarrow> \<not> graspsMeaning a)"
  using assms by blast

lemma a_comparison_based_only_on_physical_damage_can_rank_homicide_above_injurious_speech:
  fixes harmsMore graverByDamage :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and homicide utterance :: "'a"
  assumes "harmsMore homicide utterance"
    "\<forall> a b. harmsMore a b \<longrightarrow> graverByDamage a b"
  shows "graverByDamage homicide utterance"
  using assms by blast

lemma calling_god_as_a_witness_to_a_falsehood_gives_the_objection_a_distinct_feature_of_perjury:
  fixes invokesDivineWitnessToFalsehood :: "'a \<Rightarrow> bool"
    and perjury utterance :: "'a"
  assumes "invokesDivineWitnessToFalsehood perjury"
    "\<not> invokesDivineWitnessToFalsehood utterance"
  shows "perjury \<noteq> utterance"
  using assms by auto

lemma a_universal_reading_of_the_superlative_in_the_gloss_would_exclude_another_greatest_kind:
  fixes absolutelyGreatest :: "'a \<Rightarrow> bool"
    and excuse utterance :: "'a"
  assumes "absolutelyGreatest excuse"
    "utterance \<noteq> excuse"
    "\<forall> a b. absolutelyGreatest a \<longrightarrow> absolutelyGreatest b \<longrightarrow> a = b"
  shows "\<not> absolutelyGreatest utterance"
  using assms by blast

lemma the_gloss_on_isaiah_supplies_a_general_comparison_of_faults_with_the_named_offense:
  fixes otherFault :: "'a \<Rightarrow> bool"
    and lighterThan :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and act blasphemy :: "'a"
  assumes "otherFault act"
    "\<forall> a. otherFault a \<longrightarrow> lighterThan a blasphemy"
  shows "\<exists> a. otherFault a \<and> lighterThan a blasphemy"
  using assms by blast

lemma comparison_by_effect_and_comparison_by_intended_object_can_reverse_a_ranking:
  fixes moreDamage graverObject :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and homicide utterance :: "'a"
  assumes "moreDamage homicide utterance"
    "graverObject utterance homicide"
    "\<forall> a b. graverObject a b \<longrightarrow> \<not> graverObject b a"
  shows "moreDamage homicide utterance \<and> \<not> graverObject homicide utterance"
  using assms by blast

lemma invoking_a_witness_to_false_words_does_not_entail_belief_that_the_witness_is_false:
  fixes invokesWitnessToFalsehood believesGodFalse :: "'a \<Rightarrow> bool"
    and oath :: "'a"
  assumes "invokesWitnessToFalsehood oath"
    "\<not> believesGodFalse oath"
  shows "\<not> (\<forall> a. invokesWitnessToFalsehood a \<longrightarrow> believesGodFalse a)"
  using assms by blast

lemma a_circumstance_that_aggravates_many_kinds_of_fault_is_not_an_alternative_kind_in_the_same_classification:
  fixes blasphemy excusedByAgent aggravated :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "blasphemy act"
    "excusedByAgent act"
    "\<forall> a. excusedByAgent a \<longrightarrow> aggravated a"
  shows "\<exists> a. blasphemy a \<and> aggravated a"
  using assms by blast

lemma a_deterrence_model_increasing_with_felt_punishment_would_predict_greater_restraint:
  fixes suffersMore moreRestrained :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and present future :: "'s"
  assumes "suffersMore future present"
    "\<forall> a b. suffersMore a b \<longrightarrow> moreRestrained a b"
  shows "moreRestrained future present"
  using assms by blast

lemma requiring_every_wrongful_utterance_to_acquire_new_demerit_would_exclude_it_in_the_final_state:
  fixes wrongfulSpeech accruesDemerit :: "'a \<Rightarrow> bool"
    and futureAct :: "'a"
  assumes "\<not> accruesDemerit futureAct"
    "\<forall> a. wrongfulSpeech a \<longrightarrow> accruesDemerit a"
  shows "\<not> wrongfulSpeech futureAct"
  using assms by blast

lemma literal_invariance_after_death_would_exclude_a_later_expression_absent_from_earthly_life:
  fixes presentInLife expressedAfterward :: "'e \<Rightarrow> bool"
    and expression :: "'e"
  assumes "\<not> presentInLife expression"
    "\<forall> x. expressedAfterward x \<longrightarrow> presentInLife x"
  shows "\<not> expressedAfterward expression"
  using assms by blast

lemma the_gloss_on_revelation_reads_the_speakers_as_afflicted_and_still_expressing_hostility:
  fixes experiencesAffliction speaksAgainst :: "'p \<Rightarrow> bool"
    and speaker :: "'p"
  assumes "experiencesAffliction speaker \<and> speaksAgainst speaker"
  shows "\<not> (\<forall> p. experiencesAffliction p \<longrightarrow> \<not> speaksAgainst p)"
  using assms by blast

lemma deterrence_by_a_consequence_requires_the_agent_to_regard_avoidance_as_possible:
  fixes expectsEscape deterredByProspect :: "'p \<Rightarrow> bool"
    and subjectOfCase :: "'p"
  assumes "\<not> expectsEscape subjectOfCase"
    "\<forall> p. deterredByProspect p \<longrightarrow> expectsEscape p"
  shows "\<not> deterredByProspect subjectOfCase"
  using assms by blast

lemma wrongful_expression_and_newly_acquired_demerit_are_distinct_when_the_state_of_meriting_has_ended:
  fixes expressesIllWill inStateOfMerit newDemerit :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "expressesIllWill act"
    "\<not> inStateOfMerit act"
    "\<forall> a. newDemerit a \<longrightarrow> inStateOfMerit a"
  shows "\<exists> a. expressesIllWill a \<and> \<not> newDemerit a"
  using assms by blast

lemma a_disposition_present_before_death_can_supply_the_ground_for_a_later_expression:
  fixes carriesDisposition canExpressLater :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "carriesDisposition person"
    "\<forall> p. carriesDisposition p \<longrightarrow> canExpressLater p"
  shows "\<exists> p. carriesDisposition p \<and> canExpressLater p"
  using assms by blast

end
