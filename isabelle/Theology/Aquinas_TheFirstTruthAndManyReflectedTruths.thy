theory Aquinas_TheFirstTruthAndManyReflectedTruths
  imports Aquinas_BeingIntelligibilityAndTheOrderOfDesire
begin

lemma a_requirement_of_discursive_composition_would_preclude_truth_in_the_simple_divine_act:
  fixes divineAct :: "'kind"
    and hasTruth joinsParts :: "'kind \<Rightarrow> bool"
  assumes "\<not> joinsParts divineAct"
    "\<forall> x. hasTruth x \<longrightarrow> joinsParts x"
  shows "\<not> hasTruth divineAct"
  using assms by auto

lemma an_essential_requirement_of_an_external_principle_would_exclude_the_first_principle_from_truth:
  fixes divineEssence :: "'kind"
    and isTrue :: "'kind \<Rightarrow> bool"
    and originatesFrom :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> y. \<not> originatesFrom divineEssence y"
    "\<forall> x. isTrue x \<longrightarrow> (\<exists> y. originatesFrom x y)"
  shows "\<not> isTrue divineEssence"
  using assms by auto

lemma transferring_the_source_of_a_true_report_to_the_fault_it_reports_produces_the_objection:
  fixes report :: "'person"
    and fault :: "'kind"
    and trueReport fromGod :: "'person \<Rightarrow> bool"
    and divineFaultCause :: "'kind \<Rightarrow> bool"
    and reports :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "trueReport report \<and> reports report fault"
    "\<forall> p. trueReport p \<longrightarrow> fromGod p"
    "\<forall> p d. fromGod p \<longrightarrow> reports p d \<longrightarrow> divineFaultCause d"
  shows "divineFaultCause fault"
  using assms by auto

lemma jesus_self_identification_as_truth_grounds_the_predication_for_the_divine_word:
  fixes speaker word :: "'person"
    and isWay isTruth isLife :: "'person \<Rightarrow> bool"
  assumes "speaker = word"
    "isWay speaker \<and> isTruth speaker \<and> isLife speaker"
  shows "isWay word \<and> isTruth word \<and> isLife word"
  using assms by auto

lemma identity_of_divine_being_and_understanding_yields_one_measure_for_every_created_being_and_knower:
  fixes god divineBeing understanding createdIntellect :: "'kind"
    and measures :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "god = divineBeing"
    "divineBeing = understanding"
    "\<forall> x. x \<noteq> god \<longrightarrow> measures understanding x"
    "createdIntellect \<noteq> god"
  shows "god = understanding \<and> measures god createdIntellect \<and> (\<forall> x. x \<noteq> god \<longrightarrow> measures god x)"
  using the_first_truth_measures_other_being[where god=god and divineBeing=divineBeing and understanding=understanding and measures=measures, OF assms(1-3)] assms(4) by blast

lemma the_simple_divine_act_can_judge_the_composite_content_of_a_true_sentence:
  fixes assertion :: "'kind"
    and fact :: "'person"
    and signifies :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and represented :: "'person \<Rightarrow> bool"
    and knownContent :: "'kind \<Rightarrow> bool"
    and discursive :: "bool"
  assumes "signifies assertion fact"
    "represented fact"
    "\<forall> p x. signifies p x \<longrightarrow> represented x \<longrightarrow> knownContent p"
    "\<not> discursive"
  shows "knownContent assertion \<and> \<not> discursive"
  using representation_of_the_reality_signified_can_reach_a_statement_without_copying_its_syntax[where statement=assertion and fact=fact and signifies=signifies and represented=represented and knownContent=knownContent, OF assms(1-3)] assms(4) by blast

lemma the_personal_origin_of_the_son_and_the_essential_agreement_of_being_with_understanding_can_coexist:
  fixes son father divineBeing divineUnderstanding :: "'kind"
    and fromAnother :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "fromAnother son father"
    "divineBeing = divineUnderstanding"
    "\<forall> x. \<not> fromAnother divineBeing x"
  shows "fromAnother son father \<and> \<not> (divineBeing \<noteq> divineUnderstanding) \<and> \<not> fromAnother divineBeing divineBeing"
  using assms by auto

lemma the_truth_of_a_judgment_about_a_fault_does_not_make_the_fault_divinely_caused:
  fixes actOfKnowing :: "'person"
    and defect :: "'kind"
    and apprehended divinelyCausedAct :: "'person \<Rightarrow> bool"
    and signifies :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and divinelyCausedDefect :: "'kind \<Rightarrow> bool"
  assumes "apprehended actOfKnowing \<and> signifies actOfKnowing defect"
    "\<forall> a. apprehended a \<longrightarrow> divinelyCausedAct a"
    "\<not> divinelyCausedDefect defect"
  shows "divinelyCausedAct actOfKnowing \<and> \<not> (\<forall> a d. divinelyCausedAct a \<longrightarrow> signifies a d \<longrightarrow> divinelyCausedDefect d)"
  using assms by auto

lemma placing_every_truth_above_the_human_mind_would_identify_every_truth_with_god:
  fixes god :: "'kind"
    and aTruth aboveMind :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. aTruth x \<longrightarrow> aboveMind x"
    "\<forall> x. aboveMind x \<longrightarrow> x = god"
  shows "\<forall> x. aTruth x \<longrightarrow> x = god"
  using assms by auto

lemma augustines_dilemma_establishes_a_divine_reality_before_equating_every_truth_with_it:
  fixes truthStandard :: "'kind"
    and above :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and isGod :: "'kind \<Rightarrow> bool"
  assumes "(\<exists> x. above x truthStandard \<and> isGod x) \<or> isGod truthStandard"
  shows "\<exists> x. isGod x"
  using assms by auto

lemma the_time_analogy_gives_one_standard_for_concurrent_objects_only_under_a_parallel_for_truth:
  fixes first second :: "'person"
    and atTime measuredByTruth :: "'person \<Rightarrow> 'kind"
    and now :: "'kind"
  assumes "atTime first = now \<and> atTime second = now"
    "\<forall> x y. atTime x = atTime y \<longrightarrow> measuredByTruth x = measuredByTruth y"
  shows "measuredByTruth first = measuredByTruth second"
  using assms by auto

lemma the_plural_truths_reading_of_the_psalm_supplies_a_distinction_among_human_truths:
  fixes earlier later :: "'kind \<Rightarrow> bool"
  assumes "(\<exists> x. earlier x \<and> \<not> later x) \<and> (\<exists> x. later x \<and> earlier x)"
  shows "\<exists> x y. x \<noteq> y \<and> earlier x \<and> earlier y"
  proof -
  obtain x where hx: "earlier x" "\<not> later x" using assms by blast
  obtain y where hy: "later y" "earlier y" using assms by blast
  have d: "x \<noteq> y" using hx(2) hy(1) by auto
  show ?thesis using d hx(1) hy(2) by blast
qed

lemma a_remedy_and_a_diagnostic_sign_depend_on_one_health_in_different_ways:
  fixes animal medicine urine :: "'kind"
    and bearsHealth :: "'kind \<Rightarrow> bool"
    and causesHealth signalsHealth :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "bearsHealth animal"
    "causesHealth medicine animal \<and> \<not> bearsHealth medicine"
    "signalsHealth urine animal \<and> \<not> bearsHealth urine"
  shows "(\<exists> x. causesHealth x animal \<and> \<not> bearsHealth x) \<and> (\<exists> y. signalsHealth y animal \<and> \<not> bearsHealth y) \<and> bearsHealth animal"
  using assms by auto

lemma one_face_can_ground_distinct_reflections_as_one_divine_measure_grounds_many_judgments:
  fixes face :: "'kind"
    and first second :: "'person"
    and mirrorOf :: "'person \<Rightarrow> 'kind"
    and reflects :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and image :: "'person \<Rightarrow> bool"
  assumes "mirrorOf first \<noteq> mirrorOf second"
    "image first \<and> image second"
    "\<forall> x. image x \<longrightarrow> reflects x face"
  shows "first \<noteq> second \<and> reflects first face \<and> reflects second face"
  proof -
  have d: "first \<noteq> second" using assms(1) by auto
  show ?thesis using many_created_judgments_one_divine_measure[where model=face and first=first and second=second and judgedBy=reflects and createdJudgment=image, OF d assms(2,3)] .
qed

lemma several_forms_can_depend_for_their_truth_on_one_intellectual_measure:
  fixes first second :: "'person"
    and sourceForm measureFor :: "'person \<Rightarrow> 'kind"
    and divineMeasure :: "'kind"
  assumes "sourceForm first \<noteq> sourceForm second"
    "\<forall> x. measureFor x = divineMeasure"
  shows "sourceForm first \<noteq> sourceForm second \<and> measureFor first = measureFor second"
  using assms by auto

lemma an_acquired_perfection_can_exceed_a_minds_previous_condition_without_being_a_higher_substance:
  fixes insight god :: "'kind"
    and perfectsMind subsisting superiorSimply :: "'kind \<Rightarrow> bool"
  assumes "perfectsMind insight \<and> \<not> subsisting insight"
    "\<forall> x. subsisting x \<longrightarrow> superiorSimply x \<longrightarrow> x = god"
  shows "(\<forall> x. subsisting x \<longrightarrow> superiorSimply x \<longrightarrow> x = god) \<and> \<not> (\<forall> x. perfectsMind x \<longrightarrow> subsisting x)"
  using assms by auto

lemma the_anselmian_time_analogy_applies_to_the_measure_of_things:
  fixes first second :: "'person"
    and measure :: "'person \<Rightarrow> 'kind"
    and divineMeasure :: "'kind"
  assumes "first \<noteq> second"
    "\<forall> x. measure x = divineMeasure"
  shows "first \<noteq> second \<and> measure first = measure second"
  using assms by auto

end
