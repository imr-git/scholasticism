theory Aquinas_TheSingularSubjectOfRationalAction
  imports Lombard_Incarnation Aquinas_FourDirectionsOfTheTwoPersonalOrigins Lombard_Hypostasis_And_Nature_Arguments
begin

lemma a_definition_of_this_singular_would_be_excluded_if_person_functioned_as_a_proper_name:
  fixes personTerm :: "'kind"
    and singlesOut definable :: "'kind \<Rightarrow> bool"
  assumes "singlesOut personTerm"
    "\<forall> n. singlesOut n \<longrightarrow> \<not> definable n"
  shows "\<not> definable personTerm"
  using assms by auto

lemma the_individual_qualifier_is_redundant_in_one_restricted_sense_of_substance_and_empty_in_the_other:
  fixes primary secondary individual :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. primary x \<longrightarrow> individual x"
    "\<forall> x. secondary x \<longrightarrow> \<not> individual x"
  shows "(\<forall> x. (primary x \<and> individual x) \<longleftrightarrow> primary x) \<and> \<not> (\<exists> x. secondary x \<and> individual x)"
  using assms by auto

lemma a_rule_excluding_logical_intentions_from_real_definitions_would_disqualify_individual:
  fixes species individual person :: "'kind"
    and intention realDefinition :: "'kind \<Rightarrow> bool"
    and permitted :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "intention species \<and> intention individual"
    "realDefinition person"
    "\<forall> d t. realDefinition d \<longrightarrow> intention t \<longrightarrow> \<not> permitted t d"
  shows "\<not> permitted species person \<and> \<not> permitted individual person"
  using assms by auto

lemma a_person_without_an_intrinsic_principle_of_physical_motion_is_a_counterexample_to_the_narrow_definition:
  fixes subject :: "'kind"
    and personal internallyMobile natureInDefinition :: "'kind \<Rightarrow> bool"
  assumes "personal subject \<and> \<not> internallyMobile subject"
    "\<forall> x. natureInDefinition x \<longrightarrow> internallyMobile x"
  shows "\<not> natureInDefinition subject \<and> \<not> (\<forall> x. personal x \<longrightarrow> natureInDefinition x)"
  using assms by auto

lemma a_separated_soul_refutes_the_definition_if_individual_means_only_numerically_single:
  fixes soul :: "'kind"
    and single substantial rational person :: "'kind \<Rightarrow> bool"
  assumes "single soul \<and> substantial soul \<and> rational soul"
    "\<not> person soul"
  shows "\<not> (\<forall> x. single x \<longrightarrow> substantial x \<longrightarrow> rational x \<longrightarrow> person x)"
  using assms by auto

lemma individual_whitenesses_in_two_subjects_are_distinguished_through_their_subjects:
  fixes firstWhite secondWhite firstBody secondBody :: "'kind"
    and subject quality :: "'kind \<Rightarrow> 'kind"
  assumes "subject firstWhite = firstBody \<and> subject secondWhite = secondBody"
    "firstBody \<noteq> secondBody"
    "quality firstWhite = quality secondWhite"
  shows "firstWhite \<noteq> secondWhite \<and> \<not> (\<forall> a b. quality a = quality b \<longrightarrow> a = b)"
  using assms by metis

lemma the_rational_hypostasis_is_the_agent_to_whom_an_act_under_its_own_government_can_be_ascribed:
  fixes subject :: "'person"
    and act :: "'kind"
    and hypostasis rational governsActs person :: "'person \<Rightarrow> bool"
    and governs performs :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "hypostasis subject \<and> rational subject"
    "\<forall> p. rational p \<longrightarrow> governsActs p"
    "\<forall> p. hypostasis p \<longrightarrow> rational p \<longrightarrow> governsActs p \<longrightarrow> person p"
    "governs subject act"
    "\<forall> p a. governs p a \<longrightarrow> performs p a"
  shows "(person subject \<and> governsActs subject) \<and> (\<exists> p. person p \<and> performs p act)"
  proof -
  have h: "person subject \<and> governsActs subject" using person_as_rational_individual_substance[where hypostasis=hypostasis and rational=rational and governsActs=governsActs and person=person, OF assms(2,3)] assms(1) by blast
  show ?thesis using h assms(4,5) by blast
qed

lemma one_common_account_of_singular_subsistence_can_hold_of_two_different_individuals:
  fixes thisHuman thisHorse :: "'kind"
    and saidOf inSubject :: "'kind \<Rightarrow> bool"
  assumes "thisHuman \<noteq> thisHorse"
    "\<not> saidOf thisHuman \<and> \<not> inSubject thisHuman"
    "\<not> saidOf thisHorse \<and> \<not> inSubject thisHorse"
  shows "\<not> (\<forall> a b. (\<not> saidOf a \<and> \<not> inSubject a) \<longrightarrow> (\<not> saidOf b \<and> \<not> inSubject b) \<longrightarrow> a = b)"
  using assms by auto

lemma the_human_nature_assumed_by_the_word_does_not_supply_a_prior_independent_human_person:
  fixes assumedAsPrior subsistedApart :: "'person \<Rightarrow> bool"
    and assumedHumanity :: "bool"
  assumes "assumedHumanity"
    "\<forall> p. assumedAsPrior p \<longrightarrow> subsistedApart p"
    "\<forall> p. \<not> subsistedApart p"
  shows "assumedHumanity \<and> \<not> (assumedHumanity \<longrightarrow> (\<exists> p. assumedAsPrior p))"
  using assumption_excludes_an_antecedent_independent_person[where assumedAsPrior=assumedAsPrior and subsistedApartBefore=subsistedApart and humanityAssumed=assumedHumanity, OF assms] by blast

lemma restricting_substance_by_individual_picks_out_primary_substance_from_the_common_division:
  fixes substance primary secondary individual :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. substance x \<longleftrightarrow> primary x \<or> secondary x"
    "\<forall> x. primary x \<longrightarrow> individual x"
    "\<forall> x. secondary x \<longrightarrow> \<not> individual x"
  shows "\<forall> x. (substance x \<and> individual x) \<longleftrightarrow> primary x"
  using assms by blast

lemma a_proper_effect_can_make_an_unnamed_substantial_difference_recognizable:
  fixes simpleBody fiery hot dry :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. fiery x \<longrightarrow> hot x \<and> dry x"
    "\<forall> x. simpleBody x \<longrightarrow> hot x \<longrightarrow> dry x \<longrightarrow> fiery x"
  shows "\<forall> x. simpleBody x \<longrightarrow> (fiery x \<longleftrightarrow> hot x \<and> dry x)"
  using assms by blast

lemma nature_in_the_sense_of_specific_form_applies_beyond_the_moveable_things_of_physics:
  fixes subject :: "'kind"
    and hasSpecificForm essentialNature mobile :: "'kind \<Rightarrow> bool"
  assumes "hasSpecificForm subject"
    "\<forall> x. hasSpecificForm x \<longrightarrow> essentialNature x"
    "\<not> mobile subject"
  shows "essentialNature subject \<and> \<not> (\<forall> x. essentialNature x \<longrightarrow> mobile x)"
  using assms by auto

lemma present_separation_does_not_remove_the_souls_natural_aptitude_for_union_as_a_part:
  fixes soul :: "'kind"
    and separated rational substantial fittedForUnion properPart complete person :: "'kind \<Rightarrow> bool"
  assumes "separated soul \<and> rational soul \<and> substantial soul \<and> fittedForUnion soul"
    "\<forall> x. fittedForUnion x \<longrightarrow> properPart x"
    "\<forall> x. properPart x \<longrightarrow> \<not> complete x"
    "\<forall> x. person x \<longrightarrow> complete x"
  shows "(separated soul \<and> rational soul \<and> substantial soul) \<and> (properPart soul \<and> \<not> person soul)"
  using assms by blast

lemma lombard_and_aquinas_apply_different_conditions_for_calling_a_separated_soul_a_person:
  fixes soul christSoul :: "'kind"
    and rational substantial apart joined master fit part whole doctor :: "'kind \<Rightarrow> bool"
  assumes "rational soul \<and> rational christSoul"
    "apart soul"
    "joined christSoul"
    "\<forall> x. joined x \<longrightarrow> \<not> apart x"
    "\<forall> x. rational x \<longrightarrow> (master x \<longleftrightarrow> apart x)"
    "substantial soul \<and> fit soul"
    "\<forall> x. fit x \<longrightarrow> part x"
    "\<forall> x. part x \<longrightarrow> \<not> whole x"
    "\<forall> x. doctor x \<longrightarrow> whole x"
  shows "(master soul \<and> \<not> doctor soul) \<and> \<not> master christSoul \<and> \<not> (\<forall> x. master x \<longleftrightarrow> doctor x)"
  using the_separated_soul_existing_on_its_own_and_christs_soul_personally_united_to_the_word_have_different_verdicts_in_lombards_account[where apartSoul=soul and christsSoul=christSoul and rational=rational and standingAlone=apart and personallyJoined=joined and calledPerson=master, OF assms(1-5)] present_separation_does_not_remove_the_souls_natural_aptitude_for_union_as_a_part[where soul=soul and separated=apart and rational=rational and substantial=substantial and fittedForUnion=fit and properPart=part and complete=whole and person=doctor] assms by blast

end
