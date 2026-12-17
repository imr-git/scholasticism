theory Aquinas_PaternityAndTheIndividualSubjectNamed
  imports Aquinas_APrincipleOfOriginWithoutTemporalPriority
begin

lemma a_relational_name_would_fail_to_name_a_person_only_if_relational_signification_excluded_reference_to_a_subject:
  fixes fatherName :: "'kind"
    and relative namesSubject proper :: "'kind \<Rightarrow> bool"
  assumes "relative fatherName"
    "\<forall> n. relative n \<longrightarrow> \<not> namesSubject n"
    "\<forall> n. proper n \<longrightarrow> namesSubject n"
  shows "\<not> namesSubject fatherName \<and> \<not> proper fatherName"
  using assms by blast

lemma being_more_general_would_favor_generator_if_generality_were_always_the_measure_of_a_proper_name:
  fixes generator father :: "'kind"
    and applies :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and moreApt :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p. applies father p \<longrightarrow> applies generator p"
    "\<exists> p. applies generator p \<and> \<not> applies father p"
    "\<forall> n m. (\<forall> p. applies m p \<longrightarrow> applies n p) \<longrightarrow> (\<exists> p. applies n p \<and> \<not> applies m p) \<longrightarrow> moreApt n m"
  shows "moreApt generator father \<and> \<not> (\<forall> p. applies generator p \<longrightarrow> applies father p)"
  using assms by blast

lemma a_uniform_transfer_from_the_human_word_would_make_the_filiation_of_the_divine_word_merely_figurative:
  fixes human divine :: "'kind"
    and intellectual properlyBegotten :: "'kind \<Rightarrow> bool"
  assumes "intellectual human \<and> intellectual divine"
    "\<not> properlyBegotten human"
    "\<forall> p q. intellectual p \<longrightarrow> intellectual q \<longrightarrow> (properlyBegotten p \<longleftrightarrow> properlyBegotten q)"
  shows "\<not> properlyBegotten divine \<and> \<not> (\<forall> w. intellectual w \<longrightarrow> properlyBegotten w)"
  using the_analogy_with_a_human_word_carries_over_its_nonfiliation_only_under_a_uniformity_assumption[where humanWord=human and divineWord=divine and intellectual=intellectual and begotten=properlyBegotten, OF assms] assms(1,2) by blast

lemma requiring_a_distinct_essence_as_well_as_a_distinct_subject_would_make_created_generation_the_paradigm:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and perfectGeneration :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "son \<noteq> father"
    "nature son = nature father"
    "\<forall> p q. perfectGeneration p q \<longrightarrow> nature p \<noteq> nature q"
  shows "(son \<noteq> father \<and> nature son = nature father) \<and> \<not> perfectGeneration father son"
  using assms by metis

lemma the_psalms_vocative_my_father_has_a_speaker_and_a_personal_addressee:
  fixes speaker addressee son father :: "'kind"
    and invokesAsFather :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "invokesAsFather speaker addressee"
    "speaker = son \<and> addressee = father"
    "\<forall> p. \<not> invokesAsFather p p"
  shows "invokesAsFather son father \<and> son \<noteq> father"
  using assms by metis

lemma paternity_identifies_one_and_only_one_divine_subject_given_the_unique_source_of_filial_generation:
  fixes father son :: "'kind"
    and begets :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and paternal :: "'kind \<Rightarrow> bool"
  assumes "begets father son"
    "\<forall> p. begets p son \<longrightarrow> p = father"
    "\<forall> p. paternal p \<longleftrightarrow> begets p son"
  shows "(\<forall> p. paternal p \<longleftrightarrow> p = father) \<and> paternal father \<and> \<not> (\<exists> p. paternal p \<and> p \<noteq> father)"
  proof -
  note h = paternity_is_distinctive_of_the_father[where father=father and son=son and begets=begets and paternal=paternal, OF assms]
  have f: "paternal father" using h by simp
  have u: "\<forall>p. paternal p \<longrightarrow> p = father" using h by blast
  note o = one_father_excludes_an_additional_bearer_of_paternity[where father=father and paternity=paternal, OF f u]
  show ?thesis using h o by blast
qed

lemma the_name_father_can_designate_its_bearer_because_the_divine_relation_subsists:
  fixes fatherName :: "'kind"
    and denotesBearer namesOnlyProperty signifiesRelation :: "'kind \<Rightarrow> bool"
  assumes "denotesBearer fatherName"
    "\<forall> n. namesOnlyProperty n \<longrightarrow> \<not> denotesBearer n"
    "signifiesRelation fatherName"
  shows "(signifiesRelation fatherName \<and> denotesBearer fatherName) \<and> \<not> namesOnlyProperty fatherName"
  using a_name_designating_a_bearer_cannot_be_a_property_only_sign[where fatherName=fatherName and propertyOnly=namesOnlyProperty and designatesBearer=denotesBearer, OF assms(1,2)] assms by blast

lemma the_term_for_generation_as_completed_can_be_better_as_a_personal_name_than_a_more_extensive_term_for_the_act:
  fixes father generator :: "'kind"
    and marksCompletion marksAct preferredAsName :: "'kind \<Rightarrow> bool"
  assumes "marksCompletion father \<and> marksAct generator \<and> \<not> marksCompletion generator"
    "\<forall> n. preferredAsName n \<longleftrightarrow> marksCompletion n"
  shows "preferredAsName father \<and> \<not> preferredAsName generator \<and> father \<noteq> generator"
  using assms by blast

lemma subsistence_in_the_same_living_nature_supplies_the_difference_between_the_human_and_divine_words:
  fixes human word :: "'kind"
    and livingFrom expresses sharesNature generated changes subsists :: "'kind \<Rightarrow> bool"
  assumes "livingFrom word"
    "expresses word"
    "sharesNature word"
    "\<forall> p. livingFrom p \<longrightarrow> expresses p \<longrightarrow> sharesNature p \<longrightarrow> generated p"
    "\<not> changes word"
    "subsists word \<and> \<not> subsists human"
  shows "(generated word \<and> \<not> changes word \<and> subsists word) \<and> human \<noteq> word"
  using intelligible_proceeding_qualifies_as_living_generation_when_the_word_lives_by_the_same_nature[where word=word and livingFrom=livingFrom and expresses=expresses and sharesNature=sharesNature and generation=generated and changes=changes, OF assms(1-5)] assms(6) by blast

lemma the_same_numerical_form_satisfies_the_likeness_of_generation_more_fully_than_specific_agreement_alone:
  fixes father son parent child :: "'kind"
    and individualForm species :: "'kind \<Rightarrow> 'kind"
  assumes "individualForm father = individualForm son"
    "species parent = species child \<and> individualForm parent \<noteq> individualForm child"
    "\<forall> p q. individualForm p = individualForm q \<longrightarrow> species p = species q"
  shows "(individualForm father = individualForm son \<and> species father = species son) \<and> (\<exists> p q. species p = species q \<and> individualForm p \<noteq> individualForm q) \<and> \<not> (\<forall> p q. species p = species q \<longrightarrow> individualForm p = individualForm q)"
  using assms by blast

lemma the_explanatory_priority_of_divine_fatherhood_is_compatible_with_our_learning_the_word_first_from_human_fathers:
  fixes father human :: "'kind"
    and participates :: "'kind \<Rightarrow> bool"
    and namedFrom prior learnedBefore :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p. participates p \<longrightarrow> namedFrom p father"
    "\<forall> p q. namedFrom p q \<longrightarrow> prior q p"
    "participates human"
    "learnedBefore human father"
    "\<forall> p q. prior p q \<longrightarrow> \<not> prior q p"
  shows "(prior father human \<and> learnedBefore human father) \<and> \<not> (\<forall> p q. learnedBefore p q \<longrightarrow> prior p q)"
  proof -
  note e = ephesians_orders_every_participated_fatherhood_to_the_father_on_the_reading_of_the_contrary[where father=father and participated=participates and namedFrom=namedFrom and prior=prior, OF assms(1,2)]
  have h: "prior father human" using e assms(3) by blast
  show ?thesis using h assms(4,5) by blast
qed

end
