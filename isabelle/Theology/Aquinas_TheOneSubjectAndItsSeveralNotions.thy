theory Aquinas_TheOneSubjectAndItsSeveralNotions
  imports Aquinas_WhatCreatedEffectsCanEstablishAboutDivinePersons
begin

lemma the_strict_verbal_rule_would_preclude_notions_as_it_previously_precluded_person:
  fixes notion concreteName :: "'kind"
    and expressed permitted :: "'kind \<Rightarrow> bool"
  assumes "\<not> expressed notion"
    "\<forall> n. permitted n \<longrightarrow> expressed n"
    "expressed concreteName"
  shows "\<not> permitted notion \<and> notion \<noteq> concreteName"
  using a_word_absent_as_a_divine_title_would_be_forbidden_by_a_strictly_verbal_reading_of_dionysius[where personName=notion and attested=expressed and permitted=permitted, OF assms(1,2)] assms(1,3) by blast

lemma the_dilemma_against_notions_requires_acts_to_be_predicable_of_every_essential_or_personal_term:
  fixes paternity :: "'kind"
    and admitted essential personal creates begets :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. admitted x \<longrightarrow> essential x \<or> personal x"
    "\<forall> x. essential x \<longrightarrow> creates x"
    "\<forall> x. personal x \<longrightarrow> begets x"
    "\<not> creates paternity \<and> \<not> begets paternity"
  shows "(\<not> essential paternity \<and> \<not> personal paternity) \<and> \<not> admitted paternity"
  using assms by blast

lemma simplicity_excludes_abstract_means_of_knowing_only_if_every_simple_subject_is_known_through_itself_by_the_observer:
  fixes father :: "'kind"
    and simple knownDirectly needsNotion :: "'kind \<Rightarrow> bool"
  assumes "simple father"
    "\<forall> x. simple x \<longrightarrow> knownDirectly x"
    "\<forall> x. knownDirectly x \<longrightarrow> \<not> needsNotion x"
  shows "knownDirectly father \<and> \<not> needsNotion father"
  using assms by auto

lemma the_three_damascene_properties_allow_personal_identification_when_each_has_its_proper_bearer:
  fixes father son spirit :: "'kind"
    and paternal filial processional :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p. paternal p \<longrightarrow> p = father"
    "\<forall> p. filial p \<longrightarrow> p = son"
    "\<forall> p. processional p \<longrightarrow> p = spirit"
    "father \<noteq> son \<and> father \<noteq> spirit \<and> son \<noteq> spirit"
  shows "(\<not> (\<exists> p. paternal p \<and> filial p)) \<and> (\<not> (\<exists> p. paternal p \<and> processional p)) \<and> \<not> (\<exists> p. filial p \<and> processional p)"
  using assms by metis

lemma a_formally_abstract_name_can_share_a_referent_with_a_concrete_name_without_answering_the_same_question:
  fixes fatherhood fatherName :: "'kind"
    and father :: "'person"
    and denotes :: "'kind \<Rightarrow> 'person"
    and marksForm marksSubsistent :: "'kind \<Rightarrow> bool"
  assumes "marksForm fatherhood \<and> marksSubsistent fatherName"
    "denotes fatherhood = father \<and> denotes fatherName = father"
    "\<not> marksForm fatherName"
  shows "(denotes fatherhood = denotes fatherName \<and> marksForm fatherhood \<and> marksSubsistent fatherName) \<and> \<not> (\<forall> x y. denotes x = denotes y \<longrightarrow> (marksForm x \<longleftrightarrow> marksForm y))"
  using the_abstract_and_the_concrete_can_mark_different_features_of_one_referent[where abstractName=fatherhood and concreteName=fatherName and god=father and denotes=denotes and marksForm=marksForm and marksSubsistent=marksSubsistent, OF assms(1,2)] assms(3) by blast

lemma distinct_correlative_termini_require_two_notions_in_the_father_while_the_subject_is_one:
  fixes father son spirit :: "'person"
    and begetting spirating :: "'kind"
    and knownBy :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and termOf :: "'kind \<Rightarrow> 'person"
  assumes "knownBy father begetting"
    "knownBy father spirating"
    "termOf begetting = son"
    "termOf spirating = spirit"
    "son \<noteq> spirit"
  shows "(\<exists> n m. knownBy father n \<and> knownBy father m \<and> n \<noteq> m) \<and> \<not> (\<forall> n m. knownBy father n \<longrightarrow> knownBy father m \<longrightarrow> n = m)"
  using distinct_notions_of_a_single_person[where father=father and begetting=begetting and spirating=spirating and knownBy=knownBy and termOf=termOf and son=son and spirit=spirit, OF assms] by blast

lemma the_common_spiration_and_the_private_paternity_supply_different_grounds_for_the_same_subject_to_be_principle:
  fixes father son spirit :: "'person"
    and paternity filiation spiration :: "'kind"
    and bears :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and ground :: "'person \<Rightarrow> 'person \<Rightarrow> 'kind"
  assumes "\<not> bears son paternity \<and> \<not> bears father filiation"
    "bears father spiration \<and> bears son spiration"
    "ground father son = paternity"
    "ground father spirit = spiration \<and> ground son spirit = spiration"
  shows "(ground father son \<noteq> ground father spirit \<and> ground father spirit = ground son spirit) \<and> \<not> (\<forall> p q. ground father p = ground father q)"
  using generation_and_common_spiration_distinguish_two_relative_grounds_of_being_a_principle[where father=father and son=son and spirit=spirit and paternity=paternity and filiation=filiation and spiration=spiration and bears=bears and ground=ground, OF assms] by blast

lemma specific_diversity_of_the_correlatives_cannot_be_explained_by_one_specific_inverse_relation:
  fixes filiation procession createdA createdB :: "'kind"
    and opposite :: "'kind \<Rightarrow> 'kind"
    and creatureRelation personalRelation :: "'kind \<Rightarrow> bool"
  assumes "\<forall> r s. opposite r = opposite s \<longrightarrow> r = s"
    "filiation \<noteq> procession"
    "creatureRelation createdA \<and> creatureRelation createdB"
    "\<forall> r. creatureRelation r \<longrightarrow> \<not> personalRelation r"
    "personalRelation filiation"
  shows "opposite filiation \<noteq> opposite procession \<and> \<not> creatureRelation filiation \<and> (\<exists> r. creatureRelation r \<and> \<not> personalRelation r)"
  using assms by blast

lemma the_content_of_an_abstract_property_can_be_understood_from_an_attested_concrete_name:
  fixes fatherName paternity :: "'kind"
    and occurs grounded :: "'kind \<Rightarrow> bool"
    and impliesContent :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "occurs fatherName \<and> \<not> occurs paternity"
    "impliesContent fatherName paternity"
    "\<forall> t c. occurs t \<longrightarrow> impliesContent t c \<longrightarrow> grounded c"
  shows "grounded paternity \<and> \<not> (\<forall> c. grounded c \<longrightarrow> occurs c)"
  using assms by blast

lemma real_identity_of_the_referent_does_not_transfer_every_act_to_an_abstract_personal_property:
  fixes property bearer :: "'kind"
    and denotes :: "'kind \<Rightarrow> 'person"
    and eternal saysGenerates :: "'kind \<Rightarrow> bool"
  assumes "denotes property = denotes bearer"
    "eternal property \<and> saysGenerates bearer \<and> \<not> saysGenerates property"
  shows "(eternal property \<and> denotes property = denotes bearer) \<and> \<not> (\<forall> x y. denotes x = denotes y \<longrightarrow> saysGenerates x \<longrightarrow> saysGenerates y)"
  using assms by metis

lemma two_abstract_accounts_of_the_same_simple_subject_do_not_entail_two_constitutive_parts:
  fixes father :: "'person"
    and paternity spiration :: "'kind"
    and applies :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and hasParts :: "'person \<Rightarrow> bool"
  assumes "applies paternity father \<and> applies spiration father \<and> paternity \<noteq> spiration"
    "\<not> hasParts father"
  shows "(\<exists> a b. applies a father \<and> applies b father \<and> a \<noteq> b) \<and> \<not> (\<forall> x a b. applies a x \<longrightarrow> applies b x \<longrightarrow> a \<noteq> b \<longrightarrow> hasParts x)"
  using assms by blast

end
