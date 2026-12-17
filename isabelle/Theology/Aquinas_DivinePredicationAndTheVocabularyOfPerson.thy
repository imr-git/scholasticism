theory Aquinas_DivinePredicationAndTheVocabularyOfPerson
  imports Aquinas_AWhatAndAThisInTheCategoryOfSubstance
begin

lemma a_word_absent_as_a_divine_title_would_be_forbidden_by_a_strictly_verbal_reading_of_dionysius:
  fixes personName :: "'kind"
    and attested permitted :: "'kind \<Rightarrow> bool"
  assumes "\<not> attested personName"
    "\<forall> n. permitted n \<longrightarrow> attested n"
  shows "\<not> permitted personName"
  using assms by auto

lemma the_theatrical_origin_of_a_word_would_force_metaphor_only_if_literal_use_required_the_features_of_the_mask:
  fixes god :: "'kind"
    and wearsMask hasPhysicalFace properlyNamed figurativelyNamed :: "'kind \<Rightarrow> bool"
  assumes "\<not> wearsMask god \<and> \<not> hasPhysicalFace god"
    "\<forall> x. properlyNamed x \<longrightarrow> wearsMask x \<or> hasPhysicalFace x"
    "properlyNamed god \<or> figurativelyNamed god"
  shows "\<not> properlyNamed god \<and> figurativelyNamed god"
  using assms by blast

lemma every_person_would_require_accidents_if_that_feature_of_created_hypostases_transferred_to_every_case:
  fixes god :: "'kind"
    and person hypostasis bearsAccident :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. person x \<longrightarrow> hypostasis x"
    "\<forall> x. hypostasis x \<longrightarrow> bearsAccident x"
    "\<not> bearsAccident god"
  shows "\<not> hypostasis god \<and> \<not> person god"
  using assms by auto

lemma the_earthly_restrictions_on_reason_individuation_and_substance_each_exclude_the_divine_case:
  fixes god :: "'kind"
    and rational individual substantial discursive material bearsAccident person :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. person x \<longrightarrow> rational x \<and> individual x \<and> substantial x"
    "\<forall> x. rational x \<longrightarrow> discursive x"
    "\<forall> x. individual x \<longrightarrow> material x"
    "\<forall> x. substantial x \<longrightarrow> bearsAccident x"
    "\<not> discursive god \<and> \<not> material god \<and> \<not> bearsAccident god"
  shows "(\<not> rational god \<and> \<not> individual god \<and> \<not> substantial god) \<and> \<not> person god"
  using assms by blast

lemma the_three_distinct_personal_names_of_the_quicumque_give_instances_against_a_ban_on_the_predication:
  fixes father son spirit :: "'kind"
    and personal :: "'kind \<Rightarrow> bool"
  assumes "personal father \<and> personal son \<and> personal spirit"
    "father \<noteq> son \<and> son \<noteq> spirit \<and> father \<noteq> spirit"
  shows "(\<exists> x y. personal x \<and> personal y \<and> x \<noteq> y) \<and> personal spirit \<and> \<not> (\<forall> p. \<not> personal p)"
  using assms by blast

lemma the_perfection_of_intellectual_subsistence_preserves_a_proper_use_while_excluding_the_creaturely_manner:
  fixes god :: "'person"
    and personName :: "'kind"
    and independent intellectual perfectMode personal :: "'person \<Rightarrow> bool"
    and pureName fromCreature :: "'kind \<Rightarrow> bool"
    and perfectionFits modeFits :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "independent god"
    "intellectual god"
    "\<forall> x. independent x \<longrightarrow> intellectual x \<longrightarrow> perfectMode x"
    "\<forall> x. perfectMode x \<longrightarrow> personal x"
    "\<forall> n. pureName n \<longrightarrow> perfectionFits n god"
    "\<forall> n. pureName n \<longrightarrow> fromCreature n"
    "\<forall> n. fromCreature n \<longrightarrow> \<not> modeFits n god"
    "pureName personName"
  shows "(perfectMode god \<and> personal god) \<and> (perfectionFits personName god \<and> \<not> modeFits personName god)"
  proof -
  have p: "perfectMode god \<and> personal god" by (rule person_applies_eminently_to_divine_subsistence[where god=god and independent=independent and intellectual=intellectual and perfectMode=perfectMode and personal=personal, OF assms(1-4)])
  have names: "\<forall> n. pureName n \<longrightarrow> perfectionFits n god \<and> \<not> modeFits n god" by (rule perfection_and_mode_of_signifying[where god=god and simpleName=pureName and fromCreature=fromCreature and thingFits=perfectionFits and modeFits=modeFits, OF assms(5-7)])
  show ?thesis using names assms(8) p by blast
qed

lemma a_faithful_translation_is_a_counterexample_to_requiring_the_original_sound_of_every_divine_name:
  fixes original translation :: "'kind"
    and sense :: "'kind \<Rightarrow> 'kind"
    and scripturalSound permissible :: "'kind \<Rightarrow> bool"
  assumes "sense translation = sense original"
    "permissible translation \<and> \<not> scripturalSound translation"
    "scripturalSound original"
  shows "translation \<noteq> original \<and> sense translation = sense original \<and> \<not> (\<forall> t. permissible t \<longrightarrow> scripturalSound t)"
  using assms by auto

lemma pauls_warning_about_profane_novelties_does_not_settle_every_new_doctrinal_expression:
  fixes persons gods :: "'kind"
    and explicitTerm contradicts :: "'kind \<Rightarrow> bool"
  assumes "\<not> explicitTerm persons"
    "\<not> explicitTerm gods"
    "\<not> contradicts persons"
    "contradicts gods"
  shows "((\<exists> t. \<not> explicitTerm t \<and> \<not> contradicts t) \<and> (\<exists> t. \<not> explicitTerm t \<and> contradicts t)) \<and> \<not> (\<forall> t. \<not> explicitTerm t \<longrightarrow> contradicts t)"
  using scriptural_silence_does_not_by_itself_explain_the_different_verdicts_on_two_plural_formulas[where persons=persons and gods=gods and explicit=explicitTerm and contradicts=contradicts, OF assms] assms(1,3) by blast

lemma the_dignity_of_rational_subsistence_extends_the_name_beyond_the_mask_and_beyond_an_ecclesiastical_office:
  fixes subject :: "'kind"
    and rationalSubsistent dignified personal masked holdsOffice :: "'kind \<Rightarrow> bool"
  assumes "rationalSubsistent subject"
    "\<forall> x. rationalSubsistent x \<longrightarrow> dignified x"
    "\<forall> x. rationalSubsistent x \<longrightarrow> dignified x \<longrightarrow> personal x"
    "\<not> masked subject \<and> \<not> holdsOffice subject"
  shows "personal subject \<and> \<not> (\<forall> x. personal x \<longrightarrow> masked x) \<and> \<not> (\<forall> x. personal x \<longrightarrow> holdsOffice x)"
  using assms by auto

lemma jeromes_acceptance_of_three_subsisting_persons_and_rejection_of_three_essences_distinguish_two_uses:
  fixes profession confusion :: "'kind"
    and usesWord permitted :: "'kind \<Rightarrow> bool"
  assumes "usesWord profession"
    "permitted profession"
    "usesWord confusion \<and> \<not> permitted confusion"
  shows "\<not> (\<forall> t. usesWord t \<longrightarrow> \<not> permitted t) \<and> \<not> (\<forall> t. usesWord t \<longrightarrow> permitted t)"
  using jeromes_profession_excludes_a_blanket_rejection_of_hypostasis[where profession=profession and affirmsHypostasis=usesWord and permissible=permitted, OF assms(1,2)] assms(3) by blast

lemma the_three_intellectual_and_subsistent_conditions_leave_material_individuation_and_discursive_thought_unrequired:
  fixes god :: "'kind"
    and intellectual incommunicable subsists discursive material bearsAccident :: "'kind \<Rightarrow> bool"
  assumes "intellectual god \<and> incommunicable god \<and> subsists god"
    "\<not> discursive god \<and> \<not> material god \<and> \<not> bearsAccident god"
  shows "\<not> (\<forall> x. intellectual x \<longrightarrow> discursive x) \<and> \<not> (\<forall> x. incommunicable x \<longrightarrow> material x) \<and> \<not> (\<forall> x. subsists x \<longrightarrow> bearsAccident x)"
  using assms by auto

lemma richards_incommunicable_existence_distinguishes_the_personal_condition_from_the_communicable_divine_nature:
  fixes father son :: "'person"
    and nature personalExistence :: "'person \<Rightarrow> 'kind"
  assumes "nature father = nature son"
    "father \<noteq> son"
    "\<forall> p q. personalExistence p = personalExistence q \<longrightarrow> p = q"
  shows "nature father = nature son \<and> personalExistence father \<noteq> personalExistence son \<and> \<not> (\<forall> p q. nature p = nature q \<longrightarrow> personalExistence p = personalExistence q)"
  using assms by blast

end
