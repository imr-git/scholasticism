theory Aquinas_PersonalPropertiesAndTheirSubsistingBearers
  imports Aquinas_FourOrdersForAppropriatingTheCommonPerfections
begin

lemma two_relations_in_one_father_and_one_relation_in_two_persons_preclude_a_bijection_of_incidence:
  fixes father son :: "'person"
    and paternity spiration :: "'kind"
    and borne :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "paternity \<noteq> spiration"
    "father \<noteq> son"
    "borne paternity father"
    "borne spiration father \<and> borne spiration son"
  shows "\<not> (\<forall> p r s. borne r p \<longrightarrow> borne s p \<longrightarrow> r = s) \<and> \<not> (\<forall> r p q. borne r p \<longrightarrow> borne r q \<longrightarrow> p = q)"
  using assms by blast

lemma aristotles_primary_containment_requires_distinct_terms_but_does_not_exhaust_the_senses_of_in:
  fixes relation person whole :: "'kind"
    and contained derivative :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "contained relation person"
    "\<forall> x. \<not> contained x x"
    "derivative whole whole"
  shows "relation \<noteq> person \<and> \<not> (\<forall> x y. derivative x y \<longrightarrow> contained x y)"
  using assms by metis

lemma the_opposed_licensing_of_generates_distinguishes_the_names_without_by_itself_distinguishing_the_reality:
  fixes father paternity :: "'kind"
    and denotes :: "'kind \<Rightarrow> 'person"
    and takesVerb :: "'kind \<Rightarrow> bool"
  assumes "takesVerb father \<and> \<not> takesVerb paternity"
    "\<forall> x y. denotes x = denotes y \<longrightarrow> takesVerb x \<longrightarrow> takesVerb y"
  shows "denotes father \<noteq> denotes paternity \<and> father \<noteq> paternity"
  using assms by metis

lemma a_simple_bearer_and_the_intrinsic_ground_by_which_he_is_father_cannot_count_as_two_reals:
  fixes father son :: "'person"
    and paternalReality bearerReality :: "'kind"
    and intrinsic :: "bool"
    and hasSon :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "intrinsic"
    "intrinsic \<longrightarrow> paternalReality = bearerReality"
    "hasSon father son"
    "father \<noteq> son"
  shows "paternalReality = bearerReality \<and> father \<noteq> son \<and> \<not> (\<forall> p q. hasSon p q \<longrightarrow> p = q)"
  using intrinsic_property_is_real_without_identifying_father_and_son[where father=father and son=son and propertyReality=paternalReality and bearerReality=bearerReality and intrinsic=intrinsic and hasRelative=hasSon] assms by blast

lemma a_reference_to_another_can_be_intrinsic_to_the_subsisting_divine_subject:
  fixes fatherhood propertyReality essenceReality personReality :: "'kind"
    and external refers subsists :: "'kind \<Rightarrow> bool"
  assumes "subsists fatherhood \<and> refers fatherhood"
    "\<forall> x. external x \<longrightarrow> \<not> subsists x"
    "propertyReality = essenceReality"
    "essenceReality = personReality"
  shows "(refers fatherhood \<and> \<not> external fatherhood) \<and> propertyReality = personReality"
  using a_merely_external_comparison_cannot_supply_the_intrinsic_subsistence_of_a_divine_person[where fatherhood=fatherhood and external=external and refers=refers and subsists=subsists] assms by metis

lemma signifying_a_real_intrinsic_property_as_a_form_allows_both_identity_and_being_in_the_person:
  fixes father :: "'person"
    and paternity :: "'kind"
    and reality :: "'person \<Rightarrow> 'kind"
    and signification :: "'kind \<Rightarrow> 'kind"
    and aForm inSubject :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and merelyVerbal :: "'kind \<Rightarrow> bool"
  assumes "aForm paternity father"
    "\<forall> x p. aForm x p \<longrightarrow> inSubject x p"
    "\<forall> x p. aForm x p \<longrightarrow> \<not> merelyVerbal x"
    "\<forall> x p. aForm x p \<longrightarrow> signification x = reality p"
  shows "(inSubject paternity father \<and> signification paternity = reality father) \<and> \<not> merelyVerbal paternity"
  using assms by blast

lemma the_reality_of_a_personal_property_and_the_shared_reality_of_common_spiration_answer_different_identity_questions:
  fixes father son :: "'person"
    and paternal spirative :: "'kind"
    and bears :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and sameReality :: "'person \<Rightarrow> 'kind"
    and common :: "'kind"
  assumes "bears paternal father \<and> \<not> bears paternal son"
    "bears spirative father \<and> bears spirative son"
    "sameReality father = common \<and> sameReality son = common"
  shows "(paternal \<noteq> spirative \<and> sameReality father = sameReality son) \<and> \<not> (\<forall> p. bears spirative p \<longrightarrow> p = father)"
  using assms by metis

lemma a_personal_property_can_determine_the_person_without_factoring_through_the_common_essence:
  fixes father son :: "'person"
    and nature mark :: "'person \<Rightarrow> 'kind"
  assumes "nature father = nature son"
    "mark father \<noteq> mark son"
  shows "(father \<noteq> son \<and> nature father = nature son) \<and> \<not> (\<exists> f. (\<forall> p. mark p = f (nature p)))"
  using personal_determination_does_not_factor_through_the_common_nature[where father=father and son=son and nature=nature and mark=mark, OF assms] assms by blast

lemma a_property_only_expression_cannot_be_the_grammatical_subject_of_the_notional_act:
  fixes father paternity :: "'kind"
    and signifies :: "'kind \<Rightarrow> 'person"
    and bearer accepts :: "'kind \<Rightarrow> bool"
  assumes "signifies father = signifies paternity"
    "bearer father \<and> \<not> bearer paternity"
    "\<forall> n. accepts n \<longleftrightarrow> bearer n"
  shows "(accepts father \<and> \<not> accepts paternity) \<and> \<not> (\<forall> n m. signifies n = signifies m \<longrightarrow> (accepts n \<longleftrightarrow> accepts m))"
  using sameness_of_the_reality_signified_does_not_make_distinct_modes_of_speaking_interchangeable[where god=father and essence=paternity and signifies=signifies and denotesBearer=bearer and properSubject=accepts, OF assms] by blast

end
