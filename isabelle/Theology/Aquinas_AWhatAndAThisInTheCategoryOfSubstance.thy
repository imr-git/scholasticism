theory Aquinas_AWhatAndAThisInTheCategoryOfSubstance
  imports Aquinas_TheSingularSubjectOfRationalAction
begin

lemma two_terms_with_the_same_extension_on_rational_subjects_need_not_have_the_same_unrestricted_extension:
  fixes horse :: "'kind"
    and rational hypostasis personal :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. rational x \<longrightarrow> (hypostasis x \<longleftrightarrow> personal x)"
    "hypostasis horse \<and> \<not> personal horse"
  shows "(\<forall> x. rational x \<longrightarrow> (hypostasis x \<longleftrightarrow> personal x)) \<and> \<not> (\<forall> x. hypostasis x \<longleftrightarrow> personal x)"
  using assms by auto

lemma the_joint_use_of_two_plural_formulas_identifies_their_meaning_only_if_common_reference_suffices:
  fixes persons subsistences :: "'kind"
    and names sense :: "'kind \<Rightarrow> 'kind"
  assumes "names persons = names subsistences"
    "\<forall> x y. names x = names y \<longrightarrow> sense x = sense y"
  shows "sense persons = sense subsistences"
  using assms(2)[rule_format, of persons subsistences] assms(1) by blast

lemma the_composite_can_be_referred_to_under_what_it_is_and_under_the_description_of_this_particular:
  fixes essence hypostasis composite :: "'kind"
    and exampleOf sense :: "'kind \<Rightarrow> 'kind"
  assumes "exampleOf essence = composite \<and> exampleOf hypostasis = composite"
    "\<forall> x y. exampleOf x = exampleOf y \<longrightarrow> sense x = sense y"
  shows "exampleOf essence = exampleOf hypostasis \<and> sense essence = sense hypostasis"
  using assms(1) assms(2)[rule_format, of essence hypostasis] by auto

lemma boethiuss_attribution_of_subsistence_to_species_would_separate_it_from_person_and_hypostasis:
  fixes species :: "'kind"
    and subsists hypostasis person :: "'kind \<Rightarrow> bool"
  assumes "subsists species"
    "\<not> hypostasis species \<and> \<not> person species"
  shows "\<not> (\<forall> x. subsists x \<longrightarrow> hypostasis x) \<and> \<not> (\<forall> x. subsists x \<longrightarrow> person x)"
  using assms by auto

lemma assigning_the_names_to_matter_and_form_would_distinguish_both_from_the_personal_whole:
  fixes matter form whole :: "'kind"
    and hypostatic subsistence personal :: "'kind \<Rightarrow> bool"
  assumes "hypostatic matter \<and> subsistence form"
    "\<not> personal matter \<and> \<not> personal form"
    "personal whole"
  shows "(\<not> (\<forall> x. hypostatic x \<longrightarrow> personal x) \<and> \<not> (\<forall> x. subsistence x \<longrightarrow> personal x)) \<and> (whole \<noteq> matter \<and> whole \<noteq> form)"
  using assms by auto

lemma different_subsisting_subjects_can_answer_to_one_definition_of_what_they_are:
  fixes first second :: "'person"
    and whatIs :: "'person \<Rightarrow> 'kind"
    and commonDefinition :: "'kind"
  assumes "first \<noteq> second"
    "whatIs first = commonDefinition \<and> whatIs second = commonDefinition"
  shows "(\<exists> a b. a \<noteq> b \<and> whatIs a = whatIs b) \<and> \<not> (\<forall> a b. whatIs a = whatIs b \<longrightarrow> a = b)"
  using assms by metis

lemma one_personal_subject_can_be_described_as_subsisting_in_itself_bearing_accidents_and_instantiating_a_nature:
  fixes socrates :: "'person"
    and human color :: "'kind"
    and hypostasis rational person subsists :: "'person \<Rightarrow> bool"
    and instantiates bears :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p. person p \<longleftrightarrow> hypostasis p \<and> rational p"
    "\<forall> p. hypostasis p \<longrightarrow> subsists p"
    "person socrates"
    "instantiates socrates human"
    "bears socrates color"
  shows "(subsists socrates \<and> hypostasis socrates \<and> rational socrates) \<and> (\<exists> p. subsists p \<and> instantiates p human \<and> bears p color)"
  proof -
  have h: "subsists socrates \<and> hypostasis socrates \<and> rational socrates" using person_adds_rationality_to_hypostasis[where person=person and hypostasis=hypostasis and rational=rational and subsists=subsists, OF assms(1,2)] assms(3) by blast
  show ?thesis using h assms(4,5) by blast
qed

lemma a_restricted_grading_of_hypostases_by_rational_dignity_is_compatible_with_a_broader_lexical_extension:
  fixes human horse :: "'kind"
    and hypostasis rational restricted :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p. restricted p \<longleftrightarrow> hypostasis p \<and> rational p"
    "hypostasis human \<and> rational human \<and> hypostasis horse \<and> \<not> rational horse"
  shows "restricted human \<and> (hypostasis horse \<and> \<not> restricted horse) \<and> \<not> (\<forall> x. hypostasis x \<longrightarrow> restricted x)"
  using assms by blast

lemma a_translation_can_preserve_the_plural_subjects_without_transferring_plurality_to_the_essence:
  fixes latinSubsistences greekHypostases latinSubstance :: "'kind"
    and subsistent nature :: "'person"
    and sense :: "'kind \<Rightarrow> 'person"
  assumes "sense greekHypostases = subsistent"
    "sense latinSubsistences = sense greekHypostases"
    "sense latinSubstance = nature"
    "subsistent \<noteq> nature"
  shows "sense latinSubsistences = subsistent \<and> latinSubsistences \<noteq> latinSubstance"
  using translating_the_plural_hypostases_preserves_the_distinction_from_ousia[where latinPersons=latinSubsistences and greekHypostases=greekHypostases and latinSubstance=latinSubstance and subsistent=subsistent and nature=nature and sense=sense, OF assms] by auto

lemma common_flesh_and_bone_in_a_definition_do_not_include_this_individuals_designated_matter:
  fixes x y :: "'person"
    and speciesAccount designatedMatter :: "'person \<Rightarrow> 'kind"
  assumes "speciesAccount x = speciesAccount y"
    "designatedMatter x \<noteq> designatedMatter y"
  shows "x \<noteq> y \<and> \<not> (\<forall> a b. speciesAccount a = speciesAccount b \<longrightarrow> a = b)"
  using assms by auto

lemma an_individuals_subsistence_under_a_species_does_not_require_a_separately_subsisting_universal:
  fixes human socrates color :: "'kind"
    and instantiates bears :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and subsists :: "'kind \<Rightarrow> bool"
  assumes "instantiates socrates human"
    "subsists socrates \<and> bears socrates color"
    "\<not> subsists human"
  shows "(\<exists> p. instantiates p human \<and> subsists p \<and> bears p color) \<and> \<not> (\<forall> p s. instantiates p s \<longrightarrow> subsists p \<longrightarrow> subsists s)"
  using assms by auto

lemma one_composite_can_subsist_through_form_and_support_accidents_through_its_material_principle:
  fixes whole form matter :: "'kind"
    and actualizes supportsThrough :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and subsists bearer :: "'kind \<Rightarrow> bool"
  assumes "actualizes form whole"
    "supportsThrough whole matter"
    "\<forall> f x. actualizes f x \<longrightarrow> subsists x"
    "\<forall> x m. supportsThrough x m \<longrightarrow> bearer x"
    "\<not> bearer form"
  shows "(subsists whole \<and> bearer whole) \<and> whole \<noteq> form \<and> \<not> (\<forall> f x. actualizes f x \<longrightarrow> bearer f)"
  using assms by auto

end
