theory Aquinas_UnderstandingOneConclusionFromProximateAndFirstCauses
  imports Aquinas_TheFootWideSunTheTasteOfGallAndAFaultInDefinition
begin

lemma augustines_exclusion_of_an_understanding_which_falsifies_its_object_leaves_a_question_about_the_range_of_understood_truths:
  fixes one two :: "'mind"
    and surface cause :: "'feature"
    and trueOf :: "'feature \<Rightarrow> bool"
    and knows :: "'mind \<Rightarrow> 'feature \<Rightarrow> bool"
  assumes "\<forall> p f. knows p f \<longrightarrow> trueOf f"
    "knows one surface \<and> knows two surface"
    "knows two cause \<and> \<not> knows one cause"
  shows "(trueOf surface \<and> trueOf cause) \<and> one \<noteq> two \<and> \<not> (\<forall> f. knows one f \<longleftrightarrow> knows two f)"
  using assms by blast

lemma two_reports_can_both_equal_the_observed_value_while_differing_in_their_explanatory_resources:
  fixes one two :: "'mind"
    and report depth :: "'mind \<Rightarrow> nat"
    and observedValue :: "nat"
  assumes "report one = observedValue"
    "report two = observedValue"
    "depth one < depth two"
  shows "(report one = report two \<and> depth one < depth two) \<and> one \<noteq> two"
  using assms by (metis less_irrefl)

lemma difference_in_intellectual_performance_does_not_by_itself_imply_a_difference_of_species:
  fixes first second :: "'person"
    and species :: "'person \<Rightarrow> 'kind"
    and skill :: "'person \<Rightarrow> nat"
  assumes "species first = species second"
    "skill first < skill second"
  shows "first \<noteq> second \<and> \<not> (\<forall> x y. skill x < skill y \<longrightarrow> species x \<noteq> species y)"
  using assms by (metis less_irrefl)

lemma tracing_the_same_conclusion_through_a_proximate_cause_to_a_first_principle_gives_a_stricter_explanatory_reach:
  fixes novice expert :: "'person"
    and conclusion proximate first :: "'cause"
    and explains :: "'person \<Rightarrow> 'cause \<Rightarrow> 'cause \<Rightarrow> bool"
  assumes "explains novice conclusion proximate \<and> explains expert conclusion proximate"
    "explains expert proximate first"
    "\<forall> p x y z. explains p x y \<longrightarrow> explains p y z \<longrightarrow> explains p x z"
    "\<not> explains novice conclusion first"
  shows "(explains expert conclusion first \<and> \<not> explains novice conclusion first) \<and> novice \<noteq> expert \<and> \<not> (\<forall> p. explains p conclusion proximate \<longrightarrow> explains p conclusion first)"
  using assms by blast

lemma holding_the_intelligible_object_fixed_is_compatible_with_degrees_on_the_side_of_the_knower:
  fixes first second :: "'act"
    and objectOf :: "'act \<Rightarrow> 'content"
    and depth :: "'act \<Rightarrow> nat"
    and subject :: "'content"
  assumes "objectOf first = subject"
    "objectOf second = subject"
    "depth first < depth second"
  shows "(objectOf first = objectOf second \<and> first \<noteq> second) \<and> (depth first < depth second)"
  proof -
  have n: "depth first \<noteq> depth second" using assms by simp
  note h = one_truth_can_be_understood_with_different_degrees_of_clarity[where first=first and second=second and speciesOf=objectOf and clarity=depth and shared=subject, OF assms(1,2) n]
  show ?thesis using h assms by blast
qed

lemma unequal_availability_of_an_image_or_a_memory_can_affect_an_operation_even_with_a_common_intellectual_capacity:
  fixes one two :: "'person"
    and capacity :: "'person \<Rightarrow> nat"
    and retrieves reasonsNow :: "'person \<Rightarrow> bool"
  assumes "capacity one = capacity two"
    "retrieves one \<and> \<not> retrieves two"
    "retrieves one \<longrightarrow> reasonsNow one"
    "\<forall> p. reasonsNow p \<longrightarrow> retrieves p"
  shows "(reasonsNow one \<and> \<not> reasonsNow two) \<and> \<not> (\<forall> x y. capacity x = capacity y \<longrightarrow> (reasonsNow x \<longleftrightarrow> reasonsNow y))"
  using assms by blast

lemma both_judgments_can_be_true_under_one_measure_without_making_the_two_intellectual_acts_equally_perfect:
  fixes one two :: "'mind"
    and report depth :: "'mind \<Rightarrow> nat"
    and observedValue :: "nat"
  assumes "report one = observedValue"
    "report two = observedValue"
    "depth one < depth two"
  shows "report one = report two \<and> \<not> (\<forall> p q. report p = report q \<longrightarrow> depth p = depth q)"
  proof -
  note h = two_reports_can_both_equal_the_observed_value_while_differing_in_their_explanatory_resources[where one=one and two=two and report=report and depth=depth and observedValue=observedValue, OF assms]
  show ?thesis using h assms by (metis less_irrefl)
qed

lemma individually_diverse_forms_can_belong_to_one_species_when_individuation_follows_their_distinct_recipients:
  fixes one two :: "'person"
    and individualForm :: "'person \<Rightarrow> 'form"
    and kind :: "'form \<Rightarrow> 'species"
  assumes "individualForm one \<noteq> individualForm two"
    "kind (individualForm one) = kind (individualForm two)"
  shows "(\<exists> f g. f \<noteq> g \<and> kind f = kind g) \<and> one \<noteq> two \<and> \<not> (\<forall> f g. kind f = kind g \<longrightarrow> f = g)"
  using assms by metis

end
