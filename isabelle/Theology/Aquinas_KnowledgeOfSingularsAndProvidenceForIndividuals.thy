theory Aquinas_KnowledgeOfSingularsAndProvidenceForIndividuals
  imports Aquinas_MaterialObjectsAndTheirPresenceInAnIntellect Lombard_Missions_And_Guardians_Arguments
begin

lemma restricting_intellect_to_universals_would_deprive_a_purely_intellectual_knower_of_access_to_a_singular_as_such:
  fixes intellectual knownAsSingular graspedUniversally :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. intellectual x \<longrightarrow> graspedUniversally x"
    "\<forall> x. knownAsSingular x \<longrightarrow> \<not> graspedUniversally x"
    "\<forall> x. knownAsSingular x \<longrightarrow> intellectual x"
  shows "\<not> (\<exists> x. knownAsSingular x)"
  using assms by blast

lemma an_immaterial_knower_is_barred_from_material_individuation_only_if_its_likeness_requires_natural_possession_of_the_same_matter:
  fixes materialIndividual known likeness :: "'kind \<Rightarrow> bool"
    and knowerMaterial :: "bool"
  assumes "\<not> knowerMaterial"
    "\<forall> x. known x \<longrightarrow> likeness x"
    "\<forall> x. materialIndividual x \<longrightarrow> likeness x \<longrightarrow> knowerMaterial"
  shows "\<forall> x. materialIndividual x \<longrightarrow> \<not> known x"
  using assms by blast

lemma a_finite_stock_of_exclusive_species_cannot_serve_arbitrarily_many_distinct_individuals:
  fixes objects forms :: "nat set" and assignment :: "nat \<Rightarrow> nat"
  assumes "finite forms" "finite objects" "card forms < card objects"
    "\<forall>x. x \<in> objects \<longrightarrow> assignment x \<in> forms"
  shows "\<not> (\<forall>x y. x \<in> objects \<longrightarrow> y \<in> objects \<longrightarrow> assignment x = assignment y \<longrightarrow> x = y)"
  using fewer_forms_than_distinguishable_objects_force_some_one_form_to_serve_for_two_different_objects[where objects=objects and forms=forms and representsBy=assignment] assms by blast

lemma a_commission_to_guard_an_individual_requires_knowledge_of_some_singular_object:
  fixes guard :: "'person"
    and person :: "'kind"
    and individual :: "'kind \<Rightarrow> bool"
    and guards knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "guards guard person \<and> individual person"
    "\<forall> g p. guards g p \<longrightarrow> knows g p"
  shows "knows guard person \<and> \<not> (\<forall> g p. individual p \<longrightarrow> \<not> knows g p)"
  using assms by blast

lemma one_guardian_can_know_two_individuals_as_its_charges_without_either_losing_individual_guardianship:
  fixes people elect guardians :: "nat"
    and assigned birth :: "nat \<Rightarrow> nat"
    and guards knows :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool"
  assumes "guardians = elect"
    "elect < people"
    "\<forall> p. p < people \<longrightarrow> assigned p < guardians"
    "\<forall> p t. p < people \<longrightarrow> birth p \<le> t \<longrightarrow> guards (assigned p) p t"
    "\<forall> g p t. guards g p t \<longrightarrow> knows g p t"
  shows "\<exists> p q g. p \<noteq> q \<and> knows g p (birth p) \<and> knows g q (birth q)"
  using a_guardian_for_each_soul_from_birth_is_compatible_with_two_people_having_the_same_guardian[where people=people and elect=elect and guardians=guardians and assigned=assigned and birth=birth and guards=guards] assms by blast

lemma providing_for_a_particular_deed_requires_cognition_of_the_particular_deed_being_administered:
  fixes minister :: "'person"
    and event :: "'kind"
    and singular :: "'kind \<Rightarrow> bool"
    and provides knowsHere :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "provides minister event \<and> singular event"
    "\<forall> a e. provides a e \<longrightarrow> knowsHere a e"
  shows "(\<exists> a e. singular e \<and> knowsHere a e) \<and> \<not> (\<forall> a e. singular e \<longrightarrow> \<not> provides a e)"
  using assms by blast

lemma an_angel_who_reports_a_particular_promise_must_discriminate_it_even_if_the_speaker_claims_a_mistake:
  fixes guardian :: "'person"
    and pledge :: "'kind"
    and reports distinguishes :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and calledMistake :: "'kind \<Rightarrow> bool"
  assumes "reports guardian pledge"
    "calledMistake pledge"
    "\<forall> a p. reports a p \<longrightarrow> distinguishes a p"
  shows "(calledMistake pledge \<and> distinguishes guardian pledge) \<and> \<not> (\<forall> p. calledMistake p \<longrightarrow> \<not> reports guardian p)"
  using assms by blast

lemma an_intellectual_mover_of_this_orbit_must_know_the_particular_motion_it_directs:
  fixes motion :: "'kind"
    and actualHere directedIntellectually knownByMover :: "'kind \<Rightarrow> bool"
  assumes "actualHere motion \<and> directedIntellectually motion"
    "\<forall> m. directedIntellectually m \<longrightarrow> knownByMover m"
  shows "(\<exists> m. actualHere m \<and> knownByMover m) \<and> \<not> (\<forall> m. actualHere m \<longrightarrow> \<not> knownByMover m)"
  using assms by blast

lemma the_same_eclipse_calculation_does_not_distinguish_the_occurrence_here_and_now_without_an_index_of_the_actual_situation:
  fixes actual elsewhere :: "'person"
    and calculation :: "'person \<Rightarrow> 'kind"
    and hereNow :: "'person \<Rightarrow> bool"
  assumes "calculation actual = calculation elsewhere"
    "hereNow actual \<and> \<not> hereNow elsewhere"
  shows "\<not> (\<exists>decide :: 'kind \<Rightarrow> bool. (decide (calculation actual) \<longleftrightarrow> hereNow actual) \<and> (decide (calculation elsewhere) \<longleftrightarrow> hereNow elsewhere))"
  using assms by metis

lemma one_discriminating_power_can_compare_white_with_sweet_even_when_neither_of_two_external_senses_spans_that_pair:
  fixes sight taste commonSense :: "'person"
    and white sweet :: "'kind"
    and registers :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and compares :: "'person \<Rightarrow> 'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "registers sight white \<and> \<not> registers sight sweet"
    "registers taste sweet \<and> \<not> registers taste white"
    "registers commonSense white \<and> registers commonSense sweet"
    "\<forall> p. compares p white sweet \<longleftrightarrow> (registers p white \<and> registers p sweet)"
  shows "compares commonSense white sweet \<and> \<not> compares sight white sweet \<and> \<not> compares taste white sweet"
  using assms by blast

lemma aristotles_argument_against_empedocles_tests_whether_the_blessed_god_would_have_to_be_ignorant_of_strife:
  fixes god mortal :: "'person"
    and containsStrife knowsStrife :: "'person \<Rightarrow> bool"
  assumes "containsStrife mortal \<and> \<not> containsStrife god"
    "\<forall> x. knowsStrife x \<longleftrightarrow> containsStrife x"
  shows "(knowsStrife mortal \<and> \<not> knowsStrife god) \<and> \<not> (knowsStrife mortal \<longrightarrow> knowsStrife god)"
  using assms by blast

lemma knowledge_of_two_individuals_of_one_nature_depends_on_the_representation_of_their_individuating_principles:
  fixes first second :: "'person"
    and individual singularly :: "'person \<Rightarrow> bool"
    and species nature individuator :: "'person \<Rightarrow> 'kind"
    and matter form :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "individual first \<and> individual second"
    "nature first = nature second"
    "individuator first \<noteq> individuator second"
    "\<forall> x. individual x \<longrightarrow> matter (species x) x \<and> form (species x) x"
    "\<forall> f x. matter f x \<longrightarrow> form f x \<longrightarrow> singularly x"
  shows "(singularly first \<and> singularly second) \<and> nature first = nature second \<and> first \<noteq> second"
  using impressed_species_disclose_individuating_features[where individual=individual and formOf=species and presentsMatter=matter and presentsForm=form and knownSingularly=singularly] assms by metis

lemma an_abstraction_that_discards_both_individual_indices_cannot_by_itself_recover_which_of_two_individuals_was_given:
  fixes first second :: "'person"
    and abstraction indexOf :: "'person \<Rightarrow> 'kind"
  assumes "abstraction first = abstraction second"
    "indexOf first \<noteq> indexOf second"
  shows "\<not> (\<exists>decode :: 'kind \<Rightarrow> 'kind. decode (abstraction first) = indexOf first \<and> decode (abstraction second) = indexOf second)"
  using a_common_characteristic_present_in_two_objects_cannot_alone_recover_a_different_proper_characteristic_for_each[where first=first and second=second and common=abstraction and proper=indexOf] assms by blast

lemma a_likeness_received_from_the_cause_of_both_form_and_matter_can_represent_an_individuating_condition_without_naturally_sharing_it:
  fixes species formFeature matterFeature :: "'kind"
    and represents :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and materiallyComposed :: "'kind \<Rightarrow> bool"
  assumes "represents species formFeature \<and> represents species matterFeature"
    "\<not> materiallyComposed species"
  shows "(represents species formFeature \<and> represents species matterFeature) \<and> \<not> (\<forall> f. represents f matterFeature \<longrightarrow> materiallyComposed f)"
  using assms by blast

lemma a_universal_means_with_indexed_individual_features_can_distinguish_two_singulars_without_two_exclusive_forms:
  fixes a b :: "'person"
    and commonForm :: "'kind"
    and applyTo :: "'kind \<Rightarrow> 'person \<Rightarrow> 'kind"
    and indexOf :: "'person \<Rightarrow> 'kind"
  assumes "applyTo commonForm a = indexOf a \<and> applyTo commonForm b = indexOf b"
    "indexOf a \<noteq> indexOf b"
  shows "(applyTo commonForm a \<noteq> applyTo commonForm b \<and> a \<noteq> b) \<and> \<not> (\<exists> value. value = indexOf a \<and> value = indexOf b)"
  using one_universal_means_can_supply_two_distinct_proper_answers_when_its_application_is_indexed_to_the_object[where first=a and second=b and medium=commonForm and applyTo=applyTo and proper=indexOf] assms by metis

end
