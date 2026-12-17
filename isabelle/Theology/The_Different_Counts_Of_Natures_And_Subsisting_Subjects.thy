theory The_Different_Counts_Of_Natures_And_Subsisting_Subjects
  imports Being_And_Will
begin

lemma the_word_both_in_augustine_entails_two_subjects_only_if_its_two_names_designate_distinct_bearers:
  fixes god man :: "'n"
    and bearer :: "'n \<Rightarrow> 'p"
  assumes "god \<noteq> man"
    "\<forall> n k. n \<noteq> k \<longrightarrow> bearer n \<noteq> bearer k"
  shows "\<exists> p q. p = bearer god \<and> q = bearer man \<and> p \<noteq> q"
  using assms by blast

lemma different_answers_to_what_the_word_and_the_man_are_require_two_subjects_only_under_a_further_counting_rule:
  fixes divine human :: "'n"
    and subject :: "'n \<Rightarrow> 'p"
  assumes "divine \<noteq> human"
    "\<forall> n k. n \<noteq> k \<longrightarrow> subject n \<noteq> subject k"
  shows "subject divine \<noteq> subject human"
  using assms by blast

lemma christ_being_more_than_a_mere_man_does_not_yield_another_bearer_without_an_extra_premise:
  fixes christ :: "'p"
    and human divine :: "'n"
    and hasNature :: "'p \<Rightarrow> 'n \<Rightarrow> bool"
    and bearer :: "'n \<Rightarrow> 'p"
  assumes "hasNature christ human \<and> hasNature christ divine"
    "human \<noteq> divine"
    "\<forall> p a c. hasNature p a \<longrightarrow> hasNature p c \<longrightarrow> a \<noteq> c \<longrightarrow> bearer a \<noteq> bearer c"
  shows "bearer human \<noteq> bearer divine"
  using assms by blast

lemma what_the_father_is_and_is_not_supplies_two_descriptions_of_christ_without_yet_counting_subjects:
  fixes christ father :: "'p"
    and first second :: "'d"
    and applies :: "'p \<Rightarrow> 'd \<Rightarrow> bool"
  assumes "applies christ first \<and> applies christ second"
    "applies father first \<and> \<not> applies father second"
  shows "(applies christ first \<and> applies christ second) \<and> first \<noteq> second"
  using assms by blast

lemma sharing_the_fathers_divinity_and_bearing_humanity_can_be_predicated_of_one_and_the_same_son:
  fixes son father man :: "'p"
    and divine human :: "'p \<Rightarrow> bool"
  assumes "divine father \<and> divine son"
    "human man \<and> \<not> human father"
    "man = son"
  shows "(divine son \<and> human son) \<and> (divine father \<and> \<not> human father) \<and> son \<noteq> father"
  using assms by blast

lemma johns_one_in_the_trinity_gives_a_duality_in_christ_only_if_the_number_of_natures_always_fixes_the_unqualified_numeral:
  fixes trinity incarnation :: "'m"
    and natures numeral :: "'m \<Rightarrow> nat"
  assumes "numeral trinity = 1"
    "natures trinity = 1"
    "natures incarnation = 2"
    "numeral trinity = natures trinity \<longrightarrow> numeral incarnation = natures incarnation"
  shows "numeral incarnation = 2"
  using assms by metis

lemma the_same_subject_under_both_names_blocks_the_unqualified_incarnational_dual_despite_two_natures:
  fixes son man :: "'p"
    and divine human :: "'n"
    and abstractlyPredicated :: "'n \<Rightarrow> bool"
  assumes "son = man"
    "divine \<noteq> human"
    "abstractlyPredicated divine \<and> \<not> abstractlyPredicated human"
  shows "(abstractlyPredicated divine \<and> \<not> abstractlyPredicated human) \<and> (\<exists> p. \<forall> q. q = son \<or> q = man \<longleftrightarrow> q = p) \<and> \<not> (\<exists> n. \<forall> m. m = divine \<or> m = human \<longleftrightarrow> m = n)"
proof -
  have h: "(\<exists>p. \<forall>q. (q = son \<or> q = man) = (q = p)) \<and> \<not> (\<exists>n. \<forall>m. (m = divine \<or> m = human) = (m = n))"
    by (rule two_names_and_two_natures_can_designate_exactly_one_subject[OF assms(1,2)])
  from h assms(3) show ?thesis by blast
qed

lemma denominative_number_counts_two_things_in_christ_only_if_duality_of_natures_is_denominated_of_the_whole_without_qualification:
  fixes christ :: "'p"
    and twoNatures calledTwo :: "'p \<Rightarrow> bool"
  assumes "twoNatures christ"
    "\<forall> p. twoNatures p \<longrightarrow> calledTwo p"
  shows "calledTwo christ"
  using assms by blast

lemma applying_porphyrys_rule_about_substantial_form_to_both_natures_independently_would_count_two_subsistents:
  fixes divine human :: "'n"
    and independent :: "'n \<Rightarrow> bool"
    and subject :: "'n \<Rightarrow> 'p"
  assumes "independent divine \<and> independent human"
    "divine \<noteq> human"
    "\<forall> x y. independent x \<longrightarrow> independent y \<longrightarrow> x \<noteq> y \<longrightarrow> subject x \<noteq> subject y"
  shows "subject divine \<noteq> subject human"
  using assms by blast

lemma the_boethian_conversion_of_being_and_one_applies_to_the_subsistent_christ:
  fixes christ :: "'p"
    and existsAsSubject one :: "'p \<Rightarrow> bool"
  assumes "existsAsSubject christ"
    "\<forall> p. existsAsSubject p \<longrightarrow> one p"
  shows "\<exists> p. p = christ \<and> one p"
  using assms by blast

lemma being_from_form_counts_two_acts_of_personal_existence_if_forms_always_individuate_those_acts:
  fixes divine human :: "'n"
    and beingFrom :: "'n \<Rightarrow> 'e"
  assumes "divine \<noteq> human"
    "\<forall> a b. a \<noteq> b \<longrightarrow> beingFrom a \<noteq> beingFrom b"
  shows "beingFrom divine \<noteq> beingFrom human"
  using assms by blast

lemma different_temporal_profiles_distinguish_whatever_is_meant_by_eternal_and_by_begun_being:
  fixes sonsBeing humanBeing :: "'e"
    and eternal :: "'e \<Rightarrow> bool"
  assumes "eternal sonsBeing"
    "\<not> eternal humanBeing"
  shows "sonsBeing \<noteq> humanBeing"
  using assms by blast

lemma the_trinitarian_analogy_counts_two_beings_in_the_incarnation_if_acts_of_being_follow_the_number_of_natures_uniformly:
  fixes divine human :: "'n"
    and existence :: "'n \<Rightarrow> 'e"
  assumes "divine \<noteq> human"
    "\<forall> x y. existence x = existence y \<longrightarrow> x = y"
  shows "existence divine \<noteq> existence human"
  using assms by blast

lemma the_identity_of_divine_personal_being_with_the_one_natural_being_gives_one_being_of_the_three_persons:
  fixes father son spirit :: "'p"
    and divineBeing :: "'e"
    and personal :: "'p \<Rightarrow> 'e"
  assumes "\<forall> p. personal p = divineBeing"
  shows "personal father = personal son \<and> personal son = personal spirit"
  using assms by metis

lemma the_souls_actualization_of_the_body_is_distinct_from_uncreated_divine_being_on_the_objects_own_terms:
  fixes animation divineBeing :: "'e"
    and fromSoul uncreated :: "'e \<Rightarrow> bool"
  assumes "fromSoul animation"
    "\<forall> e. fromSoul e \<longrightarrow> \<not> uncreated e"
    "uncreated divineBeing"
  shows "animation \<noteq> divineBeing"
  using assms by blast

lemma the_soul_completes_the_nature_of_the_body_while_the_subsisting_person_is_what_has_being:
  fixes humanity :: "'n"
    and son :: "'p"
    and animated complete :: "'n \<Rightarrow> bool"
    and subsistsWith :: "'p \<Rightarrow> 'n \<Rightarrow> bool"
    and subject :: "'n \<Rightarrow> 'p"
  assumes "animated humanity"
    "\<forall> n. animated n \<longrightarrow> complete n"
    "subsistsWith son humanity"
    "\<forall> p n. subsistsWith p n \<longrightarrow> subject n = p"
  shows "complete humanity \<and> subject humanity = son"
  using assms by blast

lemma the_conversion_of_being_and_one_excludes_two_personal_beings_given_the_unity_of_the_subject:
  fixes belongs :: "'e \<Rightarrow> 'p"
    and personal :: "'e \<Rightarrow> bool"
    and christ :: "'p"
  assumes "\<forall> e. personal e \<longrightarrow> belongs e = christ"
    "\<forall> e f. personal e \<longrightarrow> personal f \<longrightarrow> e \<noteq> f \<longrightarrow> belongs e \<noteq> belongs f"
  shows "\<forall> e f. personal e \<longrightarrow> personal f \<longrightarrow> e = f"
  using assms by metis

end
