theory Aquinas_CountingTheFormOrCountingItsBearers
  imports Aquinas_ThreePersonsOfOneEssenceAndTheGrammarOfOrigin
begin

lemma the_inference_from_three_having_deity_to_three_gods_needs_each_bearer_to_have_a_different_deity:
  fixes father son :: "'person"
    and deity :: "'person \<Rightarrow> 'kind"
  assumes "father \<noteq> son"
    "\<forall> a b. a \<noteq> b \<longrightarrow> deity a \<noteq> deity b"
  shows "(\<exists> x y. deity x \<noteq> deity y) \<and> \<not> (\<forall> x. deity x = deity father)"
  using assms by metis

lemma the_plural_shape_of_elohim_does_not_force_its_creating_verb_to_be_plural_in_genesis:
  fixes gen :: "'kind"
    and pluralNoun pluralVerb :: "'kind \<Rightarrow> bool"
  assumes "pluralNoun gen \<and> \<not> pluralVerb gen"
  shows "(\<exists> v. pluralNoun v \<and> \<not> pluralVerb v) \<and> \<not> (\<forall> v. pluralNoun v \<longrightarrow> pluralVerb v)"
  using assms by blast

lemma extending_augustines_plural_things_to_all_essential_names_requires_a_uniform_rule_of_counting:
  fixes thing god :: "'kind"
    and essential plural :: "'kind \<Rightarrow> bool"
  assumes "essential thing \<and> essential god"
    "plural thing"
    "\<forall> x y. essential x \<longrightarrow> essential y \<longrightarrow> plural x \<longrightarrow> plural y"
  shows "plural god"
  using assms by blast

lemma parallel_grammar_for_person_and_god_does_not_alone_identify_the_form_each_noun_signifies:
  fixes person god :: "'kind"
    and count :: "'kind \<Rightarrow> nat"
  assumes "count person = 3"
    "count god = count person"
  shows "count god = 3 \<and> count god \<noteq> 1"
  using assms by simp

lemma the_shema_excludes_counting_another_divine_being_beside_the_one_confessed:
  fixes lord :: "'kind"
    and divine :: "'kind \<Rightarrow> bool"
  assumes "divine lord"
    "\<forall> x. divine x \<longrightarrow> x = lord"
  shows "(\<exists> x. divine x) \<and> \<not> (\<exists> x y. divine x \<and> divine y \<and> x \<noteq> y)"
  using assms by metis

lemma the_same_order_in_many_can_give_a_singular_collective_name_to_a_plurality_of_ordered_members:
  fixes first second :: "'person"
    and assembly :: "'kind"
    and organized :: "'person \<Rightarrow> bool"
    and groupOf :: "'person \<Rightarrow> 'kind"
  assumes "organized first \<and> organized second"
    "groupOf first = assembly \<and> groupOf second = assembly"
    "first \<noteq> second"
  shows "(\<exists> x y. organized x \<and> organized y \<and> x \<noteq> y \<and> groupOf x = groupOf y) \<and> \<not> (\<forall> x y. groupOf x = groupOf y \<longrightarrow> x = y)"
  using assms by metis

lemma the_grammar_of_substantive_and_adjective_tracks_the_form_and_its_bearers_separately:
  fixes father son :: "'person"
    and eternal :: "'person \<Rightarrow> bool"
    and duration :: "'person \<Rightarrow> 'kind"
  assumes "eternal father \<and> eternal son"
    "duration father = duration son"
    "father \<noteq> son"
  shows "(\<exists> p q. eternal p \<and> eternal q \<and> p \<noteq> q) \<and> \<not> (\<forall> p q. eternal p \<longrightarrow> eternal q \<longrightarrow> p \<noteq> q \<longrightarrow> duration p \<noteq> duration q)"
  using two_spirating_subjects_can_realize_one_spiration_while_an_adjective_counts_its_bearers[where father=father and son=son and acts=eternal and actOf=duration, OF assms] .

lemma three_distinct_humanities_in_socrates_plato_and_cicero_contrast_with_one_divinity_in_three_persons:
  fixes socrates plato cicero father son spirit :: "'person"
    and humanity deity :: "'person \<Rightarrow> 'kind"
  assumes "humanity socrates \<noteq> humanity plato \<and> humanity plato \<noteq> humanity cicero \<and> humanity socrates \<noteq> humanity cicero"
    "deity father = deity son \<and> deity son = deity spirit"
  shows "(humanity socrates \<noteq> humanity cicero \<and> humanity plato \<noteq> humanity cicero) \<and> (deity father = deity spirit \<and> deity son = deity spirit)"
  using assms by metis

lemma a_substantive_may_name_one_deity_although_more_than_one_person_has_it:
  fixes father son :: "'person"
    and godhead :: "'kind"
    and nature :: "'person \<Rightarrow> 'kind"
  assumes "nature father = godhead \<and> nature son = godhead"
    "father \<noteq> son"
  shows "nature father = nature son \<and> \<not> (\<forall> p q. nature p = nature q \<longrightarrow> p = q)"
  using a_substantive_counting_its_signified_form_can_be_singular_for_two_personally_distinct_subjects[where father=father and son=son and deity=godhead and spiration=godhead and nature=nature and property=nature, OF assms(1) assms(1) assms(2)] by blast

lemma plural_grammatical_forms_do_not_require_a_plural_latin_essential_substantive_in_translation:
  fixes hebrew latin :: "'kind"
    and referent :: "'kind \<Rightarrow> 'kind"
    and pluralShape :: "'kind \<Rightarrow> bool"
  assumes "referent hebrew = referent latin"
    "pluralShape hebrew \<and> \<not> pluralShape latin"
  shows "hebrew \<noteq> latin \<and> \<not> (\<forall> s t. referent s = referent t \<longrightarrow> pluralShape s \<longrightarrow> pluralShape t)"
  using assms by metis

lemma augustines_singular_and_plural_uses_of_thing_are_compatible_under_different_respects:
  fixes relational essential :: "'kind"
    and count :: "'kind \<Rightarrow> nat"
  assumes "count relational = 3"
    "count essential = 1"
  shows "relational \<noteq> essential \<and> \<not> (\<forall> x y. count x = count y)"
  proof -
  have mismatch: "count relational \<noteq> count essential" using assms by simp
  then show ?thesis by metis
qed

lemma counting_personal_properties_can_give_three_when_counting_deity_gives_one:
  fixes father son spirit :: "'person"
    and property essence :: "'person \<Rightarrow> 'kind"
  assumes "property father \<noteq> property son \<and> property son \<noteq> property spirit \<and> property father \<noteq> property spirit"
    "essence father = essence son \<and> essence son = essence spirit"
  shows "(property father \<noteq> property spirit \<and> essence father = essence spirit) \<and> \<not> (\<forall> p q. essence p = essence q \<longrightarrow> property p = property q)"
  using assms by metis

end
