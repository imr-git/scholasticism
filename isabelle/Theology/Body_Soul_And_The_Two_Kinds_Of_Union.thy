theory Body_Soul_And_The_Two_Kinds_Of_Union
  imports Integral_Humanity
begin

lemma the_objection_from_dignity_requires_every_union_with_a_body_to_diminish_divinity:
  fixes union lowersDignity diminishes :: "bool"
  assumes "\<not> diminishes"
    "lowersDignity \<longrightarrow> diminishes"
    "union \<longrightarrow> lowersDignity"
  shows "\<not> union"
  using assms by blast

lemma the_assumed_humanity_belongs_to_the_word_without_making_the_word_a_bodily_form:
  fixes humanity :: "'n"
    and word :: "'p"
    and assumed belongs intrinsic bodilyForm :: "'n \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "assumed humanity word"
    "\<forall> n p. assumed n p \<longrightarrow> belongs n p"
    "\<not> intrinsic humanity word"
    "\<forall> n p. bodilyForm n p \<longrightarrow> intrinsic n p"
  shows "(belongs humanity word \<and> \<not> intrinsic humanity word) \<and> \<not> bodilyForm humanity word"
proof -
  have h: "belongs humanity word \<and> \<not> intrinsic humanity word"
    by (rule humanity_belongs_to_the_person[where assumed=assumed]) (use assms in blast)+
  from h assms(4) show ?thesis by blast
qed

lemma maximizing_the_dignity_of_the_material_would_favor_celestial_matter_on_the_objections_premises:
  fixes chosen heavenly clay :: "'m"
    and highest :: "'m \<Rightarrow> bool"
  assumes "highest chosen"
    "\<forall> m. highest m \<longrightarrow> m = heavenly"
    "heavenly \<noteq> clay"
  shows "chosen = heavenly \<and> chosen \<noteq> clay"
  using assms by blast

lemma the_work_in_common_clay_is_a_counterexample_to_restricting_skill_to_precious_material:
  fixes clay :: "'m"
    and precious elevated manifestsSkill :: "'m \<Rightarrow> bool"
  assumes "\<not> precious clay"
    "elevated clay"
    "\<forall> m. elevated m \<longrightarrow> manifestsSkill m"
  shows "(manifestsSkill clay \<and> \<not> precious clay) \<and> \<not> (\<forall> m. manifestsSkill m \<longrightarrow> precious m)"
  using assms by blast

lemma the_damascene_objection_excludes_a_soul_only_by_applying_the_species_denial_to_the_human_composite:
  fixes soulAssumed animated compositeSpecies commonSpecies :: "bool"
  assumes "soulAssumed \<longrightarrow> animated"
    "animated \<longrightarrow> compositeSpecies"
    "compositeSpecies \<longrightarrow> commonSpecies"
    "\<not> commonSpecies"
  shows "\<not> soulAssumed"
  using assms by blast

lemma naming_the_visible_flesh_in_john_does_not_exclude_an_invisible_constituent_of_the_humanity:
  fixes flesh soul :: "'k"
    and received appears named :: "'k \<Rightarrow> bool"
  assumes "received flesh \<and> received soul"
    "appears flesh \<and> \<not> appears soul"
    "\<forall> k. named k \<longleftrightarrow> appears k"
  shows "(named flesh \<and> \<not> named soul) \<and> \<not> (\<forall> k. received k \<longrightarrow> named k)"
  using assms by blast

lemma the_human_species_constituted_by_soul_and_body_differs_from_a_third_species_attributed_to_mixture:
  fixes assumed father mother :: "'n"
    and madeFromSoulAndBody :: "'n \<Rightarrow> bool"
    and thirdSpecies :: "bool"
  assumes "madeFromSoulAndBody assumed"
    "assumed = mother"
    "thirdSpecies \<longrightarrow> assumed \<noteq> father \<and> assumed \<noteq> mother"
  shows "madeFromSoulAndBody assumed \<and> \<not> thirdSpecies"
proof -
  have exclude: "\<not> thirdSpecies"
    by (rule mp[OF mixture_loses_consubstantiality[where result=assumed and father=father and mother=mother and mixed=thirdSpecies]]) (use assms in blast)+
  from assms(1) exclude show ?thesis by blast
qed

lemma restricting_incarnation_to_flesh_and_the_acts_of_its_organs_would_exclude_the_intellect:
  fixes intellect :: "'k"
    and flesh organAct assumed :: "'k \<Rightarrow> bool"
  assumes "\<not> flesh intellect \<and> \<not> organAct intellect"
    "\<forall> k. assumed k \<longrightarrow> flesh k \<or> organAct k"
  shows "\<not> assumed intellect"
  using assms by blast

lemma fulgentius_assigns_distinct_testimonies_to_the_flesh_the_soul_and_the_intellect_of_one_speaker:
  fixes christ :: "'p"
    and touchable laysDownLife understands hasFlesh hasSoul hasIntellect :: "'p \<Rightarrow> bool"
  assumes "touchable christ"
    "laysDownLife christ"
    "understands christ"
    "\<forall> p. touchable p \<longrightarrow> hasFlesh p"
    "\<forall> p. laysDownLife p \<longrightarrow> hasSoul p"
    "\<forall> p. understands p \<longrightarrow> hasIntellect p"
  shows "hasFlesh christ \<and> hasSoul christ \<and> hasIntellect christ"
  using assms by blast

end
