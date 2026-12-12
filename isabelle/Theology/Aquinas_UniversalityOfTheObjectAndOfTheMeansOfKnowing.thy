theory Aquinas_UniversalityOfTheObjectAndOfTheMeansOfKnowing
  imports Aquinas_ACommonExemplarAndTheOriginOfAnIntelligibleForm
begin

lemma the_identification_of_every_universal_with_an_abstraction_would_exclude_any_universal_connatural_form:
  fixes universal abstracted angelic :: "'kind \<Rightarrow> bool"
  assumes "\<forall> f. universal f \<longrightarrow> abstracted f"
    "\<forall> f. angelic f \<longrightarrow> \<not> abstracted f"
  shows "(\<forall> f. angelic f \<longrightarrow> \<not> universal f) \<and> \<not> (\<exists> f. angelic f \<and> universal f)"
  using assms by blast

lemma the_objection_from_lesser_detail_depends_on_equating_universality_of_the_means_with_ignorance_of_specific_differences:
  fixes high low :: "'kind"
    and universalMeans genericOnly :: "'kind \<Rightarrow> bool"
    and detail :: "'kind \<Rightarrow> nat"
  assumes "universalMeans high"
    "\<forall> a. universalMeans a \<longrightarrow> genericOnly a"
    "\<forall> a. genericOnly a \<longrightarrow> detail a < detail low"
    "detail low \<le> detail high"
  shows "False"
  using assms by (metis not_le)

lemma if_a_proper_representation_had_to_be_exclusive_to_one_object_no_single_form_could_be_proper_to_two_distinct_objects:
  fixes first second :: "'person"
    and form :: "'kind"
    and proper :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "first \<noteq> second"
    "\<forall> f x y. proper f x \<longrightarrow> proper f y \<longrightarrow> x = y"
  shows "\<not> (proper form first \<and> proper form second) \<and> (proper form first \<longrightarrow> \<not> proper form second)"
  using assms by blast

lemma the_lower_orders_partial_participation_in_wisdom_is_compatible_with_wisdom_being_common_to_all_intelligences:
  fixes cherub lower :: "'kind"
    and receivesWisdom :: "'kind \<Rightarrow> bool"
    and grade :: "'kind \<Rightarrow> nat"
  assumes "receivesWisdom cherub \<and> receivesWisdom lower"
    "grade lower < grade cherub"
  shows "(receivesWisdom lower \<and> receivesWisdom cherub) \<and> \<not> (\<forall> x y. receivesWisdom x \<longrightarrow> receivesWisdom y \<longrightarrow> grade x = grade y)"
  using assms by (metis less_irrefl)

lemma the_form_present_in_an_inferior_intelligence_in_a_divided_mode_can_share_its_contents_with_a_more_unified_presentation:
  fixes first second :: "'person"
    and high lowA lowB :: "'kind"
    and represents :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and nestedIn :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "lowA \<noteq> lowB"
    "nestedIn lowA high \<and> nestedIn lowB high"
    "represents lowA first \<and> represents lowB second"
    "\<forall> n u x. nestedIn n u \<longrightarrow> represents n x \<longrightarrow> represents u x"
  shows "(represents high first \<and> represents high second) \<and> (\<exists> f g. f \<noteq> g \<and> nestedIn f high \<and> nestedIn g high)"
  using a_more_universal_species_can_cover_multiple_objects[where a=first and b=second and broad=high and narrowA=lowA and narrowB=lowB and represents=represents and narrower=nestedIn] assms by blast

lemma fewer_forms_than_distinguishable_objects_force_some_one_form_to_serve_for_two_different_objects:
  fixes objects forms :: "nat set"
    and representsBy :: "nat \<Rightarrow> nat"
  assumes "finite forms" "finite objects" "card forms < card objects"
    "\<forall> x. x \<in> objects \<longrightarrow> representsBy x \<in> forms"
  shows "\<exists> x y. x \<in> objects \<and> y \<in> objects \<and> x \<noteq> y \<and> representsBy x = representsBy y"
  proof -
  have subset: "representsBy ` objects \<subseteq> forms" using assms by auto
  have bound: "card (representsBy ` objects) \<le> card forms" using assms subset card_mono by blast
  have "card (representsBy ` objects) < card objects" using bound assms by simp
  then have "\<not> inj_on representsBy objects" by (rule pigeonhole)
  then show ?thesis unfolding inj_on_def by blast
qed

lemma a_shared_form_strictly_enlarges_the_range_of_each_of_two_narrower_forms_when_each_has_a_distinguishing_object:
  fixes first second :: "'person"
    and broad narrowA narrowB :: "'kind"
    and represents :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and nestedIn :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "nestedIn narrowA broad \<and> nestedIn narrowB broad"
    "represents narrowA first \<and> represents narrowB second"
    "\<not> represents narrowA second \<and> \<not> represents narrowB first"
    "\<forall> n u x. nestedIn n u \<longrightarrow> represents n x \<longrightarrow> represents u x"
  shows "((\<forall> x. represents narrowA x \<longrightarrow> represents broad x) \<and> (\<exists> x. represents broad x \<and> \<not> represents narrowA x)) \<and> ((\<forall> x. represents narrowB x \<longrightarrow> represents broad x) \<and> (\<exists> x. represents broad x \<and> \<not> represents narrowB x))"
  using a_more_universal_species_can_cover_multiple_objects[where a=first and b=second and broad=broad and narrowA=narrowA and narrowB=narrowB and represents=represents and narrower=nestedIn] assms by blast

lemma a_student_who_can_draw_two_consequences_from_one_principle_can_receive_the_same_instructions_in_fewer_steps:
  fixes strong needingDetail :: "'person"
    and principle left right :: "'kind"
    and derives :: "'person \<Rightarrow> 'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and taught :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "taught strong principle \<and> derives strong principle left \<and> derives strong principle right"
    "taught needingDetail left \<and> taught needingDetail right"
    "\<not> derives needingDetail principle right"
  shows "(\<exists> p. taught strong p \<and> derives strong p left \<and> derives strong p right) \<and> (taught needingDetail left \<and> taught needingDetail right) \<and> strong \<noteq> needingDetail"
  using assms by metis

lemma a_form_prior_in_the_order_of_nature_need_not_be_prior_as_a_cause_of_the_things_known:
  fixes divine angelic :: "'kind"
    and priorInNature causesObject abstracted :: "'kind \<Rightarrow> bool"
  assumes "priorInNature divine \<and> causesObject divine"
    "priorInNature angelic \<and> \<not> causesObject angelic \<and> \<not> abstracted angelic"
  shows "(divine \<noteq> angelic \<and> \<not> abstracted angelic) \<and> \<not> (\<forall> f. priorInNature f \<longrightarrow> causesObject f)"
  using assms by metis

lemma recognizing_a_human_only_as_an_animal_does_not_supply_the_specific_difference_needed_to_distinguish_the_human_from_another_animal:
  fixes human otherAnimal :: "'person"
    and genus difference :: "'person \<Rightarrow> 'kind"
  assumes "genus human = genus otherAnimal"
    "difference human \<noteq> difference otherAnimal"
  shows "\<not> (\<exists>decode :: 'kind \<Rightarrow> 'kind. decode (genus human) = difference human \<and> decode (genus otherAnimal) = difference otherAnimal)"
  using a_common_characteristic_present_in_two_objects_cannot_alone_recover_a_different_proper_characteristic_for_each[where first=human and second=otherAnimal and common=genus and proper=difference] assms by blast

lemma one_universal_means_can_supply_two_distinct_proper_answers_when_its_application_is_indexed_to_the_object:
  fixes first second :: "'person"
    and medium :: "'kind"
    and applyTo :: "'kind \<Rightarrow> 'person \<Rightarrow> 'kind"
    and proper :: "'person \<Rightarrow> 'kind"
  assumes "applyTo medium first = proper first \<and> applyTo medium second = proper second"
    "proper first \<noteq> proper second"
  shows "applyTo medium first \<noteq> applyTo medium second \<and> \<not> (\<exists> value. value = proper first \<and> value = proper second)"
  using assms by metis

lemma the_lions_boldness_and_the_foxs_caution_can_exemplify_different_restricted_aspects_of_one_more_comprehensive_prudence:
  fixes lion fox :: "'person"
    and exemplar participation :: "'person \<Rightarrow> 'kind"
    and readingOf :: "'kind \<Rightarrow> 'kind"
  assumes "exemplar lion = exemplar fox"
    "participation lion \<noteq> participation fox"
    "\<forall> i j. readingOf i = readingOf j \<longrightarrow> i = j"
  shows "(exemplar lion = exemplar fox \<and> readingOf (participation lion) \<noteq> readingOf (participation fox)) \<and> lion \<noteq> fox"
  using two_ways_of_imitating_one_exemplar_can_yield_different_proper_accounts[where first=lion and second=fox and exemplar=exemplar and imitation=participation and account=readingOf] assms by metis

end
