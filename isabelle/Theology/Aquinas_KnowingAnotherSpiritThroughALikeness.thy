theory Aquinas_KnowingAnotherSpiritThroughALikeness
  imports Aquinas_SelfKnowledgeAndTheOrderOfItsDivineSource
begin

lemma the_coloured_pupil_analogy_depends_on_treating_a_determinate_intellectual_nature_as_an_obstructing_sensible_quality:
  fixes own other :: "'kind"
    and intrinsic knowable :: "'kind \<Rightarrow> bool"
  assumes "intrinsic own"
    "own \<noteq> other"
    "\<forall> x y. intrinsic x \<longrightarrow> x \<noteq> y \<longrightarrow> \<not> knowable y"
  shows "\<not> knowable other \<and> \<not> (\<forall> x. knowable x)"
  using assms by blast

lemma the_causal_reading_would_exclude_knowledge_of_another_angel_only_if_direct_causation_exhausted_its_grounds:
  fixes first second :: "'person"
    and causes knows :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<not> causes first second \<and> \<not> causes second first"
    "\<forall> x y. knows x y \<longrightarrow> causes x y \<or> causes y x"
  shows "\<not> knows first second \<and> \<not> knows second first"
  using assms by blast

lemma a_generic_likeness_in_the_knowers_essence_cannot_disclose_two_different_specific_natures_without_a_further_distinction:
  fixes first second :: "'person"
    and generic specific :: "'person \<Rightarrow> 'kind"
  assumes "generic first = generic second"
    "specific first \<noteq> specific second"
  shows "\<not> (\<exists>decode :: 'kind \<Rightarrow> 'kind. decode (generic first) = specific first \<and> decode (generic second) = specific second)"
  using a_common_characteristic_present_in_two_objects_cannot_alone_recover_a_different_proper_characteristic_for_each[where first=first and second=second and common=generic and proper=specific] assms by blast

lemma equating_an_immaterial_representation_with_its_object_would_collapse_the_third_proposed_medium_into_the_second:
  fixes likeness substance :: "'kind"
    and inMind immaterial :: "'kind \<Rightarrow> bool"
  assumes "inMind likeness"
    "\<not> inMind substance"
    "immaterial likeness \<and> immaterial substance"
  shows "likeness \<noteq> substance \<and> \<not> (\<forall> x y. immaterial x \<longrightarrow> immaterial y \<longrightarrow> x = y)"
  using assms by metis

lemma an_unchanging_original_stock_and_a_prohibition_on_reception_from_below_would_jointly_exclude_knowledge_of_a_new_inferior:
  fixes futureLower :: "'person"
    and inOriginal receivedFrom knownByHigher :: "'person \<Rightarrow> bool"
  assumes "\<not> inOriginal futureLower"
    "\<not> receivedFrom futureLower"
    "\<forall> x. knownByHigher x \<longrightarrow> inOriginal x \<or> receivedFrom x"
  shows "\<not> knownByHigher futureLower \<and> \<not> (\<forall> x. knownByHigher x)"
  using assms by blast

lemma the_unrestricted_knowledge_reading_includes_another_angel_once_its_incorruptibility_is_established:
  fixes a b :: "'person"
    and intelligence incorruptible :: "'person \<Rightarrow> bool"
    and knows :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "intelligence a \<and> intelligence b"
    "\<forall> x. intelligence x \<longrightarrow> incorruptible x"
    "\<forall> x y. intelligence x \<longrightarrow> incorruptible y \<longrightarrow> knows x y"
  shows "knows a b \<and> knows b a"
  using assms by blast

lemma restricting_the_immediate_products_of_intellection_to_enduring_things_leaves_open_knowledge_of_corruptible_things:
  fixes passing :: "'kind"
    and known enduring producedImmediately :: "'kind \<Rightarrow> bool"
  assumes "known passing \<and> \<not> enduring passing"
    "\<forall> x. producedImmediately x \<longrightarrow> enduring x"
  shows "(known passing \<and> \<not> producedImmediately passing) \<and> \<not> (\<forall> x. known x \<longrightarrow> enduring x) \<and> \<not> (\<forall> x. known x \<longrightarrow> producedImmediately x)"
  using assms by blast

lemma the_same_divine_plan_can_give_the_other_angel_natural_subsistence_and_its_knower_an_intelligible_likeness:
  fixes exemplar form other :: "'kind"
    and gives represents :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "gives exemplar form \<and> gives exemplar other"
    "\<forall> x y. gives exemplar x \<longrightarrow> gives exemplar y \<longrightarrow> represents x y"
    "\<not> gives form other \<and> \<not> gives other form"
  shows "(represents form other \<and> gives exemplar other) \<and> \<not> (gives form other \<or> gives other form)"
  using two_distinct_effects_of_one_exemplar_supply_a_third_origin_for_a_likeness_besides_direct_causation_in_either_direction[where source=exemplar and species=form and thing=other and gives=gives and represents=represents] assms by blast

lemma two_angels_can_reciprocally_know_one_another_by_impressed_forms_without_substantially_inhabiting_one_another:
  fixes a b :: "'person"
    and angel :: "'person \<Rightarrow> bool"
    and speciesOf :: "'person \<Rightarrow> 'kind"
    and impressed represents :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and knows substantiallyIn :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "angel a \<and> angel b"
    "\<forall> x y. angel x \<longrightarrow> angel y \<longrightarrow> impressed (speciesOf y) x"
    "\<forall> x. angel x \<longrightarrow> represents (speciesOf x) x"
    "\<forall> f x y. impressed f x \<longrightarrow> represents f y \<longrightarrow> knows x y"
    "\<not> substantiallyIn a b \<and> \<not> substantiallyIn b a"
  shows "(knows a b \<and> knows b a) \<and> (\<not> substantiallyIn a b \<and> \<not> substantiallyIn b a)"
  using one_angel_knows_another_through_an_impressed_species[where angel=angel and speciesOf=speciesOf and impressedIn=impressed and represents=represents and knows=knows] assms by blast

lemma different_degrees_of_perfection_within_one_intelligible_order_supply_no_obstruction_of_the_kind_posited_in_the_coloured_pupil:
  fixes higher lower :: "'person"
    and inOrder affinity blocked :: "'person \<Rightarrow> bool"
    and grade :: "'person \<Rightarrow> nat"
  assumes "inOrder higher \<and> inOrder lower"
    "grade lower < grade higher"
    "\<forall> x. inOrder x \<longrightarrow> affinity x"
    "\<forall> x. affinity x \<longrightarrow> \<not> blocked x"
  shows "(\<not> blocked higher \<and> \<not> blocked lower) \<and> higher \<noteq> lower"
  using assms by (metis less_irrefl)

lemma a_causal_likeness_explains_one_route_to_knowledge_without_making_direct_causation_necessary_for_another_route:
  fixes a b :: "'person"
    and likeness knows causes :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "likeness a b"
    "\<forall> x y. likeness x y \<longrightarrow> knows x y"
    "\<not> causes a b \<and> \<not> causes b a"
  shows "knows a b \<and> \<not> (\<forall> x y. knows x y \<longrightarrow> causes x y \<or> causes y x)"
  using assms by blast

lemma the_wall_and_the_transmitting_medium_distinguish_having_a_colour_naturally_from_carrying_its_likeness:
  fixes wall medium :: "'kind"
    and carries natural :: "'kind \<Rightarrow> bool"
  assumes "carries wall \<and> natural wall"
    "carries medium \<and> \<not> natural medium"
  shows "wall \<noteq> medium \<and> \<not> (\<forall> x. carries x \<longrightarrow> natural x) \<and> \<not> (\<forall> x y. carries x \<longrightarrow> carries y \<longrightarrow> (natural x \<longleftrightarrow> natural y))"
  using assms by metis

lemma an_enlarged_plan_can_require_an_enlarged_foundation_and_an_enlarged_stock_of_representations_from_the_outset:
  fixes original enlarged :: "'person"
    and added :: "'kind"
    and planned represented :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and foundation :: "'person \<Rightarrow> nat"
  assumes "\<not> planned original added \<and> planned enlarged added"
    "\<forall> d x. represented d x \<longleftrightarrow> planned d x"
    "foundation original < foundation enlarged"
  shows "(\<not> represented original added \<and> represented enlarged added) \<and> original \<noteq> enlarged \<and> foundation original < foundation enlarged"
  using assms by metis

end
