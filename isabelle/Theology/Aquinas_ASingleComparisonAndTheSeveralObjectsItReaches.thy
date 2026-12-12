theory Aquinas_ASingleComparisonAndTheSeveralObjectsItReaches
  imports Aquinas_SeeingABodyAtADistanceAndRecognizingSocrates
begin

lemma exclusion_from_a_clock_of_bodily_motion_does_not_remove_the_order_between_two_acts_of_thought:
  fixes first second :: "'act"
    and earlier :: "'act \<Rightarrow> 'act \<Rightarrow> bool"
    and localMove :: "'act \<Rightarrow> bool"
  assumes "earlier first second"
    "\<forall> x. \<not> earlier x x"
    "\<not> localMove first \<and> \<not> localMove second"
  shows "first \<noteq> second \<and> \<not> (\<forall> x y. earlier x y \<longrightarrow> localMove x \<or> localMove y)"
  using assms by blast

lemma the_coexistence_of_colour_and_scent_on_an_apple_uses_two_different_kinds_of_perfection:
  fixes colour scent :: "'form"
    and genus :: "'form \<Rightarrow> 'class"
    and inFruit :: "'form \<Rightarrow> bool"
  assumes "inFruit colour \<and> inFruit scent"
    "genus colour \<noteq> genus scent"
  shows "(\<exists> x y. inFruit x \<and> inFruit y \<and> genus x \<noteq> genus y) \<and> colour \<noteq> scent"
  using assms by blast

lemma the_wall_and_roof_can_both_be_known_under_the_single_form_of_the_house:
  fixes wall roof house :: "'kind"
    and underForm jointly :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "underForm wall house \<and> underForm roof house"
    "wall \<noteq> roof"
    "\<forall> f x y. underForm x f \<longrightarrow> underForm y f \<longrightarrow> jointly x y"
  shows "jointly wall roof \<and> (\<exists> x y. x \<noteq> y \<and> jointly x y)"
  proof -
  note h = wall_and_roof_can_be_understood_under_one_form_of_house[where wall=wall and roof=roof and house=house and underForm=underForm and jointly=jointly, OF assms]
  show ?thesis using h assms by blast
qed

lemma a_judgment_of_difference_requires_access_to_both_terms_in_the_act_which_compares_them:
  fixes judgmentAct :: "'act"
    and sweet white :: "'object"
    and compares :: "'act \<Rightarrow> 'object \<Rightarrow> 'object \<Rightarrow> bool"
    and hasTerm :: "'act \<Rightarrow> 'object \<Rightarrow> bool"
  assumes "compares judgmentAct sweet white"
    "\<forall> a x y. compares a x y \<longrightarrow> hasTerm a x \<and> hasTerm a y"
    "sweet \<noteq> white"
  shows "(hasTerm judgmentAct sweet \<and> hasTerm judgmentAct white) \<and> (\<exists> x y. x \<noteq> y \<and> hasTerm judgmentAct x \<and> hasTerm judgmentAct y)"
  using assms by blast

lemma aristotles_test_in_the_topics_refutes_identifying_possession_of_knowledge_with_its_current_exercise:
  fixes music geometry :: "'content"
    and knows considers :: "'content \<Rightarrow> bool"
  assumes "knows music \<and> knows geometry"
    "considers geometry \<and> \<not> considers music"
  shows "\<not> (\<forall> x. knows x \<longleftrightarrow> considers x) \<and> (knows music \<and> knows geometry \<and> music \<noteq> geometry)"
  using assms by blast

lemma two_independently_specifying_forms_cannot_both_be_the_unique_current_form_of_one_intellectual_power:
  fixes one two :: "'object"
    and now :: "'moment"
    and attends :: "'object \<Rightarrow> 'moment \<Rightarrow> bool"
    and current :: "'moment \<Rightarrow> 'object"
    and species :: "'object \<Rightarrow> 'object"
  assumes "species one \<noteq> species two"
    "\<forall> x t. attends x t \<longrightarrow> species x = current t"
  shows "\<not> (attends one now \<and> attends two now) \<and> (attends one now \<longrightarrow> \<not> attends two now)"
  proof -
  note h = distinct_simultaneous_intelligibles_require_a_common_form[where aThing=one and bThing=two and moment=now and independentlyAttended=attends and speciesAt=current and speciesOf=species, OF assms]
  show ?thesis using h by blast
qed

lemma the_one_divine_essence_gives_the_divine_example_a_common_medium_across_distinct_objects:
  fixes one two :: "'person"
    and essence :: "'kind"
    and seen :: "'person \<Rightarrow> bool"
    and medium likenessIn :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and joined :: "'kind \<Rightarrow> bool"
    and together :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "joined essence"
    "\<forall> x. seen x \<longrightarrow> likenessIn x essence"
    "\<forall> x f. likenessIn x f \<longrightarrow> joined f \<longrightarrow> medium x f"
    "\<forall> f x y. medium x f \<longrightarrow> medium y f \<longrightarrow> together x y"
    "seen one \<and> seen two"
    "one \<noteq> two"
  shows "together one two \<and> (\<exists> x y. x \<noteq> y \<and> together x y)"
  proof -
  note h = the_one_essence_from_article_nine_supplies_the_common_form_for_simultaneous_vision[where essence=essence and seen=seen and medium=medium and likenessIn=likenessIn and joined=joined and together=together, OF assms(1-4)]
  show ?thesis using h assms by blast
qed

lemma a_change_in_the_species_exercised_can_mark_a_succession_without_a_change_of_bodily_place:
  fixes first second :: "'stage"
    and place :: "'stage \<Rightarrow> 'place"
    and thought :: "'stage \<Rightarrow> 'content"
    and earlier :: "'stage \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes "earlier first second"
    "place first = place second"
    "thought first \<noteq> thought second"
  shows "first \<noteq> second \<and> \<not> (\<forall> x y. earlier x y \<longrightarrow> place x \<noteq> place y) \<and> (\<exists> x y. place x = place y \<and> thought x \<noteq> thought y)"
  using assms by blast

lemma two_figures_may_be_other_than_contraries_and_still_fail_to_determine_the_same_outline_in_the_same_respect:
  fixes figure :: "'outline"
    and triangle square :: "'outline \<Rightarrow> bool"
    and sides :: "'outline \<Rightarrow> nat"
  assumes "\<forall> x. triangle x \<longrightarrow> sides x = 3"
    "\<forall> x. square x \<longrightarrow> sides x = 4"
  shows "\<not> (triangle figure \<and> square figure) \<and> (\<forall> x. triangle x \<longrightarrow> \<not> square x)"
  using assms by force

lemma the_whole_may_be_grasped_before_each_constituent_is_considered_under_its_own_description:
  fixes wall roof :: "'part"
    and inWhole consideredInOwnRight :: "'part \<Rightarrow> bool"
  assumes "inWhole wall \<and> inWhole roof"
    "consideredInOwnRight wall \<and> \<not> consideredInOwnRight roof"
  shows "(inWhole roof \<and> \<not> consideredInOwnRight roof) \<and> \<not> (\<forall> x. inWhole x \<longrightarrow> consideredInOwnRight x) \<and> wall \<noteq> roof"
  using assms by blast

lemma the_two_terms_of_a_comparison_can_be_presented_under_its_one_relative_description:
  fixes short long :: "'line"
    and lengthOf :: "'line \<Rightarrow> nat"
    and inComparison :: "'line \<Rightarrow> bool"
  assumes "lengthOf short < lengthOf long"
    "\<forall> x y. lengthOf x < lengthOf y \<longrightarrow> inComparison x \<and> inComparison y"
  shows "(inComparison short \<and> inComparison long) \<and> short \<noteq> long"
  using assms by (metis less_irrefl)

end
