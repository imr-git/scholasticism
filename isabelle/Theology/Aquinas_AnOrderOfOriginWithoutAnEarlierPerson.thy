theory Aquinas_AnOrderOfOriginWithoutAnEarlierPerson
  imports Aquinas_CoevalOriginsAndTheLimitsOfCreatedComparisons
begin

lemma denying_that_natural_order_is_any_of_the_three_proposed_kinds_of_divine_reality_would_exclude_it:
  fixes naturalOrder :: "'kind"
    and divine essence person particularNotion :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. divine k \<longrightarrow> essence k \<or> person k \<or> particularNotion k"
    "\<not> essence naturalOrder \<and> \<not> person naturalOrder \<and> \<not> particularNotion naturalOrder"
  shows "\<not> divine naturalOrder"
  using assms by blast

lemma the_creeds_exclusion_of_before_and_after_would_rule_out_every_order_if_order_implied_a_prior_person:
  fixes ordered prior :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> p q. ordered p q \<longrightarrow> prior p q \<or> prior q p"
    "\<forall> p q. \<not> prior p q"
  shows "\<not> (\<exists> p q. ordered p q)"
  using assms by blast

lemma an_undivided_nature_cannot_itself_provide_two_distinct_terms_to_be_ordered:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and ordered :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "nature father = nature son"
    "\<forall> a b. ordered a b \<longrightarrow> a \<noteq> b"
  shows "\<not> ordered (nature father) (nature son) \<and> \<not> ordered (nature son) (nature father)"
  using assms by metis

lemma interchangeability_under_every_description_would_make_order_of_nature_and_order_of_essence_equally_admissible:
  fixes natureName essenceName :: "'kind"
    and referent :: "'kind \<Rightarrow> 'kind"
    and fitsOrder :: "'kind \<Rightarrow> bool"
  assumes "referent natureName = referent essenceName"
    "\<forall> x y. referent x = referent y \<longrightarrow> fitsOrder x \<longrightarrow> fitsOrder y"
    "\<not> fitsOrder essenceName"
  shows "\<not> fitsOrder natureName"
  using assms by blast

lemma unconfused_personal_plurality_demands_an_order_if_an_unordered_plurality_would_be_confused:
  fixes father son :: "'person"
    and confused ordered :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "father \<noteq> son"
    "\<not> confused father son"
    "\<forall> a b. a \<noteq> b \<longrightarrow> \<not> ordered a b \<longrightarrow> confused a b"
  shows "father \<noteq> son \<and> ordered father son"
  using assms by blast

lemma an_asymmetric_order_of_reception_in_one_nature_does_not_order_the_persons_by_degrees_of_perfection:
  fixes father son :: "'person"
    and receivesFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and degree :: "'person \<Rightarrow> 'kind"
  assumes "receivesFrom son father"
    "\<not> receivesFrom father son"
    "degree son = degree father"
  shows "(\<exists> a b. receivesFrom a b \<and> \<not> receivesFrom b a) \<and> \<not> (\<forall> a b. receivesFrom a b \<longrightarrow> degree a \<noteq> degree b)"
  using asymmetric_reception_with_equal_power_refutes_a_gradient_from_origin[where father=father and son=son and receivesFrom=receivesFrom and degree=degree] assms by blast

lemma the_general_account_of_origin_can_apply_to_both_birth_and_procession_without_becoming_a_third_private_property:
  fixes birth procession :: "'kind"
    and naturalOrigin :: "'kind \<Rightarrow> bool"
  assumes "naturalOrigin birth \<and> naturalOrigin procession"
    "birth \<noteq> procession"
  shows "(\<exists> x y. naturalOrigin x \<and> naturalOrigin y \<and> x \<noteq> y) \<and> \<not> (\<forall> x. naturalOrigin x \<longrightarrow> x = birth)"
  using assms by blast

lemma coeval_created_causes_can_be_prior_as_things_even_when_their_two_relative_descriptions_are_mutually_dependent:
  fixes cause effect causeTitle effectTitle :: "'kind"
    and asThingPrior coeval needsInDefinition beforeInThought :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "asThingPrior cause effect \<and> coeval cause effect"
    "needsInDefinition causeTitle effectTitle \<and> needsInDefinition effectTitle causeTitle"
    "\<forall> x y. beforeInThought x y \<longrightarrow> \<not> beforeInThought y x"
  shows "(asThingPrior cause effect \<and> coeval cause effect) \<and> \<not> (\<forall> x y. needsInDefinition x y \<longrightarrow> beforeInThought y x)"
  using assms by blast

lemma neither_one_common_nature_nor_the_mutual_definitions_of_the_subsisting_relatives_supply_a_prior_divine_person:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and usesInAccount prior :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "nature father = nature son"
    "usesInAccount father son \<and> usesInAccount son father"
    "\<forall> p q. prior p q \<longrightarrow> nature p \<noteq> nature q \<or> \<not> usesInAccount p q \<or> \<not> usesInAccount q p"
  shows "\<not> prior father son \<and> \<not> prior son father"
  using assms(3)[rule_format, of father son] assms(3)[rule_format, of son father] assms(1,2) by auto

lemma ordering_the_personal_terms_of_natural_origin_does_not_order_the_identical_nature_of_those_terms:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and fromPerson personOrder :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and natureOrder :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "fromPerson son father"
    "\<forall> p q. fromPerson p q \<longrightarrow> personOrder q p"
    "nature son = nature father"
    "\<forall> k. \<not> natureOrder k k"
  shows "personOrder father son \<and> \<not> natureOrder (nature father) (nature son)"
  using assms by metis

lemma the_notation_of_a_principle_explains_a_preference_between_coreferential_names:
  fixes natureWord essenceWord :: "'kind"
    and refers :: "'kind \<Rightarrow> 'kind"
    and suggestsPrinciple explainsOrigin :: "'kind \<Rightarrow> bool"
  assumes "refers natureWord = refers essenceWord"
    "suggestsPrinciple natureWord \<and> \<not> suggestsPrinciple essenceWord"
    "\<forall> w. explainsOrigin w \<longleftrightarrow> suggestsPrinciple w"
  shows "(explainsOrigin natureWord \<and> \<not> explainsOrigin essenceWord) \<and> \<not> (\<forall> x y. refers x = refers y \<longrightarrow> explainsOrigin x \<longrightarrow> explainsOrigin y)"
  using assms by blast

end
