theory Aquinas_SignsOfAnOriginAndTheLimitsOfATrace
  imports Aquinas_CommonCreativePowerAndTheOrderOfThePersons Lombard_Created_Vestige_Arguments
begin

lemma the_inability_to_discover_the_personal_trinity_excludes_a_trace_only_on_a_universal_rule_of_discovery:
  fixes observer :: "'person"
    and seesTrace taught inspired sufficient :: "'person \<Rightarrow> bool"
  assumes "seesTrace observer"
    "\<not> taught observer"
    "\<not> inspired observer"
    "\<forall> a. sufficient a \<longrightarrow> taught a \<or> inspired a"
  shows "(\<exists> a. seesTrace a \<and> \<not> sufficient a) \<and> \<not> (\<forall> a. seesTrace a \<longrightarrow> sufficient a)"
  using recognizing_a_vestige_does_not_supply_sufficient_trinitarian_knowledge[where observer=observer and seesVestige=seesTrace and instructed=taught and inspired=inspired and sufficient=sufficient, OF assms] by blast

lemma applying_the_trace_requirement_to_every_feature_generates_a_series_with_no_last_required_level:
  fixes featureAt :: "nat \<Rightarrow> 'kind"
    and needsOwnTrace :: "'kind \<Rightarrow> bool"
    and reached :: "nat \<Rightarrow> bool"
  assumes "\<forall> n. reached n \<longrightarrow> needsOwnTrace (featureAt n)"
    "\<forall> n. needsOwnTrace (featureAt n) \<longrightarrow> reached (n+1)"
    "reached 0"
  shows "(\<forall> n. reached n \<and> needsOwnTrace (featureAt n)) \<and> \<not> (\<exists> n. reached n \<and> \<not> reached (n+1))"
  using reifying_every_opposition_as_a_further_relation_precludes_a_last_level_of_mediation[where relationAt=featureAt and needsFurther=needsOwnTrace and groundedAt=reached, OF assms] assms by blast

lemma restricting_representation_to_the_common_causal_power_excludes_every_proper_personal_relation:
  fixes relation :: "'kind"
    and represented commonPersonalPower :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. represented x \<longrightarrow> commonPersonalPower x"
    "\<not> commonPersonalPower relation"
  shows "\<not> represented relation \<and> \<not> (represented relation \<and> \<not> commonPersonalPower relation)"
  using assms by blast

lemma augustines_bodily_and_mental_examples_both_exhibit_unity_form_and_order:
  fixes body mind :: "'kind"
    and one formed ordered trace :: "'kind \<Rightarrow> bool"
  assumes "one body \<and> formed body \<and> ordered body"
    "one mind \<and> formed mind \<and> ordered mind"
    "\<forall> x. one x \<longrightarrow> formed x \<longrightarrow> ordered x \<longrightarrow> trace x"
  shows "(trace body \<and> trace mind) \<and> (\<exists> x. one x \<and> trace x)"
  using assms by blast

lemma smoke_and_a_statue_separate_signifying_causal_activity_from_resembling_an_agents_form:
  fixes smoke statue :: "'kind"
    and signifiesSource resemblesForm trace image :: "'kind \<Rightarrow> bool"
  assumes "signifiesSource smoke \<and> \<not> resemblesForm smoke"
    "resemblesForm statue"
    "\<forall> x. signifiesSource x \<longrightarrow> \<not> resemblesForm x \<longrightarrow> trace x"
    "\<forall> x. image x \<longleftrightarrow> resemblesForm x"
  shows "(trace smoke \<and> \<not> image smoke) \<and> image statue \<and> \<not> (\<forall> x. trace x \<longrightarrow> image x)"
  using assms by blast

lemma a_rational_creature_can_bear_an_image_through_conceived_word_and_proceeding_love_while_a_nonrational_bearer_retains_a_trace:
  fixes mind stone :: "'person"
    and creature word love image trace :: "'person \<Rightarrow> bool"
  assumes "creature mind \<and> creature stone"
    "word mind \<and> love mind"
    "\<not> word stone"
    "\<forall> x. image x \<longleftrightarrow> word x \<and> love x"
    "\<forall> x. creature x \<longrightarrow> trace x"
  shows "(image mind \<and> trace mind) \<and> (trace stone \<and> \<not> image stone) \<and> \<not> (\<forall> x. trace x \<longrightarrow> image x)"
  using assms by blast

lemma measure_number_and_weight_index_three_different_respects_of_a_single_ordered_thing:
  fixes measure number weight substance species order source word love :: "'kind"
    and createdAspect personalReference :: "'kind \<Rightarrow> 'kind"
  assumes "(createdAspect measure = substance \<and> createdAspect number = species) \<and> createdAspect weight = order"
    "(personalReference substance = source \<and> personalReference species = word) \<and> personalReference order = love"
  shows "(personalReference (createdAspect measure) = source \<and> personalReference (createdAspect number) = word) \<and> personalReference (createdAspect weight) = love"
  using assms by metis

lemma agreement_among_a_things_parts_and_order_to_another_are_distinct_ways_of_reading_suitability:
  fixes harmony direction :: "'kind"
    and agreementOfParts ordered :: "'kind \<Rightarrow> bool"
  assumes "agreementOfParts harmony"
    "\<forall> r. agreementOfParts r \<longrightarrow> ordered r"
    "ordered direction \<and> \<not> agreementOfParts direction"
  shows "(ordered harmony \<and> ordered direction) \<and> \<not> (\<forall> r. ordered r \<longrightarrow> agreementOfParts r)"
  using assms by blast

lemma three_distinct_explanatory_respects_do_not_by_counting_alone_supply_three_distinct_bearers:
  fixes being form order :: "'kind"
    and commonSource :: "'person"
    and bearer :: "'kind \<Rightarrow> 'person"
  assumes "being \<noteq> form \<and> form \<noteq> order"
    "\<forall> r. bearer r = commonSource"
  shows "(being \<noteq> form \<and> bearer being = bearer form) \<and> (bearer form = bearer order \<and> \<not> (\<forall> x y. x \<noteq> y \<longrightarrow> bearer x \<noteq> bearer y))"
  using assms by metis

lemma what_a_trace_illustrates_under_appropriation_need_not_be_independently_discoverable:
  fixes perfection origin :: "'kind"
    and natural byEffects shared personal revealed :: "'kind \<Rightarrow> bool"
    and illustrates :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> k. natural k \<longrightarrow> byEffects k"
    "\<forall> k. byEffects k \<longrightarrow> shared k"
    "\<forall> k. personal k \<longrightarrow> \<not> shared k"
    "natural perfection \<and> personal origin"
    "revealed origin"
    "illustrates perfection origin"
  shows "(illustrates perfection origin \<and> revealed origin \<and> \<not> natural origin) \<and> \<not> (\<forall> x y. natural x \<longrightarrow> illustrates x y \<longrightarrow> natural y)"
  using an_attribute_known_from_creatures_can_illustrate_a_revealed_personal_property_without_demonstrating_it[where perfection=perfection and origin=origin and natural=natural and byEffects=byEffects and shared=shared and personal=personal and revealed=revealed and illustrates=illustrates, OF assms] assms by blast

lemma a_feature_that_grounds_the_subsistents_trace_need_not_itself_be_an_independent_subject_of_that_trace:
  fixes thing quality :: "'kind"
    and subsists completeTrace :: "'kind \<Rightarrow> bool"
    and grounds :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "subsists thing \<and> grounds quality thing"
    "\<not> subsists quality"
    "\<forall> x. completeTrace x \<longleftrightarrow> subsists x"
  shows "(completeTrace thing \<and> grounds quality thing) \<and> \<not> (\<forall> f b. grounds f b \<longrightarrow> completeTrace f)"
  using assms by blast

lemma a_uniform_creative_power_is_compatible_with_ordered_reference_to_word_and_love:
  fixes form order :: "'kind"
    and son spirit :: "'person"
    and efficient personalReference :: "'kind \<Rightarrow> 'person"
  assumes "efficient form = efficient order"
    "personalReference form = son \<and> personalReference order = spirit"
    "son \<noteq> spirit"
  shows "(efficient form = efficient order \<and> personalReference form \<noteq> personalReference order) \<and> \<not> (\<forall> x y. efficient x = efficient y \<longrightarrow> personalReference x = personalReference y)"
  using assms by metis

end
