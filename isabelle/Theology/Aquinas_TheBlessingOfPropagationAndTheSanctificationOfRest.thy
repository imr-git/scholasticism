theory Aquinas_TheBlessingOfPropagationAndTheSanctificationOfRest
  imports Aquinas_RestFromInstitutionAndTheActivityThatSustainsTheWorld
begin

lemma a_special_blessing_would_be_excluded_by_divine_immutability_only_if_the_good_received_had_to_be_received_by_god:
  fixes day :: "'kind"
    and blessed divineGain divineLoss :: "'kind \<Rightarrow> bool"
  assumes "\<not> divineGain day \<and> \<not> divineLoss day"
    "\<forall> d. blessed d \<longrightarrow> divineGain d \<or> divineLoss d"
  shows "\<not> blessed day \<and> (blessed day \<longrightarrow> \<not> (\<forall> d. blessed d \<longrightarrow> divineGain d \<or> divineLoss d))"
  using assms by blast

lemma ranking_days_of_blessing_solely_by_new_production_would_prefer_the_days_of_initial_making:
  fixes works restDay :: "'kind"
    and production blessing :: "'kind \<Rightarrow> nat"
  assumes "production restDay < production works"
    "\<forall> x y. production x < production y \<longrightarrow> blessing x < blessing y"
  shows "blessing restDay < blessing works \<and> \<not> (blessing works \<le> blessing restDay)"
  using assms by (meson leD)

lemma the_repeated_approval_of_each_good_work_makes_the_seventh_day_blessing_redundant_only_if_it_has_the_same_object_and_scope:
  fixes approval seventh :: "'kind"
    and object :: "'kind \<Rightarrow> nat"
    and purpose :: "'kind \<Rightarrow> nat"
    and redundant :: "'kind \<Rightarrow> bool"
  assumes "object approval = object seventh"
    "purpose approval = purpose seventh"
    "\<forall> x y. object x = object y \<longrightarrow> purpose x = purpose y \<longrightarrow> redundant y"
  shows "redundant seventh \<and> (\<not> redundant seventh \<longrightarrow> \<not> (object approval = object seventh \<and> purpose approval = purpose seventh))"
  using assms by blast

lemma genesis_refers_blessing_and_sanctification_to_the_same_day_on_which_it_says_god_rested:
  fixes blessedDay sacredDay restDay :: "'kind"
    and blessed holy rested :: "'kind \<Rightarrow> bool"
  assumes "blessedDay = restDay \<and> sacredDay = restDay"
    "blessed blessedDay \<and> holy sacredDay \<and> rested restDay"
  shows "(blessed restDay \<and> holy restDay \<and> rested restDay) \<and> (\<exists> d. blessed d \<and> holy d)"
  using assms by metis

lemma the_seventh_days_blessing_and_sanctification_have_distinct_explanatory_routes:
  fixes seventh :: "'kind"
    and governs multiplies blessed restsInGod holy :: "'kind \<Rightarrow> bool"
  assumes "governs seventh"
    "\<forall> d. governs d \<longrightarrow> multiplies d"
    "\<forall> d. multiplies d \<longrightarrow> blessed d"
    "restsInGod seventh"
    "\<forall> d. restsInGod d \<longrightarrow> holy d"
  shows "(multiplies seventh \<and> restsInGod seventh) \<and> (blessed seventh \<and> holy seventh)"
  proof -
  note h = benediction_and_sanctification_of_the_seventh_day[where seventh=seventh and governs=governs and multiplies=multiplies and blessed=blessed and restsInGod=restsInGod and holy=holy, OF assms]
  show ?thesis using h assms(1,2,4) by blast
qed

lemma a_creaturely_increase_can_ground_a_blessing_even_when_the_creators_own_good_is_unchanged:
  fixes before seventh :: "'kind"
    and creatureGood divineGood :: "'kind \<Rightarrow> nat"
  assumes "creatureGood before < creatureGood seventh"
    "divineGood before = divineGood seventh"
  shows "(before \<noteq> seventh \<and> divineGood before = divineGood seventh) \<and> \<not> (\<forall> x y. creatureGood x < creatureGood y \<longrightarrow> divineGood x < divineGood y)"
  using assms by (metis less_irrefl)

lemma communicated_goodness_extends_from_the_first_causes_to_the_conserved_effects_multiplied_from_them:
  fixes later :: "'kind"
    and fromFirst preserved sharesGood newlyInstituted :: "'kind \<Rightarrow> bool"
  assumes "fromFirst later \<and> preserved later"
    "\<forall> x. fromFirst x \<longrightarrow> preserved x \<longrightarrow> sharesGood x"
    "\<not> newlyInstituted later"
  shows "(sharesGood later \<and> \<not> newlyInstituted later) \<and> \<not> (\<forall> x. sharesGood x \<longrightarrow> newlyInstituted x)"
  using assms by blast

lemma the_goodness_of_an_initial_nature_and_the_blessing_of_its_subsequent_propagation_can_have_distinct_objects:
  fixes parent child :: "'person"
    and species :: "'person \<Rightarrow> 'kind"
    and begins :: "'person \<Rightarrow> nat"
  assumes "species parent = species child"
    "begins parent < begins child"
  shows "(parent \<noteq> child \<and> species parent = species child) \<and> \<not> (\<forall> x y. species x = species y \<longrightarrow> begins x = begins y)"
  using assms by (metis less_irrefl)

end
