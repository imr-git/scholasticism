theory The_Seven_Petitions_And_Lukes_Shorter_Form_Disputed
  imports Common_Prayer_And_The_Objects_Of_Imprecation_Disputed
begin

lemma the_objection_from_divine_immutability_targets_asking_that_god_first_acquire_a_perfection:
  fixes eternallyPresent soughtAsNewDivinePerfection :: "'g \<Rightarrow> bool"
    and holiness kingship fulfilledWill :: "'g"
  assumes "eternallyPresent holiness"
    "eternallyPresent kingship"
    "eternallyPresent fulfilledWill"
    "\<forall> g. eternallyPresent g \<longrightarrow> \<not> soughtAsNewDivinePerfection g"
  shows "\<not> soughtAsNewDivinePerfection holiness \<and> \<not> soughtAsNewDivinePerfection kingship \<and> \<not> soughtAsNewDivinePerfection fulfilledWill"
  using assms by blast

lemma the_removal_of_an_obstacle_can_precede_attainment_in_execution:
  fixes beforeInExecution :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and removal attainment :: "'t"
  assumes "beforeInExecution removal attainment"
    "\<forall> a b. beforeInExecution a b \<longrightarrow> \<not> beforeInExecution b a"
  shows "\<not> beforeInExecution attainment removal"
  using assms by blast

lemma the_objection_from_the_gifts_requires_a_missing_correspondence_with_at_least_one_gift:
  fixes corresponds :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and allegedlyMissing :: "'g"
  assumes "\<not> (\<exists> p. corresponds p allegedlyMissing)"
  shows "\<not> (\<forall> g. \<exists> p. corresponds p g)"
  using assms by blast

lemma different_petition_counts_by_themselves_rule_out_an_identical_number_of_explicit_clauses:
  fixes explicitCount :: "'t \<Rightarrow> nat"
    and luke matthew :: "'t"
  assumes "explicitCount luke = 5"
    "explicitCount matthew = 7"
  shows "explicitCount luke \<noteq> explicitCount matthew"
  using assms by simp

lemma the_prior_love_in_first_john_excludes_a_need_to_first_establish_divine_goodwill:
  fixes alreadyLoved needsToFirstObtainFavor :: "'p \<Rightarrow> bool"
    and petitioner :: "'p"
  assumes "alreadyLoved petitioner"
    "\<forall> p. alreadyLoved p \<longrightarrow> \<not> needsToFirstObtainFavor p"
  shows "\<not> needsToFirstObtainFavor petitioner"
  using assms by blast

lemma christs_institution_supplies_the_authority_invoked_by_the_contrary_for_this_form_of_prayer:
  fixes institutedByChrist authoritativeForPrayer :: "'f \<Rightarrow> bool"
    and receivedForm :: "'f"
  assumes "institutedByChrist receivedForm"
    "\<forall> f. institutedByChrist f \<longrightarrow> authoritativeForPrayer f"
  shows "authoritativeForPrayer receivedForm"
  using assms by blast

lemma asking_that_a_name_already_holy_be_held_holy_by_people_concerns_a_distinct_subject:
  fixes acknowledgesHoliness :: "'p \<Rightarrow> bool"
    and divineNameHoly :: "bool"
    and person :: "'p"
  assumes "divineNameHoly"
    "\<not> acknowledgesHoliness person"
  shows "divineNameHoly \<and> \<not> (\<forall> p. acknowledgesHoliness p)"
  using assms by blast

lemma priority_of_the_end_in_desire_is_compatible_with_priority_of_obstacle_removal_in_execution:
  fixes intendedBefore doneBefore :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and finalGood removingObstacle :: "'g"
  assumes "intendedBefore finalGood removingObstacle"
    "doneBefore removingObstacle finalGood"
    "\<forall> a b. doneBefore a b \<longrightarrow> \<not> doneBefore b a"
  shows "intendedBefore finalGood removingObstacle \<and> \<not> doneBefore finalGood removingObstacle"
  using assms by blast

datatype gift_read_with_petition = Chaste_Fear | Reverent_Piety | Gift_Of_Knowledge |
  Gift_Of_Fortitude | Gift_Of_Counsel | Gift_Of_Understanding | Gift_Of_Wisdom

fun gift_for_petition :: "lords_petition \<Rightarrow> gift_read_with_petition" where
  "gift_for_petition Holy_Name = Chaste_Fear"
| "gift_for_petition Coming_Kingdom = Reverent_Piety"
| "gift_for_petition Divine_Will = Gift_Of_Knowledge"
| "gift_for_petition Daily_Bread = Gift_Of_Fortitude"
| "gift_for_petition Forgiven_Debt = Gift_Of_Counsel"
| "gift_for_petition Resist_Temptation = Gift_Of_Understanding"
| "gift_for_petition Delivered_From_Evil = Gift_Of_Wisdom"

lemma augustines_sevenfold_reading_pairs_the_petitions_with_the_named_gifts_in_order:
  "map gift_for_petition petitions_in_order =
    [Chaste_Fear, Reverent_Piety, Gift_Of_Knowledge, Gift_Of_Fortitude,
     Gift_Of_Counsel, Gift_Of_Understanding, Gift_Of_Wisdom]"
  by (simp add: petitions_in_order_def)

fun separate_clause_in_luke :: "lords_petition \<Rightarrow> bool" where
  "separate_clause_in_luke Divine_Will = False"
| "separate_clause_in_luke Delivered_From_Evil = False"
| "separate_clause_in_luke _ = True"

lemma omitting_the_will_and_deliverance_as_separate_clauses_recovers_the_five_petitions_aquinas_counts_in_luke:
  "filter separate_clause_in_luke petitions_in_order =
    [Holy_Name, Coming_Kingdom, Daily_Bread, Forgiven_Debt, Resist_Temptation]"
  by (simp add: petitions_in_order_def)

lemma the_two_clauses_of_the_invocation_give_distinct_grounds_for_the_petitioners_confidence:
  fixes considersGoodwill considersPower confidentToAsk :: "'p \<Rightarrow> bool"
    and petitioner :: "'p"
  assumes "considersGoodwill petitioner"
    "considersPower petitioner"
    "\<forall> p. considersGoodwill p \<longrightarrow> considersPower p \<longrightarrow> confidentToAsk p"
  shows "confidentToAsk petitioner"
  using assms by blast

end
