theory Natural_Function_Pauline_Stewardship_And_The_Causal_Senses_Of_Capital_Disputed
  imports The_Scopes_Of_A_Name_And_The_Difference_Between_Sensible_Intensity_And_Fault_Disputed
begin

lemma aristotles_designation_of_a_residue_of_nutrition_does_not_decide_whether_it_serves_another_function:
  fixes residue servesGeneration :: "'g \<Rightarrow> bool"
    and first other :: "'g"
  assumes "residue first \<and> residue other"
    "servesGeneration first \<and> \<not> servesGeneration other"
  shows "\<not> (\<forall> a b. residue a \<longrightarrow> residue b \<longrightarrow> (servesGeneration a \<longleftrightarrow> servesGeneration b))"
  using assms by blast

lemma a_claim_of_bodily_ownership_does_not_alone_settle_every_question_of_obligation:
  fixes usesOwn owesDuty unrestricted :: "'a \<Rightarrow> bool"
    and action :: "'a"
  assumes "usesOwn action"
    "owesDuty action"
    "\<forall> a. owesDuty a \<longrightarrow> \<not> unrestricted a"
  shows "\<not> (\<forall> a. usesOwn a \<longrightarrow> unrestricted a)"
  using assms by blast

lemma the_absence_of_a_widely_observed_contrary_does_not_establish_the_absence_of_every_contrary:
  fixes common contrary :: "'a \<Rightarrow> bool"
    and rareCase :: "'a"
  assumes "\<forall> a. common a \<longrightarrow> \<not> contrary a"
    "contrary rareCase"
  shows "\<not> common rareCase \<and> \<not> (\<forall> a. \<not> contrary a)"
  using assms by blast

lemma the_ephesians_prohibition_supports_the_further_judgment_only_under_a_rule_about_what_the_prohibition_aims_to_prevent:
  fixes prohibited :: "'a \<Rightarrow> bool"
    and prohibitedFor :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and drunkenness disorder :: "'a"
  assumes "prohibited drunkenness"
    "prohibitedFor drunkenness disorder"
    "\<forall> a b. prohibited a \<longrightarrow> prohibitedFor a b \<longrightarrow> prohibited b"
  shows "prohibited disorder"
  using assms by blast

lemma pauls_list_in_galatians_five_supplies_a_distinct_scriptural_ground_for_the_judgment:
  fixes listed disordered :: "'a \<Rightarrow> bool"
    and conduct :: "'a"
  assumes "listed conduct"
    "\<forall> a. listed a \<longrightarrow> disordered a"
  shows "disordered conduct"
  using assms by blast

lemma what_aquinas_calls_a_residue_of_one_process_may_still_have_a_role_in_another:
  fixes residue :: "'g \<Rightarrow> bool"
    and serves :: "'g \<Rightarrow> 'f \<Rightarrow> bool"
    and item :: "'g"
    and generation :: "'f"
  assumes "residue item"
    "serves item generation"
  shows "\<not> (\<forall> g. residue g \<longrightarrow> (\<forall> f. \<not> serves g f))"
  using assms by blast

lemma pauls_language_of_being_bought_at_a_price_introduces_a_theological_premise_of_stewardship:
  fixes bodilyUse contraryToDueOrder violatesDuty :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "bodilyUse act"
    "contraryToDueOrder act"
    "\<forall> a. bodilyUse a \<longrightarrow> contraryToDueOrder a \<longrightarrow> violatesDuty a"
  shows "violatesDuty act"
  using assms by blast

lemma the_relative_rarity_of_insensibility_is_compatible_with_its_being_a_contrary_in_the_authors_classification:
  fixes commonlySeen contrary :: "'a \<Rightarrow> bool"
    and caseAtIssue :: "'a"
  assumes "contrary caseAtIssue"
    "\<not> commonlySeen caseAtIssue"
  shows "(\<exists> a. contrary a) \<and> \<not> (\<forall> a. contrary a \<longrightarrow> commonlySeen a)"
  using assms by blast

lemma a_fault_can_have_an_origin_in_another_vice_without_losing_its_ability_to_supply_a_further_motive:
  fixes motivates :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and first intermediate later :: "'v"
  assumes "motivates first intermediate"
    "motivates intermediate later"
  shows "\<exists> v. (\<exists> p. motivates p v) \<and> (\<exists> q. motivates v q)"
  by (rule the_general_role_of_pride_allows_vainglory_to_receive_a_motive_and_to_supply_one[where motivates=motivates and pride=first and vainglory=intermediate and boast=later, OF assms])

lemma isidores_origin_in_pride_would_exclude_a_capital_vice_only_if_no_capital_vice_had_an_origin:
  fixes arisesFrom :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and capital :: "'v \<Rightarrow> bool"
    and lust pride :: "'v"
  assumes "arisesFrom lust pride"
    "\<forall> v w. capital v \<longrightarrow> \<not> arisesFrom v w"
  shows "\<not> capital lust"
  by (rule an_origin_in_pride_excludes_capital_status_only_if_capital_causes_must_themselves_have_no_origin[where arisesFrom=arisesFrom and capital=capital and vainglory=lust and pride=pride, OF assms])

lemma a_noncapital_vice_may_remove_a_restraint_without_becoming_the_end_for_which_the_later_choice_is_made:
  fixes removesRestraint suppliesEnd :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and despair later :: "'v"
  assumes "removesRestraint despair later"
    "\<not> suppliesEnd despair later"
  shows "\<not> (\<forall> x y. removesRestraint x y \<longrightarrow> suppliesEnd x y)"
  using assms by blast

lemma gregorys_capital_classification_takes_effect_through_the_end_for_which_the_associated_act_is_chosen:
  fixes forEndOf guidedBy :: "'a \<Rightarrow> 'v \<Rightarrow> bool"
    and capital :: "'v \<Rightarrow> bool"
    and vice :: "'v"
    and act :: "'a"
  assumes "capital vice"
    "forEndOf act vice"
    "\<forall> a v. capital v \<longrightarrow> forEndOf a v \<longrightarrow> guidedBy a v"
  shows "guidedBy act vice"
  by (rule a_capital_vice_directs_other_faults_by_the_end[where forEndOf=forEndOf and guidedBy=guidedBy and capital=capital and v=vice and a=act, OF assms])

lemma a_material_occasion_from_gluttony_and_an_end_sought_in_a_further_fault_are_distinct_causal_relations:
  fixes occasion finalMotive :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and gluttony lust further :: "'v"
  assumes "occasion gluttony lust"
    "finalMotive lust further"
  shows "\<exists> v. (\<exists> x. occasion x v) \<and> (\<exists> y. finalMotive v y)"
  using assms by blast

lemma aquinas_applies_his_account_of_prides_general_role_to_a_further_capital_vice:
  fixes motivates :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and pride lust further :: "'v"
  assumes "motivates pride lust"
    "motivates lust further"
  shows "\<exists> v. (\<exists> p. motivates p v) \<and> (\<exists> q. motivates v q)"
  by (rule the_general_role_of_pride_allows_vainglory_to_receive_a_motive_and_to_supply_one[where motivates=motivates and pride=pride and vainglory=lust and boast=further, OF assms])

lemma where_a_persons_restraint_relies_on_hope_despair_can_remove_that_motive_to_refrain:
  fixes persists reliesOnHope despairs :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "despairs person"
    "\<forall> p. despairs p \<longrightarrow> \<not> reliesOnHope p"
    "persists person \<longrightarrow> reliesOnHope person"
  shows "\<not> persists person"
  by (rule despair_can_remove_a_motive_to_persist_in_good_work[where continues=persists and reliesOnHope=reliesOnHope and despairs=despairs and worker=person, OF assms])

end
