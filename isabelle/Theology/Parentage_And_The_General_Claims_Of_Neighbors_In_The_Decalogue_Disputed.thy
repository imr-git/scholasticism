theory Parentage_And_The_General_Claims_Of_Neighbors_In_The_Decalogue_Disputed
  imports The_Sabbath_As_Moral_Command_And_Sign_Disputed Moral_Merit
begin

lemma omitting_a_dedicated_command_on_gratitude_excludes_one_on_piety_only_under_a_parity_assumption:
  fixes part named :: "'v \<Rightarrow> bool"
    and piety gratitude :: "'v"
  assumes "part piety \<and> part gratitude"
    "\<not> named gratitude"
    "\<forall> u v. part u \<longrightarrow> part v \<longrightarrow> named u \<longrightarrow> named v"
  shows "\<not> named piety"
  using assms by blast

lemma kinship_supplies_a_counterexample_to_an_exhaustive_parent_only_definition_of_piety:
  fixes parent owedPiety :: "'p \<Rightarrow> bool"
    and relative :: "'p"
  assumes "owedPiety relative"
    "\<not> parent relative"
  shows "\<not> (\<forall> p. owedPiety p \<longrightarrow> parent p)"
  using assms by blast

lemma naming_honor_alone_appears_insufficient_if_material_support_cannot_be_included_under_the_principal_obligation:
  fixes owed fallsUnderHonor :: "'a \<Rightarrow> bool"
    and maintenance :: "'a"
  assumes "owed maintenance"
    "\<not> fallsUnderHonor maintenance"
  shows "\<exists> a. owed a \<and> \<not> fallsUnderHonor a"
  using assms by blast

lemma the_two_cases_of_longevity_prevent_reading_the_promise_as_a_universal_empirical_equivalence:
  fixes honorsParents longLived :: "'p \<Rightarrow> bool"
    and first second :: "'p"
  assumes "honorsParents first \<and> \<not> longLived first"
    "longLived second \<and> \<not> honorsParents second"
  shows "\<not> (\<forall> p. honorsParents p \<longrightarrow> longLived p) \<and> \<not> (\<forall> p. longLived p \<longrightarrow> honorsParents p)"
  using assms by blast

lemma the_scriptural_precept_of_honoring_parents_reaches_a_neighbor_under_a_special_debt_of_origin:
  fixes proximateOrigin neighbor specialDebt :: "'p \<Rightarrow> bool"
    and parent :: "'p"
  assumes "proximateOrigin parent"
    "neighbor parent"
    "\<forall> p. proximateOrigin p \<longrightarrow> specialDebt p"
  shows "\<exists> p. neighbor p \<and> specialDebt p"
  by (rule the_parental_precept_connects_the_first_table_to_neighbor_love[where parent=parent and proximateOrigin=proximateOrigin]) (use assms in auto)+

lemma a_common_relation_of_origin_and_a_debt_arising_only_from_a_particular_favor_have_different_scopes:
  fixes bearsFilialDebt receivedThisFavor bearsThisGratitudeDebt :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<forall> p. bearsFilialDebt p"
    "\<not> receivedThisFavor person"
    "\<forall> p. bearsThisGratitudeDebt p \<longrightarrow> receivedThisFavor p"
  shows "\<exists> p. bearsFilialDebt p \<and> \<not> bearsThisGratitudeDebt p"
  using assms by blast

lemma an_obligation_derived_from_family_origin_can_be_taught_under_the_principal_command_of_filial_piety:
  fixes dependsOn includedUnder :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
    and kinship parentage :: "'d"
  assumes "dependsOn kinship parentage"
    "\<forall> d p. dependsOn d p \<longrightarrow> includedUnder d p"
  shows "includedUnder kinship parentage"
  using assms by blast

lemma the_priority_of_honor_in_the_parental_command_leaves_material_support_due_when_need_arises:
  fixes parent inNeed owedHonor owedSupport :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "parent person"
    "inNeed person"
    "\<forall> p. parent p \<longrightarrow> owedHonor p"
    "\<forall> p. parent p \<longrightarrow> inNeed p \<longrightarrow> owedSupport p"
  shows "owedHonor person \<and> owedSupport person"
  by (rule need_can_add_support_to_the_honor_owed_a_parent[where parent=parent and inNeed=inNeed]) (use assms in auto)+

lemma the_longevity_promised_for_filial_honor_is_a_qualified_good_ordered_to_final_recompense:
  fixes servesEnd qualifiedReward ultimateReward temporal :: "'g \<Rightarrow> bool"
    and longevity :: "'g"
  assumes "temporal longevity"
    "servesEnd longevity"
    "\<forall> x. servesEnd x \<longrightarrow> qualifiedReward x"
    "\<forall> x. temporal x \<longrightarrow> \<not> ultimateReward x"
  shows "qualifiedReward longevity \<and> \<not> ultimateReward longevity"
  by (rule temporal_goods_can_be_rewards_under_a_qualified_end[where servesParticularEnd=servesEnd and temporal=temporal]) (use assms in auto)+

lemma the_duty_of_paying_what_is_owed_cannot_be_inferred_from_an_absence_of_injury_alone:
  fixes avoidsInjury hasPaidWhatIsDue :: "'p \<Rightarrow> bool"
    and debtor :: "'p"
  assumes "avoidsInjury debtor"
    "\<not> hasPaidWhatIsDue debtor"
  shows "\<not> (\<forall> p. avoidsInjury p \<longrightarrow> hasPaidWhatIsDue p)"
  using assms by blast

lemma a_neighbor_can_be_wronged_in_a_way_not_expressly_named_in_the_last_six_precepts:
  fixes harmsNeighbor expresslyNamed :: "'a \<Rightarrow> bool"
    and wrong :: "'a"
  assumes "harmsNeighbor wrong"
    "\<not> expresslyNamed wrong"
  shows "\<not> (\<forall> a. harmsNeighbor a \<longrightarrow> expresslyNamed a)"
  using assms by blast

lemma the_objection_to_the_commands_against_desire_distinguishes_a_first_motion_from_a_voluntary_act:
  fixes firstMotion mortalFault :: "'a \<Rightarrow> bool"
    and stirring :: "'a"
  assumes "firstMotion stirring"
    "\<not> mortalFault stirring"
  shows "\<not> (\<forall> a. firstMotion a \<longrightarrow> mortalFault a)"
  using assms by blast

lemma priority_of_gravity_alone_would_force_the_objection_to_transfer_a_distinct_command_against_desire:
  fixes graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and namedDesire :: "'a \<Rightarrow> bool"
    and graverWrong lesserWrong :: "'a"
  assumes "graver graverWrong lesserWrong"
    "\<not> namedDesire graverWrong"
    "\<forall> a b. graver a b \<longrightarrow> namedDesire b \<longrightarrow> namedDesire a"
  shows "\<not> namedDesire lesserWrong"
  using assms by blast

lemma the_common_claim_of_justice_in_the_scriptural_commands_extends_to_the_unrelated_neighbor:
  fixes neighbor relative owedOrdinaryJustice :: "'p \<Rightarrow> bool"
    and stranger :: "'p"
  assumes "neighbor stranger"
    "\<not> relative stranger"
    "\<forall> p. neighbor p \<longrightarrow> owedOrdinaryJustice p"
  shows "\<exists> p. owedOrdinaryJustice p \<and> \<not> relative p"
  by (rule general_justice_extends_to_neighbors_without_a_special_family_tie[where stranger=stranger and neighbor=neighbor]) (use assms in auto)+

lemma a_universal_duty_to_refrain_from_injury_can_coexist_with_a_positive_service_owed_only_to_some:
  fixes neighbor protectedFromInjury owedThisService :: "'p \<Rightarrow> bool"
    and recipient other :: "'p"
  assumes "\<forall> p. neighbor p \<longrightarrow> protectedFromInjury p"
    "neighbor recipient \<and> neighbor other"
    "owedThisService recipient \<and> \<not> owedThisService other"
  shows "(protectedFromInjury recipient \<and> protectedFromInjury other) \<and> \<not> (\<forall> p. neighbor p \<longrightarrow> owedThisService p)"
  using assms by blast

lemma a_speech_wrong_can_fall_under_the_heading_of_false_witness_by_specification:
  fixes detraction underWitnessCommand prohibited :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "detraction act"
    "\<forall> a. detraction a \<longrightarrow> underWitnessCommand a"
    "\<forall> a. underWitnessCommand a \<longrightarrow> prohibited a"
  shows "prohibited act"
  by (rule a_further_moral_precept_can_specify_false_witness[where falseJudgment=detraction and bearsFalseWitness=underWitnessCommand]) (use assms in auto)+

lemma a_first_motion_without_consent_to_act_or_to_delight_falls_outside_the_direct_prohibition_of_consent:
  fixes firstMotion consentToActOrDelight completedFault :: "'a \<Rightarrow> bool"
    and motion :: "'a"
  assumes "firstMotion motion"
    "\<not> consentToActOrDelight motion"
    "\<forall> a. completedFault a \<longrightarrow> consentToActOrDelight a"
  shows "firstMotion motion \<and> \<not> completedFault motion"
  by (rule a_first_disturbance_can_stop_short_of_completed_consent[where consents=consentToActOrDelight]) (use assms in auto)+

lemma the_representation_of_a_wrong_as_pleasant_or_useful_explains_the_distinct_address_to_desire:
  fixes appearsPleasant appearsUseful appearsGood :: "'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "appearsPleasant first"
    "appearsUseful second"
    "\<forall> a. appearsPleasant a \<or> appearsUseful a \<longrightarrow> appearsGood a"
  shows "appearsGood first \<and> appearsGood second"
  using assms by blast

end
