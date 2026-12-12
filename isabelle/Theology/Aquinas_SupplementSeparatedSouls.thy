theory Aquinas_SupplementSeparatedSouls
  imports Aquinas_SupplementMarriageLaw
begin

lemma a_place_assigned_by_fittingness_does_not_entail_corporeal_dependence:
  fixes soul :: "'e"
    and heaven :: "'f"
    and participates :: "'e \<Rightarrow> bool"
    and assignedTo dependsOn :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "participates soul"
      "(\<forall> x. participates x \<longrightarrow> assignedTo x heaven)"
      "\<not> dependsOn soul heaven"
  shows "assignedTo soul heaven \<and> \<not> dependsOn soul heaven"
  using assms by blast

lemma an_outstanding_impediment_qualifies_immediate_reception:
  fixes soul :: "'e"
    and deservesGlory owesPurification immediatelyReceives eventuallyReceives :: "'e \<Rightarrow> bool"
  assumes "deservesGlory soul"
      "owesPurification soul"
      "(\<forall> x. deservesGlory x \<longrightarrow> eventuallyReceives x)"
      "(\<forall> x. owesPurification x \<longrightarrow> \<not> immediatelyReceives x)"
  shows "eventuallyReceives soul \<and> \<not> immediatelyReceives soul"
  using assms by blast

lemma a_temporary_appearance_need_not_change_a_final_assignment:
  fixes soul :: "'e"
    and temporarilyAppears finalAssignmentRevoked :: "'e \<Rightarrow> bool"
  assumes "temporarilyAppears soul"
      "\<not> finalAssignmentRevoked soul"
  shows "\<not> ((\<forall> x. temporarilyAppears x \<longrightarrow> finalAssignmentRevoked x))"
  using assms by blast

lemma two_descriptions_once_coinstantiated_can_subsequently_diverge:
  fixes before after :: "'e"
    and restOfFaith delayedVision :: "'e \<Rightarrow> bool"
  assumes "restOfFaith before"
      "delayedVision before"
      "restOfFaith after"
      "\<not> delayedVision after"
  shows "((\<exists> x. restOfFaith x \<and> delayedVision x)) \<and> \<not> ((\<forall> x. restOfFaith x \<longrightarrow> delayedVision x))"
  using assms by blast

lemma the_distinction_of_conditions_does_not_depend_on_placing_them_in_different_regions:
  fixes fathers damned :: "'e"
    and region :: "'e \<Rightarrow> 'f"
    and tormented :: "'e \<Rightarrow> bool"
  assumes "region fathers = region damned"
      "\<not> tormented fathers"
      "tormented damned"
  shows "region fathers = region damned \<and> fathers \<noteq> damned"
  using assms by metis

lemma the_presence_of_hope_distinguishes_two_subjects_of_deprivation:
  fixes father child :: "'e"
    and hopesForVision :: "'e \<Rightarrow> bool"
  assumes "hopesForVision father"
      "\<not> hopesForVision child"
  shows "father \<noteq> child"
  using assms by metis

lemma different_grounds_for_delay_distinguish_temporary_conditions:
  fixes penitent father :: "'e"
    and awaitsVision personalDebt commonHistoricalObstacle :: "'e \<Rightarrow> bool"
  assumes "awaitsVision penitent \<and> personalDebt penitent"
      "awaitsVision father \<and> commonHistoricalObstacle father"
      "\<not> personalDebt father"
  shows "((\<exists> x. awaitsVision x \<and> personalDebt x)) \<and> ((\<exists> x. awaitsVision x \<and> \<not> personalDebt x \<and> commonHistoricalObstacle x))"
  using assms by blast

lemma remaining_as_a_root_differs_from_remaining_as_an_exercisable_power:
  fixes soul :: "'e"
    and separated retainsSource presentlyHasOrganicPower :: "'e \<Rightarrow> bool"
  assumes "separated soul"
      "(\<forall> x. separated x \<longrightarrow> retainsSource x)"
      "(\<forall> x. separated x \<longrightarrow> \<not> presentlyHasOrganicPower x)"
  shows "retainsSource soul \<and> \<not> presentlyHasOrganicPower soul"
  using assms by blast

lemma the_need_for_a_living_organ_excludes_present_sensation_in_separation:
  fixes soul :: "'e"
    and actualSensation hasOrgan :: "'e \<Rightarrow> bool"
  assumes "\<not> hasOrgan soul"
      "(\<forall> x. actualSensation x \<longrightarrow> hasOrgan x)"
  shows "\<not> actualSensation soul"
  using assms by blast

lemma an_instrument_can_afflict_a_spirit_through_an_imposed_restraint:
  fixes soul :: "'e"
    and detained perceivedAsHarm afflicted :: "'e \<Rightarrow> bool"
  assumes "detained soul"
      "(\<forall> x. detained x \<longrightarrow> perceivedAsHarm x)"
      "(\<forall> x. perceivedAsHarm x \<longrightarrow> afflicted x)"
  shows "afflicted soul"
  using assms by blast

lemma satisfaction_can_be_assigned_without_transferring_the_other_persons_state:
  fixes benefactor recipient :: "'e"
    and assigns :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and helpedInDebt advancesInPersonalMerit :: "'e \<Rightarrow> bool"
  assumes "assigns benefactor recipient"
      "(\<forall> x y. assigns x y \<longrightarrow> helpedInDebt y)"
      "\<not> advancesInPersonalMerit recipient"
  shows "helpedInDebt recipient \<and> \<not> advancesInPersonalMerit recipient"
  using assms by blast

lemma charity_across_death_can_support_relief_without_a_change_of_final_state:
  fixes deceased :: "'e"
    and unitedInCharity reliefPossible stateChanges :: "'e \<Rightarrow> bool"
  assumes "unitedInCharity deceased"
      "(\<forall> x. unitedInCharity x \<longrightarrow> reliefPossible x)"
      "\<not> stateChanges deceased"
  shows "reliefPossible deceased \<and> \<not> stateChanges deceased"
  using assms by blast

lemma the_sacramental_work_and_the_ministers_own_merit_can_diverge:
  fixes rite :: "'e"
    and validOffering fruit personalMerit :: "'e \<Rightarrow> bool"
  assumes "validOffering rite"
      "(\<forall> x. validOffering x \<longrightarrow> fruit x)"
      "\<not> personalMerit rite"
  shows "fruit rite \<and> \<not> personalMerit rite"
  using assms by blast

lemma satisfaction_for_one_debt_and_merit_for_the_agent_have_different_subjects:
  fixes giver recipient :: "'e"
    and satisfied meritorious :: "'e \<Rightarrow> bool"
  assumes "satisfied recipient"
      "\<not> satisfied giver"
      "meritorious giver"
  shows "satisfied recipient \<and> meritorious giver \<and> \<not> satisfied giver"
  using assms by blast

lemma a_fixed_final_penalty_excludes_the_ordinary_effect_of_suffrage:
  fixes soul :: "'e"
    and finalPenalty remissible helpedByOrdinarySuffrage :: "'e \<Rightarrow> bool"
  assumes "finalPenalty soul"
      "(\<forall> x. finalPenalty x \<longrightarrow> \<not> remissible x)"
      "(\<forall> x. helpedByOrdinarySuffrage x \<longrightarrow> remissible x)"
  shows "\<not> helpedByOrdinarySuffrage soul"
  using assms by blast

lemma an_outstanding_satisfactory_debt_can_be_addressed_by_anothers_offering:
  fixes giver soul :: "'e"
    and offersFor :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and purgatorialDebt relief :: "'e \<Rightarrow> bool"
  assumes "offersFor giver soul"
      "purgatorialDebt soul"
      "(\<forall> x y. offersFor x y \<longrightarrow> purgatorialDebt y \<longrightarrow> relief y)"
  shows "relief soul"
  using assms by blast

lemma a_suffrage_that_does_not_change_status_cannot_supply_the_missing_status:
  fixes child :: "'e"
    and requiresChange helped :: "'e \<Rightarrow> bool"
  assumes "requiresChange child"
      "(\<forall> x. requiresChange x \<longrightarrow> \<not> helped x)"
  shows "\<not> helped child"
  using assms by blast

lemma assistance_in_a_respect_requires_need_in_that_respect:
  fixes saint :: "'e"
    and helpedIn needyIn :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<forall> r. \<not> needyIn saint r)"
      "(\<forall> x r. helpedIn x r \<longrightarrow> needyIn x r)"
  shows "\<not> ((\<exists> r. helpedIn saint r))"
  using assms by blast

lemma communion_and_directed_intention_explain_the_principal_suffrages:
  fixes eucharist alms prayer :: "'e"
    and expressesCharity directedToOther recommended :: "'e \<Rightarrow> bool"
  assumes "expressesCharity eucharist"
      "expressesCharity alms"
      "directedToOther prayer"
      "(\<forall> x. expressesCharity x \<or> directedToOther x \<longrightarrow> recommended x)"
  shows "recommended eucharist \<and> recommended alms \<and> recommended prayer"
  using assms by blast

lemma suffrage_for_the_dead_does_not_confer_unrestricted_jurisdiction:
  fixes grant :: "'e"
    and suitableCause efficacious :: "'e \<Rightarrow> bool"
  assumes "\<not> suitableCause grant"
      "(\<forall> x. efficacious x \<longrightarrow> suitableCause x)"
  shows "\<not> efficacious grant"
  using assms by blast

lemma burial_can_help_indirectly_through_the_prayers_it_evokes:
  fixes funeral :: "'e"
    and movesCompassion promptsPrayer indirectBenefit :: "'e \<Rightarrow> bool"
  assumes "movesCompassion funeral"
      "(\<forall> x. movesCompassion x \<longrightarrow> promptsPrayer x)"
      "(\<forall> x. promptsPrayer x \<longrightarrow> indirectBenefit x)"
  shows "indirectBenefit funeral"
  using assms by blast

lemma a_designated_satisfaction_has_a_specific_beneficiary:
  fixes recipient other :: "'e"
    and creditedWithOffering :: "'e \<Rightarrow> bool"
  assumes "creditedWithOffering recipient"
      "(\<forall> x. creditedWithOffering x \<longrightarrow> x = recipient)"
      "other \<noteq> recipient"
  shows "creditedWithOffering recipient \<and> \<not> creditedWithOffering other"
  using assms by blast

lemma sharing_a_fixed_satisfactory_value_can_reduce_an_individual_share:
  fixes individual shared :: "nat"
  assumes "0 < shared"
      "individual = shared + shared"
  shows "shared < individual"
  using assms by simp

lemma earlier_completion_and_equal_final_remission_are_compatible:
  fixes first second :: "'e"
    and completionAt :: "'e \<Rightarrow> nat"
    and finallyFree :: "'e \<Rightarrow> bool"
  assumes "completionAt first < completionAt second"
      "(\<forall> x. finallyFree x)"
  shows "completionAt first < completionAt second \<and> finallyFree first \<and> finallyFree second"
  using assms by blast

lemma knowledge_of_petitions_follows_from_the_assigned_ministry_of_intercession:
  fixes saint :: "'e"
    and petition :: "'f"
    and necessaryForOffice knownInWord :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "necessaryForOffice saint petition"
      "(\<forall> x y. necessaryForOffice x y \<longrightarrow> knownInWord x y)"
  shows "knownInWord saint petition"
  using assms by blast

lemma mediated_return_to_god_can_pass_through_the_requested_intercessor:
  fixes petitioner saint god :: "'e"
    and asks intercedesWith :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "asks petitioner saint"
      "intercedesWith saint god"
  shows "(\<exists> intermediary. asks petitioner intermediary \<and> intercedesWith intermediary god)"
  using assms by blast

lemma an_antecedent_desire_need_not_be_a_petition_willed_absolutely:
  fixes petition :: "'e"
    and desiredAntecedently absolutelyWilled fulfilled :: "'e \<Rightarrow> bool"
  assumes "desiredAntecedently petition"
      "\<not> fulfilled petition"
      "(\<forall> x. absolutelyWilled x \<longrightarrow> fulfilled x)"
  shows "desiredAntecedently petition \<and> \<not> absolutelyWilled petition"
  using assms by blast

end
