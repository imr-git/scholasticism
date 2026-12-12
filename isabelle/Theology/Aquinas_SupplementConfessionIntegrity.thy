theory Aquinas_SupplementConfessionIntegrity
  imports Aquinas_SupplementConfessionEmergency
begin

lemma the_objector_extends_loss_of_spiritual_life_to_the_impossibility_of_all_confessional_speech:
  fixes sinner :: "'e"
    and charity spirituallyAlive canConfess :: "'e \<Rightarrow> bool"
  assumes "\<not> charity sinner"
      "(\<forall> x. spirituallyAlive x \<longrightarrow> charity x)"
      "(\<forall> x. canConfess x \<longrightarrow> spirituallyAlive x)"
  shows "\<not> canConfess sinner"
  using assms by blast

lemma necessity_of_charity_for_two_parts_does_not_transfer_to_a_third_without_a_common_condition:
  fixes contrition confession :: "'e"
    and partOfPenance requiresCharity :: "'e \<Rightarrow> bool"
  assumes "partOfPenance contrition"
      "partOfPenance confession"
      "requiresCharity contrition"
      "(\<forall> x y. partOfPenance x \<longrightarrow> partOfPenance y \<longrightarrow> requiresCharity x \<longrightarrow> requiresCharity y)"
  shows "requiresCharity confession"
  using assms by blast

lemma ongoing_attachment_conflicts_with_an_avowal_of_repudiation_if_that_is_what_confession_asserts:
  fixes penitent :: "'e"
    and remainsAttached trulyRepudiates truthfullyAvowsRepudiation :: "'e \<Rightarrow> bool"
  assumes "remainsAttached penitent"
      "(\<forall> x. remainsAttached x \<longrightarrow> \<not> trulyRepudiates x)"
      "(\<forall> x. truthfullyAvowsRepudiation x \<longrightarrow> trulyRepudiates x)"
  shows "\<not> truthfullyAvowsRepudiation penitent"
  using assms by blast

lemma making_certain_charity_necessary_for_knowing_that_one_confessed_would_make_that_knowledge_unavailable:
  fixes person :: "'e"
    and knowsHasCharity knowsHasConfessed :: "'e \<Rightarrow> bool"
  assumes "\<not> knowsHasCharity person"
      "(\<forall> x. knowsHasConfessed x \<longrightarrow> knowsHasCharity x)"
  shows "\<not> knowsHasConfessed person"
  using assms by blast

lemma the_loss_of_confessional_fruit_is_distinct_from_the_nonoccurrence_of_the_external_act:
  fixes penitent :: "'e"
    and hasDisclosed hasCharity obtainsFruit :: "'e \<Rightarrow> bool"
  assumes "hasDisclosed penitent"
      "\<not> hasCharity penitent"
      "(\<forall> x. obtainsFruit x \<longrightarrow> hasCharity x)"
  shows "hasDisclosed penitent \<and> \<not> obtainsFruit penitent"
  using assms by blast

lemma an_act_addressed_to_a_human_hearer_can_be_complete_as_disclosure_before_the_fruit_of_charity:
  fixes act :: "'e"
    and disclosedToPriest requiresPresentUnionForBareDisclosure hasPresentUnion :: "'e \<Rightarrow> bool"
  assumes "disclosedToPriest act"
      "\<not> hasPresentUnion act"
      "(\<forall> x. requiresPresentUnionForBareDisclosure x \<longrightarrow> disclosedToPriest x \<longrightarrow> hasPresentUnion x)"
  shows "\<not> requiresPresentUnionForBareDisclosure act"
  using assms by blast

lemma truth_about_the_deed_does_not_entail_conformity_to_the_end_of_confession:
  fixes avowal :: "'e"
    and trueReport rightlyOrderedToEnd :: "'e \<Rightarrow> bool"
  assumes "trueReport avowal"
      "\<not> rightlyOrderedToEnd avowal"
  shows "\<not> ((\<forall> x. trueReport x \<longrightarrow> rightlyOrderedToEnd x))"
  using assms by blast

lemma more_numerous_occasions_of_shame_would_yield_more_fruit_only_under_a_sufficient_count_measure:
  fixes divided whole :: "'e"
    and numberOfShameEpisodes fruit :: "'e \<Rightarrow> nat"
  assumes "numberOfShameEpisodes whole < numberOfShameEpisodes divided"
      "(\<forall> x y. numberOfShameEpisodes x < numberOfShameEpisodes y \<longrightarrow> fruit x < fruit y)"
  shows "fruit whole < fruit divided"
  using assms by blast

lemma separate_penalties_would_suffice_if_all_interactions_between_faults_were_absent:
  fixes firstTerm secondTerm interaction :: "nat"
  assumes "interaction = 0"
  shows "firstTerm + secondTerm + interaction = firstTerm + secondTerm"
  using assms by simp

lemma a_later_recollection_can_be_revealed_to_a_different_priest_without_an_original_deliberate_partition:
  fixes firstHearing laterHearing :: "'e"
    and forgotten :: "'f"
    and rememberedAt disclosedAt :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> rememberedAt forgotten firstHearing"
      "rememberedAt forgotten laterHearing"
      "disclosedAt forgotten laterHearing"
  shows "firstHearing \<noteq> laterHearing \<and> disclosedAt forgotten laterHearing"
  using assms by metis

lemma a_reserved_fault_could_be_omitted_only_if_the_priests_immediate_power_of_absolution_set_the_scope_of_disclosure:
  fixes reservedFault :: "'e"
    and canAbsolveHere mustDiscloseHere :: "'e \<Rightarrow> bool"
  assumes "\<not> canAbsolveHere reservedFault"
      "(\<forall> x. mustDiscloseHere x \<longrightarrow> canAbsolveHere x)"
  shows "\<not> mustDiscloseHere reservedFault"
  using assms by blast

lemma deliberately_dividing_a_confession_can_impede_penance_when_done_to_conceal_the_whole:
  fixes partition :: "'e"
    and disguisesWhole hypocritical impedesPenance :: "'e \<Rightarrow> bool"
  assumes "disguisesWhole partition"
      "(\<forall> x. disguisesWhole x \<longrightarrow> hypocritical x)"
      "(\<forall> x. hypocritical x \<longrightarrow> impedesPenance x)"
  shows "impedesPenance partition"
  using assms by blast

lemma integrity_of_penance_requires_integrity_in_a_constitutive_part_under_the_stated_part_rule:
  fixes caseOfPenance :: "'e"
    and wholePenanceIntegral confessionalPartIntegral :: "'e \<Rightarrow> bool"
  assumes "wholePenanceIntegral caseOfPenance"
      "(\<forall> x. wholePenanceIntegral x \<longrightarrow> confessionalPartIntegral x)"
  shows "confessionalPartIntegral caseOfPenance"
  using assms by blast

lemma having_more_occasions_of_shame_does_not_imply_a_greater_shame_at_disclosing_the_whole:
  fixes divided single :: "'e"
    and numberOfOccasions weightOfShame :: "'e \<Rightarrow> nat"
  assumes "numberOfOccasions single < numberOfOccasions divided"
      "weightOfShame divided < weightOfShame single"
  shows "\<not> ((\<forall> x y. numberOfOccasions x < numberOfOccasions y \<longrightarrow> weightOfShame x \<le> weightOfShame y))"
  using assms by (metis not_less)

lemma a_treatment_for_one_fault_can_be_inappropriate_for_another_fault_in_the_same_person:
  fixes remedy :: "'e"
    and first second :: "'f"
    and helps promotesFault :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "helps remedy first"
      "promotesFault remedy second"
  shows "(\<exists> x. helps x first \<and> promotesFault x second)"
  using assms by blast

lemma explicit_disclosure_of_the_newly_recalled_fault_can_be_combined_with_general_context_for_the_earlier_confession:
  fixes recalled earlier :: "'e"
    and explicitlyReports reportsInGeneral :: "'e \<Rightarrow> bool"
  assumes "explicitlyReports recalled"
      "reportsInGeneral earlier"
      "recalled \<noteq> earlier"
  shows "(\<exists> x y. x \<noteq> y \<and> explicitlyReports x \<and> reportsInGeneral y)"
  using assms by blast

lemma a_reserved_case_can_be_disclosed_for_assessment_and_then_referred_for_absolution:
  fixes fault :: "'e"
    and disclosed locallyAbsolvable referred :: "'e \<Rightarrow> bool"
  assumes "disclosed fault"
      "\<not> locallyAbsolvable fault"
      "(\<forall> x. disclosed x \<longrightarrow> \<not> locallyAbsolvable x \<longrightarrow> referred x)"
  shows "disclosed fault \<and> referred fault"
  using assms by blast

end
