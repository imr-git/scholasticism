theory Aquinas_TertiaRemission
  imports Aquinas_TertiaPenanceAndVirtue
begin

lemma remissibility_follows_from_the_possibility_of_repentance_and_the_sufficiency_of_the_passion:
  fixes faultOfWayfarer canRepent efficacySuffices remissible :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. faultOfWayfarer x \<longrightarrow> canRepent x)"
      "(\<forall> x. faultOfWayfarer x \<longrightarrow> efficacySuffices x)"
      "(\<forall> x. \<not> remissible x \<longrightarrow> \<not> canRepent x \<or> \<not> efficacySuffices x)"
  shows "(\<forall> x. faultOfWayfarer x \<longrightarrow> remissible x)"
  using assms by blast

lemma forgiveness_of_deliberate_mortal_sin_requires_a_changed_will:
  fixes person :: "'e"
    and forgiven restoredFriendship nowRejectsFault penitentialAct :: "'e \<Rightarrow> bool"
  assumes "forgiven person"
      "(\<forall> x. forgiven x \<longrightarrow> restoredFriendship x)"
      "(\<forall> x. restoredFriendship x \<longrightarrow> nowRejectsFault x)"
      "(\<forall> x. nowRejectsFault x \<longrightarrow> penitentialAct x)"
  shows "penitentialAct person"
  using assms by blast

lemma remission_by_grace_excludes_retaining_another_mortal_fault_in_the_same_subject:
  fixes person :: "'e"
    and first second :: "'f"
    and remitted remainsMortal :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and inGrace :: "'e \<Rightarrow> bool"
  assumes "remitted person first"
      "(\<forall> x z. remitted x z \<longrightarrow> inGrace x)"
      "(\<forall> x z. remainsMortal x z \<longrightarrow> \<not> inGrace x)"
  shows "\<not> remainsMortal person second"
  using assms by blast

lemma reconciliation_can_end_eternal_liability_while_a_temporal_debt_remains:
  fixes person :: "'e"
    and reunited eternallyLiable temporallyLiable :: "'e \<Rightarrow> bool"
  assumes "reunited person"
      "(\<forall> x. reunited x \<longrightarrow> \<not> eternallyLiable x)"
      "temporallyLiable person"
  shows "\<not> eternallyLiable person \<and> temporallyLiable person"
  using assms by blast

lemma withdrawal_of_a_ruling_habit_does_not_entail_removal_of_every_remaining_disposition:
  fixes person :: "'e"
    and faultDominates retainsTrace forgiven :: "'e \<Rightarrow> bool"
  assumes "forgiven person"
      "(\<forall> x. forgiven x \<longrightarrow> \<not> faultDominates x)"
      "retainsTrace person"
  shows "retainsTrace person \<and> \<not> faultDominates person"
  using assms by blast

lemma penitential_agency_can_include_the_penitents_matter_and_the_ministers_completing_act:
  fixes penitentialAct absolution :: "'e"
    and pardon :: "'f"
    and materialContribution completingContribution :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "materialContribution penitentialAct pardon"
      "completingContribution absolution pardon"
  shows "(\<exists> x y. materialContribution x pardon \<and> completingContribution y pardon)"
  using assms by blast

lemma rejection_included_in_a_general_movement_of_charity_need_not_be_explicit_recollection:
  fixes person :: "'e"
    and fault :: "'f"
    and explicitlyRecalls implicitlyRejects :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and ferventCharity :: "'e \<Rightarrow> bool"
  assumes "ferventCharity person"
      "(\<forall> z. ferventCharity person \<longrightarrow> implicitlyRejects person z)"
      "\<not> explicitlyRecalls person fault"
  shows "implicitlyRejects person fault \<and> \<not> explicitlyRecalls person fault"
  using assms by blast

lemma an_act_of_existing_charity_can_remove_a_venial_obstacle_without_a_new_infusion:
  fixes person :: "'e"
    and actsInCharity undoesDisorderedAttachment requiresNewInfusion :: "'e \<Rightarrow> bool"
  assumes "actsInCharity person"
      "(\<forall> x. actsInCharity x \<longrightarrow> undoesDisorderedAttachment x)"
      "\<not> requiresNewInfusion person"
  shows "undoesDisorderedAttachment person \<and> \<not> requiresNewInfusion person"
  using assms by blast

lemma explicit_detestation_and_fervent_reverence_can_reach_the_same_penitential_condition:
  fixes explicitlyDetests ferventlyReveres rejectsFault :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. explicitlyDetests x \<longrightarrow> rejectsFault x)"
      "(\<forall> x. ferventlyReveres x \<longrightarrow> rejectsFault x)"
  shows "(\<forall> x. explicitlyDetests x \<or> ferventlyReveres x \<longrightarrow> rejectsFault x)"
  using assms by blast

lemma an_unremitted_mortal_fault_excludes_the_grace_required_for_remission_of_a_venial_fault:
  fixes person :: "'e"
    and mortalFaultRemains hasGrace venialFaultRemitted :: "'e \<Rightarrow> bool"
  assumes "mortalFaultRemains person"
      "(\<forall> x. mortalFaultRemains x \<longrightarrow> \<not> hasGrace x)"
      "(\<forall> x. venialFaultRemitted x \<longrightarrow> hasGrace x)"
  shows "\<not> venialFaultRemitted person"
  using assms by blast

lemma a_new_fault_can_reintroduce_liability_without_undoing_the_historical_pardon:
  fixes laterAct :: "'e"
    and addsIngratitude incursNewLiability cancelsEarlierPardon :: "'e \<Rightarrow> bool"
  assumes "addsIngratitude laterAct"
      "(\<forall> x. addsIngratitude x \<longrightarrow> incursNewLiability x)"
      "\<not> cancelsEarlierPardon laterAct"
  shows "incursNewLiability laterAct \<and> \<not> cancelsEarlierPardon laterAct"
  using assms by blast

lemma refusal_to_forgive_can_oppose_both_a_benefit_and_the_specific_form_of_that_benefit:
  fixes refusal :: "'e"
    and opposesForm opposesBenefit aggravates :: "'e \<Rightarrow> bool"
  assumes "opposesForm refusal"
      "(\<forall> x. opposesForm x \<longrightarrow> opposesBenefit x)"
      "(\<forall> x. opposesBenefit x \<longrightarrow> aggravates x)"
  shows "opposesForm refusal \<and> aggravates refusal"
  using assms by blast

lemma the_measure_of_later_ingratitude_need_not_equal_the_entire_earlier_debt:
  fixes earlierDebt laterAggravation :: "nat"
  assumes "laterAggravation < earlierDebt"
  shows "laterAggravation \<noteq> earlierDebt"
  using assms by auto

lemma a_general_circumstance_of_ingratitude_need_not_be_a_separately_intended_contempt:
  fixes laterSin :: "'e"
    and afterBenefit specificallyIntendsContempt generalIngratitude distinctIngratitude :: "'e \<Rightarrow> bool"
  assumes "afterBenefit laterSin"
      "\<not> specificallyIntendsContempt laterSin"
      "(\<forall> x. afterBenefit x \<longrightarrow> generalIngratitude x)"
      "(\<forall> x. distinctIngratitude x \<longrightarrow> specificallyIntendsContempt x)"
  shows "generalIngratitude laterSin \<and> \<not> distinctIngratitude laterSin"
  using assms by blast

end
