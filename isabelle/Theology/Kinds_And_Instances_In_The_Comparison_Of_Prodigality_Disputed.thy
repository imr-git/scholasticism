theory Kinds_And_Instances_In_The_Comparison_Of_Prodigality_Disputed
  imports Capital_Vices_And_The_Relationship_Between_Gregorys_And_Isidores_Lists_Disputed Prodigality_And_Measure
begin

lemma coexistence_in_one_person_refutes_opposition_only_when_both_descriptions_apply_in_the_same_respect:
  fixes prodigal illiberal :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "prodigal person"
    "illiberal person"
  shows "\<not> (\<forall> p. prodigal p \<longrightarrow> \<not> illiberal p)"
  using assms by blast

lemma the_objection_about_passions_treats_deficient_attachment_as_falling_outside_the_entire_subject_matter:
  fixes opposed concernsAffection :: "'v \<Rightarrow> bool"
    and prodigality :: "'v"
  assumes "\<forall> v. opposed v \<longrightarrow> concernsAffection v"
    "\<not> concernsAffection prodigality"
  shows "\<not> opposed prodigality"
  using assms by blast

lemma the_prodigal_sons_expenditure_on_pleasure_would_specify_every_case_only_if_its_end_were_universal:
  fixes prodigal aimsAtPleasure :: "'a \<Rightarrow> bool"
    and son :: "'a"
  assumes "prodigal son \<and> aimsAtPleasure son"
  shows "\<exists> a. prodigal a \<and> aimsAtPleasure a"
  using assms by blast

lemma aristotles_two_extremes_lie_on_opposite_sides_of_the_measure_in_giving:
  fixes given measure :: nat
  assumes "given < measure"
  shows "\<not> measure < given"
  using assms by simp

lemma one_person_can_exceed_a_measure_in_giving_and_a_different_measure_in_acquiring:
  fixes dueGift dueAcquisition :: nat
  shows "\<exists>given::nat. \<exists>acquired::nat. dueGift < given \<and> dueAcquisition < acquired"
  apply (rule exI[where x="dueGift+1"])
  apply (rule exI[where x="dueAcquisition+1"])
  by simp

lemma deficiency_as_well_as_excess_in_concern_for_possessions_is_a_relation_to_the_same_affective_measure:
  fixes care measure :: nat
  assumes "care < measure \<or> measure < care"
  shows "care \<noteq> measure" using assms by auto

lemma an_instance_of_prodigality_without_an_intemperate_end_is_consistent_with_a_frequent_association:
  fixes excessiveOutlay aimsAtBodilyPleasure :: "'a \<Rightarrow> bool"
    and careless :: "'a"
  assumes "excessiveOutlay careless"
    "\<not> aimsAtBodilyPleasure careless"
  shows "\<not> (\<forall> a. excessiveOutlay a \<longrightarrow> aimsAtBodilyPleasure a)"
  using assms by blast

lemma the_objection_from_first_timothy_reads_the_root_of_all_evils_as_a_cause_of_every_individual_fault:
  fixes sinful rootedInAvarice :: "'a \<Rightarrow> bool"
    and prodigalAct :: "'a"
  assumes "\<forall> a. sinful a \<longrightarrow> rootedInAvarice a"
    "\<not> rootedInAvarice prodigalAct"
  shows "\<not> sinful prodigalAct"
  using assms by blast

lemma pauls_praise_of_readiness_to_share_would_commend_prodigality_only_if_readiness_sufficed_for_good_giving:
  fixes givesReadily commendable :: "'a \<Rightarrow> bool"
    and lavish :: "'a"
  assumes "givesReadily lavish"
    "\<forall> a. givesReadily a \<longrightarrow> commendable a"
  shows "commendable lavish"
  using assms by blast

lemma a_comprehensive_gift_commanded_in_matthew_is_a_counterexample_to_any_account_requiring_all_such_gifts_to_be_faulty:
  fixes givesAll faulty :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "givesAll gift"
    "\<not> faulty gift"
  shows "\<not> (\<forall> a. givesAll a \<longrightarrow> faulty a)"
  using assms by blast

lemma the_censure_of_the_prodigal_son_in_luke_provides_a_case_of_expenditure_under_blame:
  fixes prodigal censured :: "'a \<Rightarrow> bool"
    and son :: "'a"
  assumes "prodigal son"
    "censured son"
  shows "\<exists> a. prodigal a \<and> censured a"
  using assms by blast

lemma an_acquisitive_instance_of_every_kind_is_compatible_with_an_instance_without_an_acquisitive_motive:
  fixes k :: "'kind"
  shows "(\<forall>t::'kind. \<exists>e::'kind \<times> bool. fst e = t \<and> snd e = True) \<and>
    (\<exists>e::'kind \<times> bool. fst e = k \<and> snd e \<noteq> True)"
proof
  show "\<forall>t::'kind. \<exists>e::'kind \<times> bool. fst e = t \<and> snd e = True"
  proof
    fix t :: 'kind
    show "\<exists>e::'kind \<times> bool. fst e = t \<and> snd e = True"
      by (rule exI[where x="(t,True)"]) simp
  qed
  show "\<exists>e::'kind \<times> bool. fst e = k \<and> snd e \<noteq> True"
    by (rule exI[where x="(k,False)"]) simp
qed

lemma easy_giving_can_fail_the_precept_when_the_recipient_or_purpose_is_unfitting:
  fixes givesReadily fittingRecipient fulfillsPrecept :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "givesReadily gift"
    "\<not> fittingRecipient gift"
    "\<forall> a. fulfillsPrecept a \<longrightarrow> fittingRecipient a"
  shows "givesReadily gift \<and> \<not> fulfillsPrecept gift"
  using assms by blast

lemma a_fitting_gift_of_everything_in_following_christ_can_be_distinguished_from_excess_beyond_what_is_due:
  fixes givesAll exceedsDue fittingToVocation :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "givesAll gift"
    "fittingToVocation gift"
    "\<forall> a. fittingToVocation a \<longrightarrow> \<not> exceedsDue a"
  shows "\<not> (\<forall> a. givesAll a \<longrightarrow> exceedsDue a)"
  using assms by blast

lemma the_contrast_between_self_injury_and_injury_to_another_requires_an_exclusive_allocation_of_the_two_vices:
  fixes harmsSelf aloneHarmsSelf rankedWorse :: "'a \<Rightarrow> bool"
    and prodigality :: "'a"
  assumes "harmsSelf prodigality"
    "\<forall> a. harmsSelf a \<longrightarrow> aloneHarmsSelf a"
    "\<forall> a. aloneHarmsSelf a \<longrightarrow> rankedWorse a"
  shows "rankedWorse prodigality"
  using assms by blast

lemma the_objection_compares_an_avaricious_case_with_an_apparently_good_feature_to_prodigality_coupled_with_intemperance:
  fixes worseWithAddedFeature worseByKind :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and prodigal avaricious :: "'a"
  assumes "worseWithAddedFeature prodigal avaricious"
    "\<forall> a b. worseWithAddedFeature a b \<longrightarrow> worseByKind a b"
  shows "worseByKind prodigal avaricious"
  using assms by blast

lemma proverbs_description_of_imprudent_dissipation_requires_a_further_ranking_to_establish_prodigality_as_graver:
  fixes opposesPrudenceMore graver :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and prodigality avarice :: "'a"
  assumes "opposesPrudenceMore prodigality avarice"
    "\<forall> a b. opposesPrudenceMore a b \<longrightarrow> graver a b"
  shows "graver prodigality avarice"
  using assms by blast

lemma aristotles_favorable_comparison_can_take_account_of_benefit_to_a_recipient_even_in_an_excessive_outlay:
  fixes excessive relievesNeed benefitsAnother :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "excessive gift"
    "relievesNeed gift"
    "\<forall> a. relievesNeed a \<longrightarrow> benefitsAnother a"
  shows "\<exists> a. excessive a \<and> benefitsAnother a"
  by (rule giving_beyond_measure_can_still_help_a_recipient[where relievesNeed=relievesNeed and gift=gift]) (use assms in auto)+

lemma exhausting_a_budget_can_deprive_dependents_as_well_as_the_person_making_the_expenditure:
  fixes budget dependentNeed :: nat
  assumes "0 < dependentNeed"
  shows "budget - budget < dependentNeed"
  by (rule a_transfer_to_one_recipient_can_exhaust_what_was_needed_to_give_to_another[OF assms])

lemma an_extra_fault_of_intemperance_changes_the_comparison_between_particular_cases:
  fixes graverByKind graverWithCircumstances :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and avarice prodigality :: "'a"
  assumes "graverByKind avarice prodigality"
    "graverWithCircumstances prodigality avarice"
    "\<forall> a b. graverWithCircumstances a b \<longrightarrow> \<not> graverWithCircumstances b a"
  shows "\<not> (\<forall> a b. graverByKind a b \<longrightarrow> graverWithCircumstances a b)"
  by (rule the_species_and_the_added_motive_can_give_different_rankings_of_social_faults[where contention=avarice and flattery=prodigality]) (use assms in auto)+

lemma opposition_to_prudence_as_a_direction_common_to_all_virtues_does_not_uniquely_identify_prodigality:
  fixes vice opposesPrudence :: "'v \<Rightarrow> bool"
    and prodigality other :: "'v"
  assumes "vice other"
    "\<forall> v. vice v \<longrightarrow> opposesPrudence v"
    "other \<noteq> prodigality"
  shows "\<not> (\<forall> v. opposesPrudence v \<longrightarrow> v = prodigality)"
  using assms by blast

end
