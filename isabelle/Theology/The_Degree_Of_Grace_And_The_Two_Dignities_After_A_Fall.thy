theory The_Degree_Of_Grace_And_The_Two_Dignities_After_A_Fall
  imports The_Recovered_Virtues_And_The_Disposition_Of_Their_Recipient
begin

lemma the_gloss_on_romans_excludes_a_lesser_degree_only_if_every_benefit_of_return_entails_that_degree:
  fixes penitent :: "'p"
    and called falls benefits keepsDegree :: "'p \<Rightarrow> bool"
  assumes "called penitent \<and> falls penitent"
    "\<forall> p. called p \<longrightarrow> falls p \<longrightarrow> benefits p"
    "\<forall> p. benefits p \<longrightarrow> keepsDegree p"
  shows "keepsDegree penitent"
  using assms by blast

lemma learning_humility_after_the_fall_can_improve_stability_without_requiring_a_higher_degree_of_habitual_grace:
  fixes peter :: "'p"
    and learnsHumility moreSteadfast benefits greaterDegree :: "'p \<Rightarrow> bool"
  assumes "learnsHumility peter"
    "\<forall> p. learnsHumility p \<longrightarrow> moreSteadfast p"
    "\<forall> p. moreSteadfast p \<longrightarrow> benefits p"
    "\<not> greaterDegree peter"
  shows "benefits peter \<and> \<not> (\<forall> p. benefits p \<longrightarrow> greaterDegree p)"
  using assms by blast

lemma unqualified_actual_perfection_for_each_recipient_would_rule_out_recovery_in_a_lower_degree:
  fixes restored complete atLeastFormer :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. restored p \<longrightarrow> complete p"
    "\<forall> p. complete p \<longrightarrow> atLeastFormer p"
  shows "\<forall> p. restored p \<longrightarrow> atLeastFormer p"
  using assms by blast

lemma a_remedy_capable_of_full_restoration_can_meet_different_dispositions_in_adult_recipients:
  fixes fervent remiss :: "'p"
    and rite :: "'r"
    and receives :: "'p \<Rightarrow> 'r \<Rightarrow> bool"
    and disposed full :: "'p \<Rightarrow> bool"
  assumes "receives fervent rite \<and> receives remiss rite"
    "disposed fervent \<and> \<not> disposed remiss"
    "\<forall> p. receives p rite \<longrightarrow> (full p \<longleftrightarrow> disposed p)"
  shows "full fervent \<and> \<not> full remiss"
  using assms by blast

lemma a_larger_morning_light_would_imply_greater_grace_only_if_the_analogy_preserved_magnitude:
  fixes morning evening :: "'l"
    and image :: "'l \<Rightarrow> 'g"
    and brighter :: "'l \<Rightarrow> 'l \<Rightarrow> bool"
    and greater :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "brighter morning evening"
    "\<forall> x y. brighter x y \<longrightarrow> greater (image x) (image y)"
  shows "greater (image morning) (image evening)"
  using assms by blast

lemma a_correspondence_of_evening_and_morning_can_preserve_successors_without_preserving_the_magnitude_of_the_two_states:
  fixes before afterFall night day :: "'s"
    and followedBy :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and greater :: "'s \<Rightarrow> 's \<Rightarrow> bool"
  assumes "followedBy before night \<and> followedBy afterFall day"
    "\<not> greater afterFall before"
  shows "(followedBy before night \<and> followedBy afterFall day) \<and> \<not> (followedBy before night \<longrightarrow> followedBy afterFall day \<longrightarrow> greater afterFall before)"
  using assms by blast

lemma one_recovery_from_proficient_to_beginning_charity_can_establish_a_counterexample_without_proving_that_every_recovery_is_lesser:
  fixes lower higher :: "'p"
    and former restored :: "'p \<Rightarrow> nat"
  assumes "restored lower < former lower"
    "former higher < restored higher"
  shows "\<not> (\<forall> p. restored p = former p) \<and> \<not> (\<forall> p. restored p < former p)"
  using assms by (metis less_asym less_irrefl)

lemma a_comparison_of_beginning_and_progress_within_one_life_does_not_rank_every_beginner_below_every_proficient_person:
  fixes benedict other :: "'p"
    and begins progresses :: "'p \<Rightarrow> nat"
  assumes "\<forall> p. begins p < progresses p"
    "progresses other < begins benedict"
  shows "begins benedict < progresses benedict \<and> \<not> (\<forall> a c. begins a < progresses c)"
  using assms by (metis less_asym less_irrefl)

lemma the_measure_of_the_final_disposition_allows_higher_equal_and_lesser_restorations_without_a_single_law_of_equality:
  fixes high same low :: "'p"
    and former disposition restored :: "'p \<Rightarrow> nat"
  assumes "\<forall> p. restored p = disposition p"
    "former high < disposition high \<and> disposition same = former same \<and> disposition low < former low"
  shows "former high < restored high \<and> restored same = former same \<and> restored low < former low"
  using assms by simp

lemma the_recovered_sheep_does_not_recover_the_description_of_never_having_strayed:
  fixes sheep :: "'p"
    and strayed carried neverStrayed :: "'p \<Rightarrow> bool"
  assumes "strayed sheep \<and> carried sheep"
    "\<forall> p. neverStrayed p \<longrightarrow> \<not> strayed p"
  shows "carried sheep \<and> \<not> neverStrayed sheep"
  using assms by blast

lemma loss_of_the_history_of_innocence_can_coexist_with_restoration_to_filial_dignity:
  fixes son :: "'p"
    and reconciled child fell neverFell :: "'p \<Rightarrow> bool"
  assumes "reconciled son"
    "\<forall> p. reconciled p \<longrightarrow> child p"
    "fell son"
    "\<forall> p. neverFell p \<longrightarrow> \<not> fell p"
  shows "child son \<and> \<not> neverFell son"
  by (rule recovered_filial_dignity_is_compatible_with_the_permanent_loss_of_never_having_fallen[where penitent=son and reconciled=reconciled and countedAsChild=child and previouslyFell=fell and neverFell=neverFell, OF assms(1-4)])

lemma an_exclusion_extending_even_to_the_least_office_would_prevent_return_to_a_former_higher_office_within_its_jurisdiction:
  fixes cleric :: "'p"
    and subject permitted formerOffice :: "'p \<Rightarrow> bool"
  assumes "subject cleric"
    "\<forall> p. subject p \<longrightarrow> \<not> permitted p"
    "\<forall> p. formerOffice p \<longrightarrow> permitted p"
  shows "\<not> formerOffice cleric"
  using assms by blast

lemma davids_and_peters_retention_of_office_disprove_a_universal_incompatibility_between_repentance_and_holding_office:
  fixes david peter restricted :: "'p"
    and repented holdsOffice mayReturn :: "'p \<Rightarrow> bool"
  assumes "repented david \<and> holdsOffice david \<and> repented peter \<and> holdsOffice peter"
    "repented restricted \<and> \<not> mayReturn restricted"
  shows "\<not> (\<forall> p. repented p \<longrightarrow> \<not> holdsOffice p) \<and> \<not> (\<forall> p. repented p \<longrightarrow> mayReturn p)"
  using assms by blast

lemma the_statute_returning_a_cleric_to_his_own_office_can_still_exclude_subsequent_promotion:
  fixes cleric :: "'p"
    and mayResume mayAdvance subject :: "'p \<Rightarrow> bool"
  assumes "subject cleric"
    "\<forall> p. subject p \<longrightarrow> mayResume p \<and> \<not> mayAdvance p"
  shows "mayResume cleric \<and> \<not> (\<forall> p. mayResume p \<longrightarrow> mayAdvance p)"
  using assms by blast

lemma peters_commission_after_his_denial_excludes_the_unrestricted_reading_of_the_rule_against_advancement:
  fixes peter :: "'p"
    and fell repented entrusted :: "'p \<Rightarrow> bool"
  assumes "fell peter"
    "repented peter"
    "entrusted peter"
  shows "\<not> (\<forall> p. fell p \<longrightarrow> repented p \<longrightarrow> \<not> entrusted p)"
  using assms by blast

lemma worthy_satisfaction_and_correction_in_the_cited_canons_supply_a_possible_case_of_return_to_office:
  fixes corrected :: "'p"
    and satisfies mayResume :: "'p \<Rightarrow> bool"
  assumes "satisfies corrected"
    "\<forall> p. satisfies p \<longrightarrow> mayResume p"
  shows "(\<exists> p. satisfies p \<and> mayResume p) \<and> \<not> (\<forall> p. satisfies p \<longrightarrow> \<not> mayResume p)"
  using assms by blast

lemma restored_sonship_can_coexist_with_a_remaining_canonical_impediment_after_the_fault_has_been_pardoned:
  fixes person :: "'p"
    and reconciled son historicallyFell innocent irregular eligible :: "'p \<Rightarrow> bool"
  assumes "reconciled person"
    "\<forall> p. reconciled p \<longrightarrow> son p"
    "historicallyFell person"
    "\<forall> p. innocent p \<longrightarrow> \<not> historicallyFell p"
    "irregular person"
    "\<forall> p. eligible p \<longrightarrow> \<not> irregular p"
  shows "(son person \<and> \<not> innocent person) \<and> \<not> eligible person"
proof -
  have h: "son person \<and> \<not> innocent person" by (rule recovered_filial_dignity_is_compatible_with_the_permanent_loss_of_never_having_fallen[where penitent=person and reconciled=reconciled and countedAsChild=son and previouslyFell=historicallyFell and neverFell=innocent, OF assms(1-4)])
  from h assms(5,6) show ?thesis by blast
qed

end
