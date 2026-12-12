theory The_Household_Release_And_The_Preservation_Of_A_Name
  imports Aquinas_SupplementMarriageLaw Grace_Admission_And_Obligations_Toward_The_Stranger
begin

lemma the_objection_to_seventh_year_release_depends_on_treating_every_historical_service_claim_as_a_permanent_title:
  fixes worker :: "'p"
    and subjectToClaim released perpetuallyClaimed :: "'p \<Rightarrow> bool"
  assumes "subjectToClaim worker \<and> released worker"
    "\<forall> p. released p \<longrightarrow> \<not> perpetuallyClaimed p"
  shows "\<not> (\<forall> p. subjectToClaim p \<longrightarrow> perpetuallyClaimed p)"
  using assms by blast

lemma leviticus_grounds_the_limit_on_a_human_claim_in_prior_deliverance_from_egypt_and_belonging_to_god:
  fixes israelite :: "'p"
    and delivered belongsToGod servesForTerm perpetualHumanTitle :: "'p \<Rightarrow> bool"
  assumes "delivered israelite"
    "\<forall> p. delivered p \<longrightarrow> belongsToGod p"
    "servesForTerm israelite"
    "\<forall> p. belongsToGod p \<longrightarrow> \<not> perpetualHumanTitle p"
  shows "(servesForTerm israelite \<and> belongsToGod israelite \<and> \<not> perpetualHumanTitle israelite) \<and> \<not> (\<forall> p. servesForTerm p \<longrightarrow> perpetualHumanTitle p)"
  using assms by blast

lemma an_analogy_from_the_return_of_a_straying_animal_reaches_a_fugitive_person_only_if_both_receivers_owe_identical_duties:
  fixes animal fugitive :: "'b"
    and disputedTitle mustReturn :: "'b \<Rightarrow> bool"
  assumes "disputedTitle animal \<and> disputedTitle fugitive"
    "mustReturn animal"
    "\<forall> x y. disputedTitle x \<longrightarrow> disputedTitle y \<longrightarrow> mustReturn x \<longrightarrow> mustReturn y"
  shows "mustReturn fugitive"
  using assms by blast

lemma a_claim_for_surrender_can_fail_when_the_fugitive_is_sought_for_death_or_for_complicity_in_wrongdoing:
  fixes refugee :: "'p"
    and demanded soughtForDeath soughtForWrong mustSurrender :: "'p \<Rightarrow> bool"
  assumes "demanded refugee"
    "soughtForDeath refugee \<or> soughtForWrong refugee"
    "\<forall> p. soughtForDeath p \<or> soughtForWrong p \<longrightarrow> \<not> mustSurrender p"
  shows "(demanded refugee \<and> \<not> mustSurrender refugee) \<and> \<not> (\<forall> p. demanded p \<longrightarrow> mustSurrender p)"
  using assms by blast

lemma a_deaths_gravity_alone_does_not_establish_a_particular_persons_causal_responsibility_for_it:
  fixes caseData :: "'c"
    and death occurredEarlierInjury causedDeath liable :: "'c \<Rightarrow> bool"
  assumes "death caseData \<and> occurredEarlierInjury caseData"
    "\<forall> c. death c \<longrightarrow> occurredEarlierInjury c \<longrightarrow> causedDeath c"
    "\<forall> c. causedDeath c \<longrightarrow> liable c"
  shows "occurredEarlierInjury caseData \<and> liable caseData"
  using assms by blast

lemma failure_to_establish_the_cause_of_a_death_differs_from_a_finding_that_the_earlier_injury_did_not_cause_it:
  fixes doubtful :: "'c"
    and causedDeath establishedCause adjudgedForDeath :: "'c \<Rightarrow> bool"
  assumes "causedDeath doubtful \<and> \<not> establishedCause doubtful"
    "\<forall> c. adjudgedForDeath c \<longrightarrow> establishedCause c"
  shows "(causedDeath doubtful \<and> \<not> adjudgedForDeath doubtful) \<and> \<not> (\<forall> c. \<not> adjudgedForDeath c \<longrightarrow> \<not> causedDeath c)"
  using assms by blast

lemma the_objection_to_a_fathers_sale_of_a_daughter_distinguishes_parental_authority_from_ownership_as_a_master:
  fixes father :: "'p"
    and parental master maySellAbsolutely :: "'p \<Rightarrow> bool"
  assumes "parental father \<and> \<not> master father"
    "\<forall> p. maySellAbsolutely p \<longrightarrow> master p"
  shows "(parental father \<and> \<not> maySellAbsolutely father) \<and> \<not> (\<forall> p. parental p \<longrightarrow> maySellAbsolutely p)"
  using assms by blast

lemma the_historical_rule_for_a_daughter_bound_by_poverty_is_interpreted_as_limited_service_under_the_prior_restriction_on_perpetual_title:
  fixes daughter :: "'p"
    and delivered belongsToGod servesForTerm perpetualHumanTitle :: "'p \<Rightarrow> bool"
  assumes "delivered daughter"
    "\<forall> p. delivered p \<longrightarrow> belongsToGod p"
    "servesForTerm daughter"
    "\<forall> p. belongsToGod p \<longrightarrow> \<not> perpetualHumanTitle p"
  shows "servesForTerm daughter \<and> \<not> perpetualHumanTitle daughter"
proof -
  note limit = leviticus_grounds_the_limit_on_a_human_claim_in_prior_deliverance_from_egypt_and_belonging_to_god[where israelite=daughter and delivered=delivered and belongsToGod=belongsToGod and servesForTerm=servesForTerm and perpetualHumanTitle=perpetualHumanTitle, OF assms]
  from limit show ?thesis by blast
qed

lemma a_fathers_power_of_correction_reaches_every_penalty_only_if_every_kind_of_authority_includes_public_jurisdiction:
  fixes father :: "'p"
    and familialAuthority publicJurisdiction mayDetermineSanction :: "'p \<Rightarrow> bool"
  assumes "familialAuthority father"
    "\<forall> p. familialAuthority p \<longrightarrow> publicJurisdiction p"
    "\<forall> p. publicJurisdiction p \<longrightarrow> mayDetermineSanction p"
  shows "mayDetermineSanction father"
  using assms by blast

lemma the_duty_to_admonish_and_the_public_office_exercising_jurisdiction_can_belong_to_different_persons:
  fixes father elder :: "'p"
    and admonishes mayJudgePublicly :: "'p \<Rightarrow> bool"
  assumes "admonishes father \<and> \<not> mayJudgePublicly father"
    "mayJudgePublicly elder"
  shows "father \<noteq> elder \<and> \<not> (\<forall> p. admonishes p \<longrightarrow> mayJudgePublicly p)"
  using assms by metis

lemma the_objection_from_the_foreign_marriages_in_ezra_needs_an_unqualified_rule_about_all_people_of_foreign_origin:
  fixes woman :: "'p"
    and foreignOrigin permittedUnion :: "'p \<Rightarrow> bool"
  assumes "foreignOrigin woman \<and> permittedUnion woman"
  shows "\<not> (\<forall> p. foreignOrigin p \<longrightarrow> \<not> permittedUnion p)"
  using assms by blast

lemma ruths_foreign_origin_and_her_profession_of_naomis_god_distinguish_descent_from_the_religious_condition_in_the_reply:
  fixes ruth :: "'p"
    and foreignOrigin joinsWorship retainsFormerCult marriedBoaz :: "'p \<Rightarrow> bool"
  assumes "foreignOrigin ruth"
    "joinsWorship ruth"
    "\<forall> p. joinsWorship p \<longrightarrow> \<not> retainsFormerCult p"
    "marriedBoaz ruth"
  shows "(foreignOrigin ruth \<and> marriedBoaz ruth \<and> \<not> retainsFormerCult ruth) \<and> \<not> (\<forall> p. foreignOrigin p \<longrightarrow> retainsFormerCult p)"
  using assms by blast

lemma the_apparent_conflict_between_leviticus_and_deuteronomy_requires_a_rule_without_an_exception_for_childlessness:
  fixes caseData :: "'c"
    and brothersWidow childless required lawful :: "'c \<Rightarrow> bool"
  assumes "brothersWidow caseData \<and> childless caseData \<and> required caseData"
    "\<forall> c. required c \<longrightarrow> lawful c"
  shows "childless caseData \<and> \<not> (\<forall> c. brothersWidow c \<longrightarrow> \<not> lawful c)"
  using assms by blast

lemma preserving_a_childless_brothers_name_and_the_presence_of_an_existing_child_distinguish_the_two_cases_in_chrysostoms_homily:
  fixes levirate herodias :: "'c"
    and hasChild kinReady markedForDeceased preservesName fitsInstitution :: "'c \<Rightarrow> bool"
  assumes "\<not> hasChild levirate \<and> kinReady levirate"
    "\<forall> c. \<not> hasChild c \<longrightarrow> kinReady c \<longrightarrow> markedForDeceased c"
    "\<forall> c. markedForDeceased c \<longrightarrow> preservesName c"
    "\<forall> c. fitsInstitution c \<longrightarrow> \<not> hasChild c"
    "hasChild herodias"
  shows "(markedForDeceased levirate \<and> preservesName levirate) \<and> \<not> fitsInstitution herodias \<and> levirate \<noteq> herodias"
  using assms by metis

lemma a_bill_of_repudiation_challenges_the_rule_of_fidelity_only_if_dissolubility_itself_precludes_every_firm_marital_commitment:
  fixes marriage :: "'c"
    and requiresFidelity permitsDissolution firmFidelityPossible :: "'c \<Rightarrow> bool"
  assumes "requiresFidelity marriage"
    "permitsDissolution marriage"
    "\<forall> c. permitsDissolution c \<longrightarrow> \<not> firmFidelityPossible c"
  shows "requiresFidelity marriage \<and> \<not> firmFidelityPossible marriage"
  using assms by blast

lemma requiring_a_document_and_barring_return_after_a_later_union_can_regulate_a_concession_without_proving_that_the_repudiation_is_simply_just:
  fixes afterUnion :: "'e"
    and permitted requiresDocument forbidsReturn simplyJust :: "'e \<Rightarrow> bool"
  assumes "permitted afterUnion"
    "\<forall> e. permitted e \<longrightarrow> requiresDocument e \<and> forbidsReturn e"
    "\<not> simplyJust afterUnion"
  shows "(requiresDocument afterUnion \<and> forbidsReturn afterUnion \<and> \<not> simplyJust afterUnion) \<and> \<not> (\<forall> e. permitted e \<longrightarrow> simplyJust e)"
proof -
  note effects = a_permitted_repudiation_can_have_mandatory_procedural_consequences[where caseOfRepudiation=afterUnion and permitted=permitted and requiresDocument=requiresDocument and forbidsReturn=forbidsReturn, OF assms(1,2)]
  from effects assms(1,3) show ?thesis by blast
qed

lemma the_possibility_of_breach_in_three_household_relations_does_not_by_itself_select_a_unique_procedure_for_one_of_them:
  fixes marriage parent service :: "'r"
    and admitsBreach hasSpecialRite :: "'r \<Rightarrow> bool"
  assumes "admitsBreach marriage \<and> admitsBreach parent \<and> admitsBreach service"
    "hasSpecialRite marriage \<and> \<not> hasSpecialRite service"
  shows "admitsBreach parent \<and> \<not> (\<forall> x y. admitsBreach x \<longrightarrow> admitsBreach y \<longrightarrow> hasSpecialRite x \<longrightarrow> hasSpecialRite y)"
  using assms by blast

lemma sharing_the_category_of_unfaithfulness_does_not_make_every_breach_equally_open_to_public_observation:
  fixes hiddenCase openCase :: "'c"
    and breach publiclyKnown :: "'c \<Rightarrow> bool"
  assumes "(breach hiddenCase \<and> \<not> publiclyKnown hiddenCase) \<and> (breach openCase \<and> publiclyKnown openCase)"
  shows "hiddenCase \<noteq> openCase \<and> \<not> (\<forall> x y. breach x \<longrightarrow> breach y \<longrightarrow> publiclyKnown x \<longrightarrow> publiclyKnown y)"
  using assms by metis

lemma the_psalms_description_of_divine_judgments_as_true_and_just_extends_to_household_ordinances_under_a_premise_of_attribution:
  fixes householdRule :: "'p"
    and divineJudgment trueRule justified :: "'p \<Rightarrow> bool"
  assumes "divineJudgment householdRule"
    "\<forall> p. divineJudgment p \<longrightarrow> trueRule p \<and> justified p"
  shows "trueRule householdRule \<and> justified householdRule"
  using assms by blast

lemma explaining_the_passover_to_a_child_and_respecting_household_rest_establish_distinct_obligations_in_the_same_daily_community:
  fixes occasion :: "'a"
    and householder servant :: "'p"
    and asks needsAccount teachesFaith :: "'a \<Rightarrow> bool"
    and rests :: "'p \<Rightarrow> bool"
    and sharesRest :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "asks occasion"
    "\<forall> a. asks a \<longrightarrow> needsAccount a"
    "\<forall> a. needsAccount a \<longrightarrow> teachesFaith a"
    "rests householder"
    "sharesRest householder servant"
    "\<forall> x y. sharesRest x y \<longrightarrow> rests x \<longrightarrow> rests y"
  shows "teachesFaith occasion \<and> (rests householder \<and> rests servant)"
proof -
  note teaching = household_instruction_includes_explanation_of_the_passover[where asksAboutRite=asks and callsForAccount=needsAccount and teachesFaith=teachesFaith and occasion=occasion, OF assms(1-3)]
  from teaching assms(4-6) show ?thesis by blast
qed

end
