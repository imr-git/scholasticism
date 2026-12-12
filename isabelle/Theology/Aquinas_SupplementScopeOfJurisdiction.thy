theory Aquinas_SupplementScopeOfJurisdiction
  imports Aquinas_SupplementPersonalGraceAndOffice
begin

lemma an_unrestricted_reading_of_the_apostolic_commission_extends_ordinary_exercise_to_every_subject:
  fixes priest :: "'e"
    and holdsOrder :: "'e \<Rightarrow> bool"
    and canAbsolve :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "holdsOrder priest"
      "(\<forall> x y. holdsOrder x \<longrightarrow> canAbsolve x y)"
  shows "(\<forall> y. canAbsolve priest y)"
  using assms by blast

lemma the_same_kind_of_obstacle_would_give_universal_scope_only_if_same_kind_guaranteed_access:
  fixes priest :: "'e"
    and first second :: "'f"
    and sameKindOfObstacle :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and canAbsolve :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "canAbsolve priest first"
      "sameKindOfObstacle first second"
      "(\<forall> x y z. sameKindOfObstacle y z \<longrightarrow> canAbsolve x y \<longrightarrow> canAbsolve x z)"
  shows "canAbsolve priest second"
  using assms by blast

lemma perfection_of_a_new_office_preserves_unrestricted_scope_only_under_a_scope_preservation_rule:
  fixes oldOffice newOffice :: "'e"
    and morePerfect :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and universalScope :: "'e \<Rightarrow> bool"
  assumes "universalScope oldOffice"
      "morePerfect newOffice oldOffice"
      "(\<forall> x y. morePerfect x y \<longrightarrow> universalScope y \<longrightarrow> universalScope x)"
  shows "universalScope newOffice"
  using assms by blast

lemma the_canonical_restriction_on_anothers_parishioner_excludes_a_universal_ordinary_competence:
  fixes priest :: "'e"
    and outsider :: "'f"
    and assignedTo ordinarilyAbsolvableBy :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> assignedTo outsider priest"
      "(\<forall> p m. ordinarilyAbsolvableBy p m \<longrightarrow> assignedTo p m)"
  shows "\<not> ((\<forall> p. ordinarilyAbsolvableBy p priest))"
  using assms the_breadth_of_an_office_limits_its_ordinary_exercise by metis

lemma a_spiritual_judgment_subject_to_allocation_excludes_a_judge_without_the_allocation:
  fixes judge :: "'e"
    and litigant :: "'f"
    and allocated hears :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "\<not> allocated judge litigant"
      "(\<forall> x y. hears x y \<longrightarrow> allocated x y)"
  shows "\<not> hears judge litigant"
  using assms by blast

lemma equal_priestly_order_and_unequal_jurisdiction_can_coexist:
  fixes first second :: "'e"
    and person :: "'f"
    and priest :: "'e \<Rightarrow> bool"
    and hasJurisdiction :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "priest first \<and> priest second"
      "hasJurisdiction first person \<and> \<not> hasJurisdiction second person"
  shows "\<not> ((\<forall> x y p. priest x \<longrightarrow> priest y \<longrightarrow> (hasJurisdiction x p \<longleftrightarrow> hasJurisdiction y p)))"
  using assms by blast

lemma a_person_outside_the_ministers_jurisdiction_lacks_the_proper_matter_for_ordinary_exercise:
  fixes minister :: "'e"
    and person :: "'f"
    and jurisdiction properMatter ordinaryExercise :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "\<not> jurisdiction minister person"
      "(\<forall> x y. properMatter x y \<longrightarrow> jurisdiction x y)"
      "(\<forall> x y. ordinaryExercise x y \<longrightarrow> properMatter x y)"
  shows "\<not> ordinaryExercise minister person"
  using assms by blast

lemma plurality_of_peoples_defeats_an_inference_premised_on_one_people_and_one_temple:
  fixes israel church :: "'e"
    and singlePeople oneTemple :: "'e \<Rightarrow> bool"
  assumes "singlePeople israel \<and> oneTemple israel"
      "\<not> singlePeople church"
  shows "\<not> ((\<forall> x. singlePeople x \<and> oneTemple x)) \<and> israel \<noteq> church"
  using assms by metis

lemma a_priest_complicit_in_an_offense_would_lack_capacity_only_if_fitness_for_judgment_were_a_condition_of_validity:
  fixes priest :: "'e"
    and offense :: "'f"
    and complicit mayFittinglyHear canValidlyAbsolve :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "complicit priest offense"
      "(\<forall> x f. complicit x f \<longrightarrow> \<not> mayFittinglyHear x f)"
      "(\<forall> x f. canValidlyAbsolve x f \<longrightarrow> mayFittinglyHear x f)"
  shows "\<not> canValidlyAbsolve priest offense"
  using assms by blast

lemma inability_to_remove_an_attached_irregularity_excludes_absolution_only_if_the_effects_are_inseparable:
  fixes caseWithIrregularity :: "'e"
    and canRemoveIrregularity canAbsolveGuilt :: "'e \<Rightarrow> bool"
  assumes "\<not> canRemoveIrregularity caseWithIrregularity"
      "(\<forall> x. canAbsolveGuilt x \<longrightarrow> canRemoveIrregularity x)"
  shows "\<not> canAbsolveGuilt caseWithIrregularity"
  using assms by blast

lemma the_earlier_division_of_difficult_cases_supports_referral_if_the_relevant_jurisdiction_is_reserved:
  fixes caseAtIssue :: "'e"
    and reserved referred :: "'e \<Rightarrow> bool"
  assumes "reserved caseAtIssue"
      "(\<forall> x. reserved x \<longrightarrow> referred x)"
  shows "referred caseAtIssue"
  using assms by blast

lemma assigning_the_principal_end_and_its_prerequisites_extends_to_absolution_for_eucharistic_reception:
  fixes priest :: "'e"
    and dispensatoryOffice absolvesInPrinciple :: "'e \<Rightarrow> bool"
  assumes "dispensatoryOffice priest"
      "(\<forall> x. dispensatoryOffice x \<longrightarrow> absolvesInPrinciple x)"
  shows "absolvesInPrinciple priest"
  using assms by blast

lemma grace_as_remedy_for_each_fault_gives_the_sacramental_ministry_a_common_end_across_faults:
  fixes priest :: "'e"
    and administersGrace :: "'e \<Rightarrow> bool"
    and reachedByGrace :: "'f \<Rightarrow> bool"
    and orderExtendsTo :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "administersGrace priest"
      "(\<forall> f. reachedByGrace f)"
      "(\<forall> x f. administersGrace x \<longrightarrow> reachedByGrace f \<longrightarrow> orderExtendsTo x f)"
  shows "(\<forall> f. orderExtendsTo priest f)"
  using assms by blast

lemma a_rule_against_hearing_an_accomplice_can_coexist_with_validity_in_the_historical_case:
  fixes encounter :: "'e"
    and oughtToHear validIfDone :: "'e \<Rightarrow> bool"
  assumes "\<not> oughtToHear encounter"
      "validIfDone encounter"
  shows "\<not> ((\<forall> x. validIfDone x \<longrightarrow> oughtToHear x))"
  using assms by blast

lemma remission_of_homicide_can_leave_irregularity_and_excommunication_can_impose_a_prior_step:
  fixes homicideCase excommunicateCase :: "'e"
    and guiltRemitted retainsIrregularity requiresPriorRelease :: "'e \<Rightarrow> bool"
  assumes "guiltRemitted homicideCase \<and> retainsIrregularity homicideCase"
      "requiresPriorRelease excommunicateCase"
  shows "\<not> ((\<forall> x. guiltRemitted x \<longrightarrow> \<not> retainsIrregularity x)) \<and> requiresPriorRelease excommunicateCase"
  using assms by blast

lemma the_limit_on_an_ordinary_priest_in_the_exodus_analogy_reaches_a_reserved_case:
  fixes ordinary :: "'e"
    and graveCase :: "'f"
    and reserved :: "'f \<Rightarrow> bool"
    and speciallyAuthorized mayResolve :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "reserved graveCase"
      "\<not> speciallyAuthorized ordinary graveCase"
      "(\<forall> x c. reserved c \<longrightarrow> mayResolve x c \<longrightarrow> speciallyAuthorized x c)"
  shows "\<not> mayResolve ordinary graveCase"
  using assms a_reserved_case_requires_a_wider_assignment by metis

lemma lack_of_subjection_in_the_relevant_respect_precludes_sacramental_judgment_in_that_respect:
  fixes priest superior :: "'e"
    and subjectTo canJudge :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> subjectTo superior priest"
      "(\<forall> x y. canJudge x y \<longrightarrow> subjectTo y x)"
  shows "\<not> canJudge priest superior"
  using assms by blast

lemma the_angelic_pattern_extends_to_confession_only_under_a_common_rule_about_hierarchical_subordination:
  fixes lower higher :: "'e"
    and canAbsolve couldIlluminateUpward :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> couldIlluminateUpward lower higher"
      "(\<forall> x y. canAbsolve x y \<longrightarrow> couldIlluminateUpward x y)"
  shows "\<not> canAbsolve lower higher"
  using assms by blast

lemma a_bar_in_the_external_forum_transfers_to_conscience_only_if_both_forums_share_the_same_jurisdiction_relation:
  fixes priest superior :: "'e"
    and mayActExternally mayHearConfession :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> mayActExternally priest superior"
      "(\<forall> x y. mayHearConfession x y \<longrightarrow> mayActExternally x y)"
  shows "\<not> mayHearConfession priest superior"
  using assms by blast

lemma a_superior_needing_absolution_and_unable_to_absolve_himself_requires_another_minister_if_the_remedy_is_available:
  fixes superior :: "'e"
    and canAbsolve :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<exists> x. canAbsolve x superior)"
      "\<not> canAbsolve superior superior"
  shows "(\<exists> x. x \<noteq> superior \<and> canAbsolve x superior)"
  using assms by metis

lemma the_comparison_with_eucharistic_ministry_supports_absolution_when_the_superior_submits:
  fixes priest superior :: "'e"
    and mayCommunicate submitsTo mayAbsolve :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "mayCommunicate priest superior"
      "submitsTo superior priest"
      "(\<forall> x y. mayCommunicate x y \<longrightarrow> submitsTo y x \<longrightarrow> mayAbsolve x y)"
  shows "mayAbsolve priest superior"
  using assms by blast

lemma hierarchical_superiority_and_subjection_as_a_penitent_are_different_relations:
  fixes bishop priest :: "'e"
    and higherInOffice subjectAsPenitent :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "higherInOffice bishop priest"
      "subjectAsPenitent bishop priest"
  shows "\<not> ((\<forall> x y. higherInOffice x y \<longrightarrow> \<not> subjectAsPenitent x y))"
  using assms by blast

lemma a_human_need_absent_in_angelic_superiors_prevents_the_unqualified_transfer_of_the_analogy:
  fixes human angel :: "'e"
    and hasDefectForSubmission :: "'e \<Rightarrow> bool"
  assumes "hasDefectForSubmission human"
      "\<not> hasDefectForSubmission angel"
  shows "\<not> ((\<forall> x y. hasDefectForSubmission x \<longleftrightarrow> hasDefectForSubmission y))"
  using assms by blast

lemma the_superior_can_delegate_absolution_in_conscience_without_the_corresponding_self_excommunication_in_the_external_forum:
  fixes prelate :: "'e"
    and mayDelegateOwnAbsolution mayDelegateOwnExcommunication :: "'e \<Rightarrow> bool"
  assumes "mayDelegateOwnAbsolution prelate"
      "\<not> mayDelegateOwnExcommunication prelate"
  shows "\<not> ((\<forall> x. mayDelegateOwnAbsolution x \<longrightarrow> mayDelegateOwnExcommunication x))"
  using assms by blast

end
