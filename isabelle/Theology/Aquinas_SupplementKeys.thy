theory Aquinas_SupplementKeys
  imports Aquinas_SupplementSatisfaction
begin

lemma the_ministerial_key_depends_on_christs_principal_causality:
  fixes christ minister :: "'e"
    and obstruction :: "'f"
    and empowers :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and instrumentCanRemove :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and principalCanRemove :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "principalCanRemove christ obstruction"
      "empowers christ minister"
      "(\<forall> p i f. principalCanRemove p f \<longrightarrow> empowers p i \<longrightarrow> instrumentCanRemove i f)"
  shows "instrumentCanRemove minister obstruction"
  using assms by blast

lemma reception_by_a_judicial_key_presupposes_assessment_of_fitness:
  fixes judge :: "'e"
    and candidate :: "'f"
    and receives judgesFit exercisesKey :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "receives judge candidate"
      "(\<forall> x y. receives x y \<longrightarrow> exercisesKey x y)"
      "(\<forall> x y. exercisesKey x y \<longrightarrow> judgesFit x y)"
  shows "judgesFit judge candidate"
  using assms by blast

lemma discerning_and_absolving_are_two_acts_of_one_authority:
  fixes assessment absolution :: "'e"
    and authority :: "'e \<Rightarrow> 'f"
    and source :: "'f"
    and presupposes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "authority assessment = source"
      "authority absolution = source"
      "presupposes absolution assessment"
  shows "authority assessment = authority absolution \<and> presupposes absolution assessment"
  using assms by metis

lemma recipient_preparation_does_not_exclude_instrumental_remission:
  fixes penitent :: "'e"
    and prepared receivesAbsolution graceApplied guiltRemitted :: "'e \<Rightarrow> bool"
  assumes "prepared penitent"
      "receivesAbsolution penitent"
      "(\<forall> x. prepared x \<longrightarrow> receivesAbsolution x \<longrightarrow> graceApplied x)"
      "(\<forall> x. graceApplied x \<longrightarrow> guiltRemitted x)"
  shows "guiltRemitted penitent"
  using assms by blast

lemma the_keys_can_reduce_a_remaining_temporal_penalty:
  fixes penitent :: "'e"
    and eternalDebt temporalDebt receivesKeys mitigatedDebt :: "'e \<Rightarrow> bool"
  assumes "\<not> eternalDebt penitent"
      "temporalDebt penitent"
      "receivesKeys penitent"
      "(\<forall> x. temporalDebt x \<longrightarrow> receivesKeys x \<longrightarrow> mitigatedDebt x)"
  shows "\<not> eternalDebt penitent \<and> mitigatedDebt penitent"
  using assms by blast

lemma determining_a_particular_penalty_differs_from_causing_guilt:
  fixes priest :: "'e"
    and remedy :: "'f"
    and assigns :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and bindsTo :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and producesGuilt :: "'e \<Rightarrow> bool"
  assumes "assigns priest remedy"
      "(\<forall> x p. assigns x p \<longrightarrow> bindsTo x p)"
      "\<not> producesGuilt priest"
  shows "bindsTo priest remedy \<and> \<not> producesGuilt priest"
  using assms by blast

lemma prudential_mitigation_can_serve_the_remedial_end:
  fixes fullMeasure :: "'e"
    and wouldProduceDespair defeatsCure prudentToImpose :: "'e \<Rightarrow> bool"
  assumes "wouldProduceDespair fullMeasure"
      "(\<forall> p. wouldProduceDespair p \<longrightarrow> defeatsCure p)"
      "(\<forall> p. prudentToImpose p \<longrightarrow> \<not> defeatsCure p)"
  shows "\<not> prudentToImpose fullMeasure"
  using assms by blast

lemma a_figure_of_heavenly_entry_differs_from_its_sacramental_opening:
  fixes oldOffice :: "'e"
    and figuresHeaven opensHeaven reachesHeavenlyReality :: "'e \<Rightarrow> bool"
  assumes "figuresHeaven oldOffice"
      "\<not> reachesHeavenlyReality oldOffice"
      "(\<forall> x. opensHeaven x \<longrightarrow> reachesHeavenlyReality x)"
  shows "figuresHeaven oldOffice \<and> \<not> opensHeaven oldOffice"
  using assms by blast

lemma the_same_opening_has_a_principal_and_a_ministerial_agent:
  fixes christ minister :: "'e"
    and effect :: "'f"
    and opensPrincipally opensMinisterially :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and keyBearer :: "'e \<Rightarrow> bool"
  assumes "opensPrincipally christ effect"
      "opensMinisterially minister effect"
      "(\<forall> x f. opensPrincipally x f \<or> opensMinisterially x f \<longrightarrow> keyBearer x)"
  shows "keyBearer christ \<and> keyBearer minister"
  using assms by blast

lemma an_external_jurisdiction_can_belong_to_a_nonpriest:
  fixes official :: "'e"
    and externalJurisdiction priest keyOfOrder :: "'e \<Rightarrow> bool"
  assumes "externalJurisdiction official"
      "\<not> priest official"
      "(\<forall> x. keyOfOrder x \<longrightarrow> priest x)"
  shows "externalJurisdiction official \<and> \<not> keyOfOrder official"
  using assms by blast

lemma personal_grace_alone_does_not_appoint_an_instrumental_minister:
  fixes person :: "'e"
    and holy ordained exercisesKeys :: "'e \<Rightarrow> bool"
  assumes "holy person"
      "\<not> ordained person"
      "(\<forall> x. exercisesKeys x \<longrightarrow> ordained x)"
  shows "holy person \<and> \<not> exercisesKeys person"
  using assms by blast

lemma privation_of_personal_grace_does_not_destroy_the_office:
  fixes minister :: "'e"
    and ordained hasPersonalGrace retainsKeys :: "'e \<Rightarrow> bool"
  assumes "ordained minister"
      "\<not> hasPersonalGrace minister"
      "(\<forall> x. ordained x \<longrightarrow> retainsKeys x)"
  shows "retainsKeys minister \<and> \<not> hasPersonalGrace minister"
  using assms by blast

lemma loss_of_a_subject_can_prevent_exercise_while_the_power_remains:
  fixes minister :: "'e"
    and subject :: "'f"
    and retainsOrder :: "'e \<Rightarrow> bool"
    and hasJurisdiction canExercise :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "retainsOrder minister"
      "\<not> hasJurisdiction minister subject"
      "(\<forall> x y. canExercise x y \<longrightarrow> hasJurisdiction x y)"
  shows "retainsOrder minister \<and> \<not> canExercise minister subject"
  using assms by blast

lemma the_breadth_of_an_office_limits_its_ordinary_exercise:
  fixes minister :: "'e"
    and outsider :: "'f"
    and assignedTo exercisesNormally :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<not> assignedTo outsider minister"
      "(\<forall> p m. exercisesNormally p m \<longrightarrow> assignedTo p m)"
  shows "\<not> exercisesNormally outsider minister"
  using assms by blast

lemma a_reserved_case_requires_a_wider_assignment:
  fixes priest :: "'e"
    and caseMatter :: "'f"
    and reserved :: "'f \<Rightarrow> bool"
    and speciallyAuthorized mayResolve :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "reserved caseMatter"
      "\<not> speciallyAuthorized priest caseMatter"
      "(\<forall> x c. reserved c \<longrightarrow> mayResolve x c \<longrightarrow> speciallyAuthorized x c)"
  shows "\<not> mayResolve priest caseMatter"
  using assms by blast

lemma delegating_over_oneself_is_distinct_from_exercising_self_jurisdiction:
  fixes superior confessor :: "'e"
    and delegated absolves subjectTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "delegated superior confessor"
      "(\<forall> x y. absolves x y \<longrightarrow> subjectTo y x)"
      "(\<forall> x. \<not> subjectTo x x)"
  shows "delegated superior confessor \<and> \<not> absolves superior superior"
  using assms by blast

lemma the_more_extensive_censure_includes_separation_from_sacramental_fruit:
  fixes caseMatter :: "'e"
    and majorCensure excludedFromSuffrages excludedFromFruit :: "'e \<Rightarrow> bool"
  assumes "majorCensure caseMatter"
      "(\<forall> x. majorCensure x \<longrightarrow> excludedFromSuffrages x)"
      "(\<forall> x. majorCensure x \<longrightarrow> excludedFromFruit x)"
  shows "excludedFromSuffrages caseMatter \<and> excludedFromFruit caseMatter"
  using assms by blast

lemma exclusion_can_be_intended_as_a_medicine_for_pride:
  fixes exclusion :: "'e"
    and inducesRecognition promotesReturn corrective :: "'e \<Rightarrow> bool"
  assumes "inducesRecognition exclusion"
      "(\<forall> x. inducesRecognition x \<longrightarrow> promotesReturn x)"
      "(\<forall> x. promotesReturn x \<longrightarrow> corrective x)"
  shows "corrective exclusion"
  using assms by blast

lemma a_grave_offense_alone_does_not_supply_contumacy:
  fixes offender :: "'e"
    and grave persistsAfterWarning liableToCensure :: "'e \<Rightarrow> bool"
  assumes "grave offender"
      "\<not> persistsAfterWarning offender"
      "(\<forall> x. liableToCensure x \<longrightarrow> persistsAfterWarning x)"
  shows "grave offender \<and> \<not> liableToCensure offender"
  using assms by blast

lemma a_judges_ill_intention_and_the_effect_of_a_sentence_can_diverge:
  fixes sentence :: "'e"
    and improperMotive competent validInForum morallyWrong :: "'e \<Rightarrow> bool"
  assumes "improperMotive sentence"
      "competent sentence"
      "(\<forall> s. competent s \<longrightarrow> validInForum s)"
      "(\<forall> s. improperMotive s \<longrightarrow> morallyWrong s)"
  shows "validInForum sentence \<and> morallyWrong sentence"
  using assms by blast

end
