theory Aquinas_SupplementSubjectAndCauseOfCensure
  imports Aquinas_SupplementTwoForums
begin

lemma a_conditional_anathema_does_not_by_itself_exhibit_an_actual_sentence_against_a_superior:
  fixes angel :: "'e"
    and preachesContrary underAnathema :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. preachesContrary x \<longrightarrow> underAnathema x)"
      "\<not> underAnathema angel"
  shows "\<not> preachesContrary angel"
  using assms by blast

lemma a_general_sentence_on_a_fault_would_reach_the_judge_himself_if_its_quantifier_had_no_jurisdictional_restriction:
  fixes judge :: "'e"
    and committedFault underSentence :: "'e \<Rightarrow> bool"
  assumes "committedFault judge"
      "(\<forall> x. committedFault x \<longrightarrow> underSentence x)"
  shows "underSentence judge"
  using assms by blast

lemma a_superiors_confession_entails_external_jurisdiction_only_if_the_forums_share_the_same_assignment:
  fixes lower higher :: "'e"
    and mayAbsolveInConscience mayCensure :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "mayAbsolveInConscience lower higher"
      "(\<forall> x y. mayAbsolveInConscience x y \<longrightarrow> mayCensure x y)"
  shows "mayCensure lower higher"
  using assms by blast

lemma an_external_judgment_requiring_strict_superiority_cannot_reach_self_equals_or_superiors:
  fixes judge other :: "'e"
    and rank :: "'e \<Rightarrow> nat"
    and mayCensure :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x y. mayCensure x y \<longrightarrow> rank y < rank x)"
      "rank judge \<le> rank other"
  shows "\<not> mayCensure judge judge \<and> \<not> mayCensure judge other"
  using assms by fastforce

lemma supposing_an_impossible_angelic_fault_cannot_establish_an_actual_censure:
  fixes angel :: "'e"
    and contraryGospel hypotheticallyInferior :: "'e \<Rightarrow> bool"
  assumes "\<not> contraryGospel angel"
  shows "contraryGospel angel \<longrightarrow> hypotheticallyInferior angel"
  using assms by blast

lemma an_equal_is_outside_a_general_sentence_restricted_to_jurisdiction_even_when_the_described_fault_is_present:
  fixes judge peer :: "'e"
    and rank :: "'e \<Rightarrow> nat"
    and fault :: "'e \<Rightarrow> bool"
    and reachedBy :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "rank peer = rank judge"
      "fault peer"
      "(\<forall> x y. reachedBy x y \<longrightarrow> rank y < rank x)"
  shows "fault peer \<and> \<not> reachedBy judge peer"
  using assms by fastforce

lemma delegated_penitential_competence_can_coexist_with_absence_of_external_jurisdiction_over_the_same_person:
  fixes priest prelate :: "'e"
    and delegatedToAbsolve mayCensure :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "delegatedToAbsolve priest prelate"
      "\<not> mayCensure priest prelate"
  shows "\<not> ((\<forall> x y. delegatedToAbsolve x y \<longrightarrow> mayCensure x y))"
  using assms by blast

lemma agreement_of_some_members_in_a_wrong_can_support_their_liability_without_establishing_universal_agreement:
  fixes member agrees liable :: "'e \<Rightarrow> bool"
    and offender dissenter :: "'e"
  assumes "member offender \<and> agrees offender"
      "member dissenter \<and> \<not> agrees dissenter"
      "(\<forall> x. agrees x \<longrightarrow> liable x)"
  shows "((\<exists> x. member x \<and> liable x)) \<and> \<not> ((\<forall> x. member x \<longrightarrow> agrees x))"
  using assms by blast

lemma a_shared_restriction_on_sacraments_does_not_equate_an_interdict_with_major_excommunication:
  fixes interdict censure :: "'e"
    and restrictsSacraments removesSuffrages :: "'e \<Rightarrow> bool"
  assumes "restrictsSacraments interdict \<and> restrictsSacraments censure"
      "\<not> removesSuffrages interdict \<and> removesSuffrages censure"
  shows "interdict \<noteq> censure \<and> restrictsSacraments interdict \<and> restrictsSacraments censure"
  using assms by metis

lemma a_rule_against_censuring_the_multitude_excludes_a_collective_sentence_without_excluding_individual_judgments:
  fixes group individual :: "'e"
    and isMultitude mayCensure :: "'e \<Rightarrow> bool"
  assumes "isMultitude group"
      "(\<forall> x. isMultitude x \<longrightarrow> \<not> mayCensure x)"
      "mayCensure individual"
  shows "\<not> mayCensure group \<and> mayCensure individual"
  using assms by blast

lemma a_citywide_interdict_with_common_suffrages_retained_is_not_a_citywide_major_censure:
  fixes city :: "'e"
    and underInterdict retainsSuffrages underMajorCensure :: "'e \<Rightarrow> bool"
  assumes "underInterdict city"
      "retainsSuffrages city"
      "(\<forall> x. underMajorCensure x \<longrightarrow> \<not> retainsSuffrages x)"
  shows "underInterdict city \<and> \<not> underMajorCensure city"
  using assms by blast

lemma applying_pauls_outsider_rule_to_every_excluded_person_would_remove_jurisdiction_to_censure_again:
  fixes censured :: "'e"
    and outside mayBeJudged :: "'e \<Rightarrow> bool"
  assumes "outside censured"
      "(\<forall> x. outside x \<longrightarrow> \<not> mayBeJudged x)"
  shows "\<not> mayBeJudged censured"
  using assms by blast

lemma the_inability_to_lose_the_same_possession_twice_does_not_bound_the_number_of_grounds_for_loss:
  fixes first second :: "'e"
    and warrantsSeparation :: "'e \<Rightarrow> bool"
  assumes "first \<noteq> second"
      "warrantsSeparation first"
      "warrantsSeparation second"
  shows "(\<exists> x y. x \<noteq> y \<and> warrantsSeparation x \<and> warrantsSeparation y)"
  using assms by blast

lemma a_renewed_medical_need_can_warrant_a_repeated_penalty_under_the_medicinal_rule:
  fixes caseAtIssue :: "'e"
    and renewedCause medicinalMeasure mayRepeat :: "'e \<Rightarrow> bool"
  assumes "renewedCause caseAtIssue"
      "medicinalMeasure caseAtIssue"
      "(\<forall> x. renewedCause x \<longrightarrow> medicinalMeasure x \<longrightarrow> mayRepeat x)"
  shows "mayRepeat caseAtIssue"
  using assms by blast

lemma the_baptismal_character_can_preserve_a_basis_of_jurisdiction_despite_loss_of_communion:
  fixes censured :: "'e"
    and baptized presentlyExcluded remainsSubject :: "'e \<Rightarrow> bool"
  assumes "baptized censured"
      "presentlyExcluded censured"
      "(\<forall> x. baptized x \<longrightarrow> remainsSubject x)"
  shows "presentlyExcluded censured \<and> remainsSubject censured"
  using assms by blast

lemma one_removed_ground_can_leave_another_independent_ground_of_the_same_privation:
  fixes initial additional :: "'e"
    and groundSurvives :: "'e \<Rightarrow> bool"
  assumes "\<not> groundSurvives initial"
      "groundSurvives additional"
  shows "initial \<noteq> additional \<and> (\<exists> x. groundSurvives x)"
  using assms by metis

end
