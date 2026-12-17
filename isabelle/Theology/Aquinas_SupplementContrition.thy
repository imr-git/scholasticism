theory Aquinas_SupplementContrition
  imports Contrition
begin

lemma sorrow_for_punishment_can_lack_the_object_of_contrition:
  fixes penalty :: "'e"
    and suffered sorrowsOver selfWilledFault contriteAbout :: "'e \<Rightarrow> bool"
  assumes "suffered penalty"
      "(\<forall> x. suffered x \<longrightarrow> sorrowsOver x)"
      "\<not> selfWilledFault penalty"
      "(\<forall> x. contriteAbout x \<longrightarrow> selfWilledFault x)"
  shows "sorrowsOver penalty \<and> \<not> contriteAbout penalty"
  using assms by blast

lemma inherited_fault_and_personal_contrition_have_different_origins:
  fixes inherited :: "'e"
    and personallyIntroduced regretted strictContrition :: "'e \<Rightarrow> bool"
  assumes "\<not> personallyIntroduced inherited"
      "regretted inherited"
      "(\<forall> x. strictContrition x \<longrightarrow> personallyIntroduced x)"
  shows "regretted inherited \<and> \<not> strictContrition inherited"
  using assms by blast

lemma the_cure_of_each_actual_fault_requires_reversal_of_its_resistance:
  fixes actualFault resistsLaw cured willReversed :: "'e \<Rightarrow> bool"
  assumes "(\<forall> f. actualFault f \<longrightarrow> resistsLaw f)"
      "(\<forall> f. resistsLaw f \<longrightarrow> cured f \<longrightarrow> willReversed f)"
  shows "(\<forall> f. actualFault f \<longrightarrow> cured f \<longrightarrow> willReversed f)"
  using assms by blast

lemma contrition_and_prudent_precaution_have_different_temporal_objects:
  fixes past future :: "'e"
    and committed prospective eligibleForContrition objectOfCaution :: "'e \<Rightarrow> bool"
  assumes "committed past"
      "prospective future"
      "(\<forall> x. eligibleForContrition x \<longrightarrow> committed x)"
      "(\<forall> x. prospective x \<longrightarrow> \<not> committed x)"
      "(\<forall> x. prospective x \<longrightarrow> objectOfCaution x)"
  shows "committed past \<and> objectOfCaution future \<and> \<not> eligibleForContrition future"
  using assms by blast

lemma contrition_reverses_the_resistance_of_the_same_agent:
  fixes actor other :: "'e"
    and fault :: "'f"
    and authoredBy :: "'f \<Rightarrow> 'e"
    and contriteFor :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "other \<noteq> actor"
      "authoredBy fault = actor"
      "(\<forall> p f. contriteFor p f \<longrightarrow> authoredBy f = p)"
  shows "\<not> contriteFor other fault"
  using assms by metis

lemma one_formed_act_can_include_the_preceding_particular_dispositions:
  fixes finalAct :: "'f"
    and remembered considered :: "'e \<Rightarrow> bool"
    and includedIn :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<forall> f. remembered f \<longrightarrow> considered f)"
      "(\<forall> f. considered f \<longrightarrow> includedIn f finalAct)"
  shows "(\<forall> f. remembered f \<longrightarrow> includedIn f finalAct)"
  using assms by blast

lemma priority_in_rational_displeasure_does_not_measure_sensible_intensity:
  fixes offense wound :: "'e"
    and evaluation passion :: "'e \<Rightarrow> 'f"
    and exceeds :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "exceeds (evaluation offense) (evaluation wound)"
      "\<not> exceeds (passion offense) (passion wound)"
  shows "\<not> ((\<forall> x y. exceeds (evaluation x) (evaluation y) \<longrightarrow> exceeds (passion x) (passion y)))"
  using assms by blast

lemma sensible_affliction_has_a_measure_in_the_preservation_of_the_subject:
  fixes degree :: "'e"
    and impairsDuties suitableSensibleMeasure safeguardsDuties :: "'e \<Rightarrow> bool"
  assumes "impairsDuties degree"
      "(\<forall> d. suitableSensibleMeasure d \<longrightarrow> safeguardsDuties d)"
      "(\<forall> d. impairsDuties d \<longrightarrow> \<not> safeguardsDuties d)"
  shows "\<not> suitableSensibleMeasure degree"
  using assms by blast

lemma rational_detestation_can_preserve_a_difference_among_faults:
  fixes graver lesser :: "'e"
    and bitterness :: "'e \<Rightarrow> 'f"
    and moreGrievous :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and greater :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "moreGrievous graver lesser"
      "(\<forall> x y. moreGrievous x y \<longrightarrow> greater (bitterness x) (bitterness y))"
      "(\<forall> d. \<not> greater d d)"
  shows "bitterness graver \<noteq> bitterness lesser"
  using assms by metis

lemma remitted_guilt_is_compatible_with_lasting_detestation:
  fixes deed :: "'e"
    and remitted timeLost continuesToReject :: "'e \<Rightarrow> bool"
  assumes "remitted deed"
      "timeLost deed"
      "(\<forall> x. timeLost x \<longrightarrow> continuesToReject x)"
  shows "remitted deed \<and> continuesToReject deed"
  using assms by blast

lemma another_present_duty_can_limit_continued_exercise_of_sorrow:
  fixes occasion :: "'e"
    and moreUrgentDuty precludesContinuedSorrow oughtToContinue :: "'e \<Rightarrow> bool"
  assumes "moreUrgentDuty occasion"
      "(\<forall> t. moreUrgentDuty t \<longrightarrow> precludesContinuedSorrow t)"
      "(\<forall> t. precludesContinuedSorrow t \<longrightarrow> \<not> oughtToContinue t)"
  shows "\<not> oughtToContinue occasion"
  using assms by blast

lemma grace_in_purgatorial_sorrow_does_not_establish_further_merit:
  fixes purgatorial :: "'e"
    and sorrow grace merit stateOfMerit :: "'e \<Rightarrow> bool"
  assumes "sorrow purgatorial"
      "grace purgatorial"
      "\<not> stateOfMerit purgatorial"
      "(\<forall> x. merit x \<longrightarrow> stateOfMerit x)"
  shows "sorrow purgatorial \<and> grace purgatorial \<and> \<not> merit purgatorial"
  using assms by blast

lemma disposition_of_the_recipient_differs_from_the_sacramental_instrument:
  fixes contrition :: "'e"
    and preparesRecipient sacramentalPart materialCause instrument :: "'e \<Rightarrow> bool"
  assumes "preparesRecipient contrition"
      "sacramentalPart contrition"
      "(\<forall> x. preparesRecipient x \<longrightarrow> materialCause x)"
      "(\<forall> x. sacramentalPart x \<longrightarrow> instrument x)"
  shows "materialCause contrition \<and> instrument contrition"
  using assms by blast

lemma complete_remission_of_penalty_is_possible_under_sufficient_charity:
  fixes occasion :: "'e"
    and intenseCharity guiltRemitted penaltyRemitted :: "'e \<Rightarrow> bool"
  assumes "intenseCharity occasion"
      "(\<forall> x. intenseCharity x \<longrightarrow> guiltRemitted x)"
      "(\<forall> x. intenseCharity x \<longrightarrow> penaltyRemitted x)"
  shows "(\<exists> x. guiltRemitted x \<and> penaltyRemitted x)"
  using assms by blast

lemma weak_sensible_sorrow_can_accompany_sufficient_rational_contrition:
  fixes act :: "'e"
    and rationallySufficient slightPassion genuine removesGuilt :: "'e \<Rightarrow> bool"
  assumes "rationallySufficient act"
      "slightPassion act"
      "(\<forall> x. rationallySufficient x \<longrightarrow> genuine x)"
      "(\<forall> x. genuine x \<longrightarrow> removesGuilt x)"
  shows "slightPassion act \<and> removesGuilt act"
  using assms by blast

end
