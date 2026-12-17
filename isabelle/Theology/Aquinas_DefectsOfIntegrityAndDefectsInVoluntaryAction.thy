theory Aquinas_DefectsOfIntegrityAndDefectsInVoluntaryAction
  imports Aquinas_TheValueOfHealthAndTheTwoJudgmentsInIsaiah Lombard_Growth_And_Temptation_Arguments
begin

lemma classifying_the_lack_of_self_conservation_as_an_evil_would_give_an_instance_outside_both_fault_and_penalty:
  fixes creature :: "'person"
    and selfSustaining evil fault penalty :: "'person \<Rightarrow> bool"
  assumes "\<not> selfSustaining creature"
    "\<forall> p. \<not> selfSustaining p \<longrightarrow> evil p"
    "\<not> fault creature \<and> \<not> penalty creature"
  shows "evil creature \<and> \<not> (\<forall> p. evil p \<longrightarrow> fault p \<or> penalty p)"
  using assms by blast

lemma the_corruption_of_a_nonrational_subject_refutes_an_unrestricted_division_of_all_evil_into_fault_and_penalty:
  fixes animal :: "'person"
    and rational damaged fault penalty :: "'person \<Rightarrow> bool"
  assumes "damaged animal \<and> \<not> rational animal"
    "\<forall> p. fault p \<longrightarrow> rational p"
    "\<forall> p. penalty p \<longrightarrow> rational p"
  shows "(damaged animal \<and> \<not> (fault animal \<or> penalty animal)) \<and> \<not> (\<forall> p. damaged p \<longrightarrow> fault p \<or> penalty p)"
  using assms by blast

lemma the_enemy_can_suggest_a_wrong_while_the_unconsenting_hearer_has_an_occasion_for_virtue:
  fixes hearer :: "'person"
    and suggested consents guilty exercisesVirtue :: "'person \<Rightarrow> bool"
  assumes "suggested hearer"
    "\<not> consents hearer"
    "\<forall> p. guilty p \<longrightarrow> consents p"
    "\<forall> p. suggested p \<longrightarrow> \<not> consents p \<longrightarrow> exercisesVirtue p"
  shows "(exercisesVirtue hearer \<and> \<not> guilty hearer) \<and> \<not> (\<forall> p. suggested p \<longrightarrow> guilty p)"
  using an_unconsented_suggestion_does_not_entail_the_sin_of_the_person_tempted[where hearer=hearer and suggested=suggested and consents=consents and guiltyOfAssent=guilty] assms by blast

lemma classifying_every_harm_as_penal_would_collapse_the_division_into_penalty_alone:
  fixes evil harm penalty :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. evil x \<longrightarrow> harm x"
    "\<forall> x. harm x \<longrightarrow> penalty x"
  shows "(\<forall> x. evil x \<longrightarrow> penalty x) \<and> \<not> (\<exists> x. evil x \<and> \<not> penalty x)"
  using assms by blast

lemma loss_of_integrity_and_defective_voluntary_exercise_have_different_terms_of_attribution:
  fixes voluntaryEvil lossOfIntegrity wrongOperation penalty fault :: "'kind \<Rightarrow> bool"
    and exampleLoss exampleAct :: "'kind"
  assumes "\<forall> x. voluntaryEvil x \<longrightarrow> lossOfIntegrity x \<or> wrongOperation x"
    "\<forall> x. lossOfIntegrity x \<longrightarrow> voluntaryEvil x \<longrightarrow> penalty x"
    "\<forall> x. wrongOperation x \<longrightarrow> voluntaryEvil x \<longrightarrow> fault x"
    "(voluntaryEvil exampleLoss \<and> lossOfIntegrity exampleLoss) \<and> (voluntaryEvil exampleAct \<and> wrongOperation exampleAct)"
  shows "(\<forall> x. voluntaryEvil x \<longrightarrow> penalty x \<or> fault x) \<and> (penalty exampleLoss \<and> fault exampleAct)"
  using fault_or_penalty_in_voluntary_beings[where evilInVoluntary=voluntaryEvil and missingIntegrity=lossOfIntegrity and wrongOperation=wrongOperation and penalty=penalty and fault=fault] assms by blast

lemma something_never_owed_to_a_creature_is_not_an_evil_of_that_creature_when_absent:
  fixes creature :: "'person"
    and independent :: "'kind"
    and due defect :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and receivesBeing :: "'person \<Rightarrow> bool"
  assumes "receivesBeing creature"
    "\<forall> p. receivesBeing p \<longrightarrow> \<not> due p independent"
    "\<forall> p x. defect p x \<longrightarrow> due p x"
  shows "\<not> due creature independent \<and> \<not> defect creature independent"
  using assms by blast

lemma restricting_the_division_to_the_voluntary_is_compatible_with_real_corruption_beyond_that_scope:
  fixes naturalCase :: "'kind"
    and damaged voluntary fault penalty :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. damaged x \<longrightarrow> voluntary x \<longrightarrow> fault x \<or> penalty x"
    "damaged naturalCase \<and> \<not> voluntary naturalCase"
    "\<not> fault naturalCase \<and> \<not> penalty naturalCase"
  shows "(\<forall> x. damaged x \<longrightarrow> voluntary x \<longrightarrow> fault x \<or> penalty x) \<and> \<not> (\<forall> x. damaged x \<longrightarrow> fault x \<or> penalty x)"
  using assms by blast

lemma incitement_as_the_tempters_fault_does_not_transfer_that_fault_to_a_hearer_who_resists:
  fixes tempter hearer :: "'person"
    and incites suggested consents guiltyOfAssent guiltyOfIncitement :: "'person \<Rightarrow> bool"
  assumes "incites tempter \<and> suggested hearer"
    "\<forall> p. incites p \<longrightarrow> guiltyOfIncitement p"
    "\<not> consents hearer"
    "\<forall> p. guiltyOfAssent p \<longrightarrow> consents p"
  shows "(guiltyOfIncitement tempter \<and> \<not> guiltyOfAssent hearer) \<and> \<not> (\<forall> p. suggested p \<longrightarrow> guiltyOfAssent p)"
  using an_unconsented_suggestion_does_not_entail_the_sin_of_the_person_tempted[where hearer=hearer and suggested=suggested and consents=consents and guiltyOfAssent=guiltyOfAssent] assms by blast

lemma two_injuries_can_share_the_description_harm_while_only_one_is_an_injury_to_the_agents_integrity:
  fixes act :: "'kind"
    and harmsAction harmsAgent harm penalty :: "'kind \<Rightarrow> bool"
  assumes "harmsAction act \<and> \<not> harmsAgent act"
    "\<forall> x. harmsAction x \<longrightarrow> harm x"
    "\<forall> x. penalty x \<longrightarrow> harmsAgent x"
  shows "(harm act \<and> \<not> penalty act) \<and> \<not> (\<forall> x. harm x \<longrightarrow> penalty x)"
  using assms by blast

end
