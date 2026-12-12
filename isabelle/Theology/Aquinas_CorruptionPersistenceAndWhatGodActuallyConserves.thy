theory Aquinas_CorruptionPersistenceAndWhatGodActuallyConserves
  imports Aquinas_WithdrawalOfAGiftAndTheNonbeingOfItsRecipient
begin

lemma correspondence_of_end_and_beginning_does_not_by_itself_require_a_final_state_with_no_created_beings:
  fixes before finalStage :: "'stage"
    and existsCreature manifestsPower :: "'stage \<Rightarrow> bool"
  assumes "\<not> existsCreature before"
    "existsCreature finalStage"
    "manifestsPower before \<and> manifestsPower finalStage"
  shows "(manifestsPower before \<longleftrightarrow> manifestsPower finalStage) \<and> \<not> (existsCreature before \<longleftrightarrow> existsCreature finalStage)"
  using assms by blast

lemma a_finite_created_power_would_limit_duration_only_if_continued_existence_had_to_be_supplied_by_that_very_power:
  fixes finiteReception perpetualSource :: "bool"
    and supported :: "'time \<Rightarrow> bool"
  assumes "finiteReception"
    "perpetualSource"
    "perpetualSource \<longrightarrow> (\<forall> t. supported t)"
  shows "finiteReception \<and> (\<forall> t. supported t) \<and> \<not> (\<exists> t. \<not> supported t)"
  using assms by blast

lemma a_form_ceasing_to_be_actual_does_not_entail_the_disappearance_of_the_subjects_capacity_for_that_form:
  fixes earlier afterward :: "'stage"
    and actual possibleInSubject hasMaterialPart :: "'stage \<Rightarrow> bool"
  assumes "actual earlier"
    "\<not> actual afterward"
    "possibleInSubject afterward"
    "\<not> hasMaterialPart afterward"
  shows "(\<not> actual afterward \<and> possibleInSubject afterward \<and> \<not> hasMaterialPart afterward) \<and> earlier \<noteq> afterward"
  using assms by metis

lemma ecclesiastess_statement_that_gods_work_endures_requires_an_identification_of_the_work_counted_before_it_excludes_the_loss_of_every_individual_form:
  fixes earlier later :: "'stage"
    and enduringSubject individualForm :: "'stage \<Rightarrow> bool"
  assumes "\<forall> t. enduringSubject t"
    "individualForm earlier \<and> \<not> individualForm later"
  shows "(enduringSubject earlier \<and> enduringSubject later) \<and> \<not> (\<forall> t. enduringSubject t \<longrightarrow> individualForm t)"
  using assms by blast

lemma the_material_and_immaterial_branches_exclude_natural_annihilation_for_different_reasons:
  fixes immaterial material potencyForNonbeing matterRemains naturalAnnihilation :: "'being \<Rightarrow> bool"
  assumes "\<forall> x. immaterial x \<or> material x"
    "\<forall> x. immaterial x \<longrightarrow> \<not> potencyForNonbeing x"
    "\<forall> x. material x \<longrightarrow> matterRemains x"
    "\<forall> x. naturalAnnihilation x \<longrightarrow> potencyForNonbeing x \<and> \<not> matterRemains x"
  shows "\<forall> x. \<not> naturalAnnihilation x"
  using assms by blast

lemma excluding_actual_annihilation_requires_both_the_natural_argument_and_a_further_premise_about_extraordinary_divine_action:
  fixes annihilated naturalLoss extraordinaryLoss lossManifestsGrace :: "'being \<Rightarrow> bool"
  assumes "\<forall> x. annihilated x \<longrightarrow> naturalLoss x \<or> extraordinaryLoss x"
    "\<forall> x. \<not> naturalLoss x"
    "\<forall> x. extraordinaryLoss x \<longrightarrow> lossManifestsGrace x"
    "\<forall> x. lossManifestsGrace x \<longrightarrow> \<not> extraordinaryLoss x"
  shows "\<not> (\<exists> x. annihilated x)"
  using natural_corruption_and_supernatural_manifestation_do_not_entail_annihilation[where annihilated=annihilated and naturalAnnihilation=naturalLoss and extraordinaryAnnihilation=extraordinaryLoss] assms by blast

lemma the_creation_of_a_previously_absent_work_and_the_upholding_of_an_existing_work_can_both_manifest_the_givers_power:
  fixes origin continuation :: "'phase"
    and gives sustains manifests :: "'phase \<Rightarrow> bool"
  assumes "gives origin"
    "sustains continuation"
    "\<forall> p. gives p \<longrightarrow> manifests p"
    "\<forall> p. sustains p \<longrightarrow> manifests p"
  shows "(gives origin \<and> manifests origin) \<and> (sustains continuation \<and> manifests continuation)"
  using assms by blast

lemma a_finite_receiver_without_a_contrary_and_a_corruptible_receiver_can_have_different_durations_under_the_same_unbounded_source:
  fixes spirit body :: "'thing"
    and late :: "'stage"
    and finite :: "'thing \<Rightarrow> bool"
    and hindered receives :: "'thing \<Rightarrow> 'stage \<Rightarrow> bool"
  assumes "finite spirit \<and> finite body"
    "\<forall> t. \<not> hindered spirit t"
    "hindered body late"
    "\<forall> x t. \<not> hindered x t \<longrightarrow> receives x t"
    "\<forall> x t. hindered x t \<longrightarrow> \<not> receives x t"
  shows "(finite spirit \<and> (\<forall> t. receives spirit t)) \<and> (finite body \<and> \<not> receives body late) \<and> spirit \<noteq> body"
  using assms by metis

lemma potential_persistence_in_a_subject_requires_no_surviving_constituent_of_the_lost_form_or_accident:
  fixes lost :: "'form"
    and subject :: "'material"
    and actual :: "'form \<Rightarrow> bool"
    and possibleIn survivingPart :: "'form \<Rightarrow> 'material \<Rightarrow> bool"
  assumes "\<not> actual lost"
    "possibleIn lost subject"
    "\<forall> p. \<not> survivingPart lost p"
  shows "(\<not> actual lost \<and> (\<exists> m. possibleIn lost m)) \<and> \<not> (\<exists> p. survivingPart lost p)"
  using assms by blast

end
