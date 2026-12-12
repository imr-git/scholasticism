theory Gifts_Instruction_And_The_Causal_Powers_Of_Things_Disputed
  imports Reported_Omens_And_The_Ends_Of_Allocation_Disputed Observance_And_Causal_Grounds
begin

lemma a_good_end_and_an_independently_permissible_act_do_not_exhaust_the_moral_description_of_the_means:
  fixes independentlyPermitted goodRemoteEnd dueMeans :: "'a \<Rightarrow> bool"
    and observance :: "'a"
  assumes "independentlyPermitted observance"
    "goodRemoteEnd observance"
    "\<not> dueMeans observance"
  shows "\<not> (\<forall> a. independentlyPermitted a \<longrightarrow> goodRemoteEnd a \<longrightarrow> dueMeans a)"
  using assms by blast

lemma the_gift_in_daniel_does_not_turn_a_shared_case_of_abstinence_into_a_repeatable_guarantee_of_knowledge:
  fixes observesAbstinence receivesKnowledge :: "'p \<Rightarrow> bool"
    and youths imitator :: "'p"
  assumes "observesAbstinence youths \<and> receivesKnowledge youths"
    "observesAbstinence imitator"
    "\<not> receivesKnowledge imitator"
  shows "receivesKnowledge youths \<and> \<not> (\<forall> p. observesAbstinence p \<longrightarrow> receivesKnowledge p)"
  using assms by blast

lemma a_sources_possession_of_knowledge_does_not_itself_authorize_reliance_on_that_source:
  fixes knowsNecessaryTruth maySeekGuidanceFrom :: "'p \<Rightarrow> bool"
    and source :: "'p"
  assumes "knowsNecessaryTruth source"
    "\<not> maySeekGuidanceFrom source"
  shows "\<not> (\<forall> p. knowsNecessaryTruth p \<longrightarrow> maySeekGuidanceFrom p)"
  using assms by blast

lemma the_contrary_applies_the_prohibition_of_inquiry_by_a_particular_kind_of_alliance:
  fixes attributedAlliance forbidden :: "'a \<Rightarrow> bool"
    and practice :: "'a"
  assumes "attributedAlliance practice"
    "\<forall> a. attributedAlliance a \<longrightarrow> forbidden a"
  shows "forbidden practice"
  using assms by blast

lemma a_good_end_does_not_make_an_improper_means_a_good_way_of_acquiring_knowledge:
  fixes seeksKnowledge fittingMeans goodAcquisition :: "'a \<Rightarrow> bool"
    and prescribedPractice :: "'a"
  assumes "seeksKnowledge prescribedPractice"
    "\<not> fittingMeans prescribedPractice"
    "\<forall> a. goodAcquisition a \<longrightarrow> fittingMeans a"
  shows "seeksKnowledge prescribedPractice \<and> \<not> goodAcquisition prescribedPractice"
  using assms by blast

lemma aquinas_attributes_the_gift_to_the_youths_obedience_rather_than_to_an_automatic_property_of_the_diet:
  fixes observedInObedience followedByGift automaticCause :: "'a \<Rightarrow> bool"
    and danielsAbstention :: "'a"
  assumes "observedInObedience danielsAbstention"
    "followedByGift danielsAbstention"
    "\<not> automaticCause danielsAbstention"
  shows "(observedInObedience danielsAbstention \<and> followedByGift danielsAbstention) \<and> \<not> (\<forall> a. observedInObedience a \<longrightarrow> followedByGift a \<longrightarrow> automaticCause a)"
  using assms by blast

lemma an_objection_to_the_kind_of_association_can_survive_even_where_a_proposed_informant_knows_the_answer:
  fixes sourceKnows prohibitedAssociation permissibleInquiry :: "'a \<Rightarrow> bool"
    and approach :: "'a"
  assumes "sourceKnows approach"
    "prohibitedAssociation approach"
    "\<forall> a. prohibitedAssociation a \<longrightarrow> \<not> permissibleInquiry a"
  shows "sourceKnows approach \<and> \<not> permissibleInquiry approach"
  using assms by blast

lemma lack_of_an_explanation_for_a_power_does_not_entail_the_absence_of_a_natural_effect:
  fixes hasNaturalPower mechanismExplained :: "'c \<Rightarrow> 'e \<Rightarrow> bool"
    and cause :: "'c"
    and effect :: "'e"
  assumes "hasNaturalPower cause effect"
    "\<not> mechanismExplained cause effect"
  shows "\<not> (\<forall> c e. hasNaturalPower c e \<longrightarrow> mechanismExplained c e)"
  using assms by blast

lemma the_material_of_an_artifact_and_its_arrangement_as_a_sign_need_not_have_the_same_powers:
  fixes materialHasPower arrangementHasPower :: "'a \<Rightarrow> bool"
    and artifact :: "'a"
  assumes "materialHasPower artifact"
    "\<not> arrangementHasPower artifact"
  shows "\<not> (\<forall> a. materialHasPower a \<longrightarrow> arrangementHasPower a)"
  using assms by blast

lemma deriving_a_power_from_god_does_not_confer_on_every_person_the_right_to_employ_it:
  fixes hasDerivativePower licensedForUse :: "'p \<Rightarrow> bool"
    and agent :: "'p"
  assumes "hasDerivativePower agent"
    "\<not> licensedForUse agent"
  shows "\<not> (\<forall> p. hasDerivativePower p \<longrightarrow> licensedForUse p)"
  using assms by blast

lemma augustine_identifies_a_class_of_sign_based_observances_rejected_under_the_claim_of_remedy:
  fixes advertisedAsRemedy rejectedObservance :: "'a \<Rightarrow> bool"
    and purportedRemedy :: "'a"
  assumes "advertisedAsRemedy purportedRemedy"
    "rejectedObservance purportedRemedy"
  shows "\<not> (\<forall> a. advertisedAsRemedy a \<longrightarrow> \<not> rejectedObservance a)"
  using assms by blast

lemma a_natural_thing_may_be_used_as_a_cause_for_an_effect_within_its_own_power:
  fixes hasPower mayUseAsCause :: "'c \<Rightarrow> 'e \<Rightarrow> bool"
    and means :: "'c"
    and effect :: "'e"
  assumes "hasPower means effect"
    "\<forall> c e. hasPower c e \<longrightarrow> mayUseAsCause c e"
  shows "\<exists> c. hasPower c effect \<and> mayUseAsCause c effect"
  using assms by (rule using_a_natural_cause_for_its_proper_effect_differs_from_arbitrary_signification)

lemma an_effect_due_to_a_material_does_not_by_itself_belong_to_the_figure_as_a_figure:
  fixes dueToMaterial dueToSymbolicFigure :: "'a \<Rightarrow> bool"
    and effect :: "'a"
  assumes "dueToMaterial effect"
    "\<not> dueToSymbolicFigure effect"
  shows "\<exists> a. dueToMaterial a \<and> \<not> dueToSymbolicFigure a"
  using assms by blast

lemma divine_dominion_and_a_human_delegation_have_different_scopes_in_aquinass_account:
  fixes hasUnrestrictedTitle :: "'p \<Rightarrow> bool"
    and god human :: "'p"
  assumes "hasUnrestrictedTitle god"
    "\<not> hasUnrestrictedTitle human"
  shows "god \<noteq> human \<and> \<not> (\<forall> p. hasUnrestrictedTitle p)"
  using assms by auto

end
