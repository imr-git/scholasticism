theory Aquinas_SupplementGroundsForCensure
  imports Aquinas_SupplementCommunionAndCorrection
begin

lemma a_spiritual_penalty_exceeding_the_temporal_loss_is_disproportionate_only_if_loss_sets_the_ceiling_for_culpability:
  fixes loss guilt penalty :: "nat"
  assumes "loss < penalty"
      "guilt \<le> loss"
  shows "guilt < penalty"
  using assms by simp

lemma the_prohibition_on_returning_evil_excludes_a_penalty_only_under_the_retaliatory_description:
  fixes sentence :: "'e"
    and repaysEvil lawful :: "'e \<Rightarrow> bool"
  assumes "repaysEvil sentence"
      "(\<forall> x. repaysEvil x \<longrightarrow> \<not> lawful x)"
  shows "\<not> lawful sentence"
  using assms by blast

lemma the_acts_case_would_support_a_lesser_corrective_penalty_under_an_explicit_a_fortiori_rule:
  fixes fraud :: "'e"
    and graveSentenceRecorded lesserCensureMayBePermitted :: "'e \<Rightarrow> bool"
  assumes "graveSentenceRecorded fraud"
      "(\<forall> x. graveSentenceRecorded x \<longrightarrow> lesserCensureMayBePermitted x)"
  shows "(\<exists> x. lesserCensureMayBePermitted x)"
  using assms by blast

lemma a_penalty_can_exceed_material_harm_without_exceeding_the_gravity_of_culpable_intention:
  fixes materialHarm penalty culpability :: "nat"
  assumes "materialHarm < penalty"
      "penalty \<le> culpability"
  shows "materialHarm < culpability \<and> \<not> culpability < penalty"
  using assms by auto

lemma benefit_through_correction_is_compatible_with_an_immediately_burdensome_measure:
  fixes sentence :: "'e"
    and burden corrects benefits :: "'e \<Rightarrow> bool"
  assumes "burden sentence"
      "corrects sentence"
      "(\<forall> x. corrects x \<longrightarrow> benefits x)"
  shows "burden sentence \<and> benefits sentence"
  using assms by blast

lemma the_inviolability_of_interior_grace_excludes_every_external_effect_only_by_identifying_the_two:
  fixes unjustSentence :: "'e"
    and removesGrace hasExternalEffect :: "'e \<Rightarrow> bool"
  assumes "\<not> removesGrace unjustSentence"
      "(\<forall> x. hasExternalEffect x \<longrightarrow> removesGrace x)"
  shows "\<not> hasExternalEffect unjustSentence"
  using assms by blast

lemma jeromes_rejection_of_an_unjust_disposition_of_guilt_reaches_punishment_only_under_an_equivalence_of_effects:
  fixes sentence :: "'e"
    and changesGuilt imposesPenalty :: "'e \<Rightarrow> bool"
  assumes "\<not> changesGuilt sentence"
      "(\<forall> x. imposesPenalty x \<longrightarrow> changesGuilt x)"
  shows "\<not> imposesPenalty sentence"
  using assms by blast

lemma the_duty_to_take_an_unjust_order_seriously_indicates_a_possible_effect_under_the_stated_reason_for_fear:
  fixes sentence :: "'e"
    and shouldFear canHarm :: "'e \<Rightarrow> bool"
  assumes "shouldFear sentence"
      "(\<forall> x. shouldFear x \<longrightarrow> canHarm x)"
  shows "canHarm sentence"
  using assms by blast

lemma unjust_loss_of_a_disposition_for_grace_can_coexist_with_the_retention_of_grace:
  fixes person :: "'e"
    and wronglyDeprivedOfTeaching retainsGrace :: "'e \<Rightarrow> bool"
  assumes "wronglyDeprivedOfTeaching person"
      "retainsGrace person"
  shows "\<not> ((\<forall> x. wronglyDeprivedOfTeaching x \<longrightarrow> \<not> retainsGrace x))"
  using assms by blast

lemma an_unjustly_imposed_penalty_can_have_effect_without_deciding_the_subjects_guilt:
  fixes person :: "'e"
    and penaltyHasEffect guiltyOfAllegedAct :: "'e \<Rightarrow> bool"
  assumes "penaltyHasEffect person"
      "\<not> guiltyOfAllegedAct person"
  shows "(\<exists> x. penaltyHasEffect x \<and> \<not> guiltyOfAllegedAct x)"
  using assms by blast

lemma baptismal_communion_admits_exactly_three_participation_states:
  fixes inFellowship receivesSacraments :: bool
  shows "(receivesSacraments \<longrightarrow> inFellowship) \<longleftrightarrow>
         ((inFellowship \<and> receivesSacraments) \<or>
          (inFellowship \<and> \<not> receivesSacraments) \<or>
          (\<not> inFellowship \<and> \<not> receivesSacraments))"
  by blast

record censure_assessment =
  proper_motive :: bool
  nullifying_defect :: bool
  correct_on_facts :: bool

definition externally_operative where
  "externally_operative s \<longleftrightarrow> \<not> nullifying_defect s"

lemma validity_can_persist_with_bad_motive_or_an_innocent_subject:
  "(\<exists>s::censure_assessment. \<not> proper_motive s \<and> correct_on_facts s \<and> externally_operative s) \<and>
   (\<exists>s::censure_assessment. proper_motive s \<and> \<not> correct_on_facts s \<and> externally_operative s) \<and>
   (\<forall>s::censure_assessment. nullifying_defect s \<longrightarrow> \<not> externally_operative s)"
proof -
  let ?first = "\<lparr>proper_motive = False, nullifying_defect = False, correct_on_facts = True\<rparr>"
  let ?second = "\<lparr>proper_motive = True, nullifying_defect = False, correct_on_facts = False\<rparr>"
  have first: "\<not> proper_motive ?first \<and> correct_on_facts ?first \<and> externally_operative ?first"
    by (simp add: externally_operative_def)
  have second: "proper_motive ?second \<and> \<not> correct_on_facts ?second \<and> externally_operative ?second"
    by (simp add: externally_operative_def)
  have first_exists: "\<exists>s::censure_assessment. \<not> proper_motive s \<and> correct_on_facts s \<and> externally_operative s"
    by (rule exI[where x="?first"], rule first)
  have second_exists: "\<exists>s::censure_assessment. proper_motive s \<and> \<not> correct_on_facts s \<and> externally_operative s"
    by (rule exI[where x="?second"], rule second)
  have nullity: "\<forall>s::censure_assessment. nullifying_defect s \<longrightarrow> \<not> externally_operative s"
    by (simp add: externally_operative_def)
  show ?thesis using first_exists second_exists nullity by blast
qed

end
