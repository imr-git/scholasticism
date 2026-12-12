theory The_Measure_Of_Redress_And_The_Persistence_Of_Hatred
  imports The_Redress_And_The_Person_Held_Responsible Why_The_Two_Objects_Of_Anger_Must_Matter Consent_To_Injustice_And_The_Relative_Gravity_Of_Anger_Disputed
begin

lemma unqualified_ill_will_and_apparently_just_redress_can_differ_in_eligibility_for_justice:
  assumes same: "aims anger loss \<and> aims hatred loss" and ill: "asHarm hatred" and redress: "asJust anger"
    and bare: "\<forall>a. asHarm a \<longrightarrow> unconditional a" and qualification0: "\<forall>a. asJust a \<longrightarrow> \<not> unconditional a"
    and justice: "\<And>a. asJust a \<Longrightarrow> measured a \<Longrightarrow> eligible a" and limit: "\<And>a. eligible a \<Longrightarrow> \<not> unconditional a"
  shows "anger \<noteq> hatred \<and> (measured anger \<longrightarrow> eligible anger) \<and> \<not> eligible hatred \<and>
    \<not> (\<forall>a b. aims a loss \<longrightarrow> aims b loss \<longrightarrow> (unconditional a \<longleftrightarrow> unconditional b))"
proof -
  have formal: "anger \<noteq> hatred \<and> \<not> (\<forall>a b. aims a loss \<longrightarrow> aims b loss \<longrightarrow> (unconditional a \<longleftrightarrow> unconditional b))"
    using agreement_in_the_effect_sought_leaves_the_formal_reasons_of_anger_and_hatred_distinct[where aims=aims and anger=anger and hatred=hatred and outcome=loss and asHarm=asHarm and asJust=asJust and unconditional=unconditional, OF same ill redress bare qualification0] .
  have excluded: "\<not> eligible hatred" using limit[of hatred] bare[rule_format, OF ill] by blast
  show ?thesis using formal justice[OF redress] excluded by blast
qed

lemma judged_recompense_has_a_limit_that_unqualified_pursuit_of_harm_need_not_have:
  fixes due :: nat
  shows "let asRedress = (\<lambda>n::nat. n \<le> due); asHarm = (\<lambda>_::nat. True)
    in asRedress due \<and> \<not> asRedress (due + 1) \<and> (\<forall>n. due < n \<longrightarrow> \<not> asRedress n) \<and> (\<forall>proposed. \<exists>greater. proposed < greater \<and> asHarm greater)"
proof -
  have unbounded: "\<forall>proposed::nat. \<exists>greater. proposed < greater"
  proof
    fix proposed :: nat
    show "\<exists>greater. proposed < greater" by (rule exI[of _ "Suc proposed"], simp)
  qed
  show ?thesis using unbounded by (simp add: Let_def)
qed

lemma gravity_by_the_end_sought_and_intensity_at_the_first_impulse_can_give_opposite_rankings:
  assumes shared: "canYield hatred loss \<and> canYield anger loss" and first: "worseEnd hatred envy" and second: "worseEnd envy anger"
    and order: "\<forall>x y z. worseEnd x y \<longrightarrow> worseEnd y z \<longrightarrow> worseEnd x z" and rush: "strongerImpulse anger hatred"
    and asymmetry: "\<And>a b. strongerImpulse a b \<Longrightarrow> \<not> strongerImpulse b a"
  shows "(canYield hatred loss \<and> canYield anger loss) \<and> (worseEnd hatred anger \<and> strongerImpulse anger hatred) \<and>
    \<not> (\<forall>a b. worseEnd a b \<longrightarrow> strongerImpulse a b)"
proof -
  have severity: "canYield hatred loss \<and> canYield anger loss \<and> worseEnd hatred anger"
    using the_same_serious_harm_is_compatible_with_different_intended_ends_and_a_distinct_ranking_by_object[where canYield=canYield and graverByObject=worseEnd and hatred=hatred and anger=anger and envy=envy and loss=loss, OF shared first second order] .
  show ?thesis using severity rush asymmetry[OF rush] by blast
qed

lemma the_recipient_can_experience_an_unwelcome_pain_without_recognizing_its_reason:
  assumes a: "unwelcome explained \<and> painful explained \<and> imposedForFault explained \<and> perceives explained \<and> recognizes explained"
    and b: "unwelcome unexplained \<and> painful unexplained \<and> imposedForFault unexplained \<and> perceives unexplained \<and> \<not> recognizes unexplained"
  shows "(recognizes explained \<and> \<not> recognizes unexplained) \<and> explained \<noteq> unexplained \<and>
    \<not> (\<forall>e. unwelcome e \<and> painful e \<and> imposedForFault e \<and> perceives e \<longrightarrow> recognizes e)"
  using a b by auto

lemma voluntary_injustice_and_imprudence_break_the_inference_from_absence_of_sorrow_to_absence_of_evil:
  assumes wrong: "bad injustice \<and> bad imprudence" and chosen: "embraced injustice \<and> embraced imprudence"
    and these: "\<And>e. embraced e \<Longrightarrow> \<not> grieves e"
  shows "(bad injustice \<and> \<not> grieves injustice) \<and> (bad imprudence \<and> \<not> grieves imprudence) \<and> \<not> (\<forall>e. \<not> grieves e \<longrightarrow> \<not> bad e)"
  using wrong chosen these[of injustice] these[of imprudence] by blast

lemma the_number_of_concurrent_causes_does_not_bound_the_duration_of_a_settled_hostility:
  fixes agitationEnds dispositionEnds :: nat
  assumes longer: "agitationEnds < dispositionEnds"
  shows "(contributes_to_anger Sorrow \<and> contributes_to_anger Desire \<and> contributes_to_anger Hope) \<and>
    length [Sorrow, Desire, Hope] > length [dispositionEnds] \<and> (\<exists>t. \<not> t \<le> agitationEnds \<and> t \<le> dispositionEnds)"
proof -
  have prior: "contributes_to_anger Hope \<and> contributes_to_anger Sorrow"
    using opposed_valences_within_angers_causes_can_coexist_with_no_external_partner by blast
  have desire: "contributes_to_anger Desire" by (simp add: contributes_to_anger_def)
  have last: "\<exists>t. \<not> t \<le> agitationEnds \<and> t \<le> dispositionEnds" using longer by (intro exI[of _ dispositionEnds], simp)
  show ?thesis using prior desire last by simp
qed

lemma the_beam_in_augustines_warning_is_a_possible_outcome_of_a_quarrel:
  shows "\<exists>initial hatred :: bool \<Rightarrow> bool. (\<exists>p. initial p \<and> hatred p) \<and> (\<exists>p. initial p \<and> \<not> hatred p) \<and> \<not> (\<forall>p. initial p \<longrightarrow> hatred p)"
proof -
  obtain initial reconciliation hatred warning :: "bool \<Rightarrow> bool" where allAngry: "\<forall>p. initial p"
    and resolved: "\<not> hatred True" and growth: "hatred False"
    using the_rules_johannine_warning_about_hatred_allows_an_initial_anger_that_is_reconciled by blast
  show ?thesis
    apply (rule exI[of _ initial])
    apply (rule exI[of _ hatred])
    using allAngry resolved growth by blast
qed

lemma stating_one_specific_loss_does_not_establish_that_its_ground_is_redress:
  shows "\<exists>seeksLoss asRedress rejectsOffice :: bool \<Rightarrow> bool. (\<forall>e. seeksLoss e) \<and> (asRedress True \<and> \<not> rejectsOffice True) \<and>
    (rejectsOffice False \<and> \<not> asRedress False) \<and> \<not> (\<forall>e. seeksLoss e \<longrightarrow> asRedress e)"
  by (rule exI[of _ "\<lambda>e::bool. True"], rule exI[of _ "\<lambda>e::bool. e"], rule exI[of _ "\<lambda>e::bool. \<not>e"], simp add: all_bool_eq)

end
