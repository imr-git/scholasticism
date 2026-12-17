theory Personal_Identity_Living_Form_And_Instrumental_Power
  imports The_Death_Of_The_Human_Subject_And_The_Permanence_Of_The_Union
begin

lemma the_inference_from_other_dead_bodies_requires_transfer_of_the_ordinary_identity_condition:
  fixes christ :: "'b"
    and trulyDied sameUnderSubject :: "'b \<Rightarrow> bool"
  assumes "trulyDied christ"
    "\<forall> b. trulyDied b \<longrightarrow> \<not> sameUnderSubject b"
  shows "\<not> sameUnderSubject christ"
  using assms by blast

lemma the_same_matter_and_the_same_personal_hypostasis_are_distinct_grounds_of_continuity:
  fixes usual christ :: "'b"
    and sameMatter sameSubject :: "'b \<Rightarrow> bool"
  assumes "sameMatter usual \<and> \<not> sameSubject usual"
    "sameMatter christ \<and> sameSubject christ"
  shows "(sameMatter christ \<and> sameSubject christ) \<and> \<not> (\<forall> b. sameMatter b \<longrightarrow> sameSubject b)"
  using assms by blast

lemma an_unrestricted_rule_from_specific_difference_to_numerical_difference_generates_the_second_objection:
  fixes early late :: "'b"
    and sameForm numericallySame :: "'b \<Rightarrow> 'b \<Rightarrow> bool"
  assumes "\<not> sameForm early late"
    "\<forall> a b. numericallySame a b \<longrightarrow> sameForm a b"
  shows "\<not> numericallySame early late"
  using assms by blast

lemma one_suppositum_can_persist_where_the_condition_of_living_membership_in_the_species_changes:
  fixes early late :: "'t"
    and subject :: "'t \<Rightarrow> 'h"
    and animated :: "'t \<Rightarrow> bool"
  assumes "subject early = subject late"
    "animated early"
    "\<not> animated late"
  shows "(subject early = subject late \<and> early \<noteq> late) \<and> \<not> (\<forall> a b. subject a = subject b \<longrightarrow> a = b)"
proof -
  have pair: "subject early = subject late \<and> early \<noteq> late" by (rule one_hypostasis_can_persist_across_the_loss_of_living_organization[where living=early and dead=late and hypostasis=subject and animated=animated, OF assms(1-3)])
  then show ?thesis by blast
qed

lemma ceasing_to_exist_under_a_substantial_form_would_exclude_identity_if_all_identity_required_retaining_it:
  fixes earlier later :: "'t"
    and underForm :: "'t \<Rightarrow> bool"
    and same :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "underForm earlier"
    "\<not> underForm later"
    "\<forall> a b. same a b \<longrightarrow> underForm a \<longrightarrow> underForm b"
  shows "\<not> same earlier later"
  using assms by blast

lemma loss_of_the_form_of_life_does_not_entail_loss_of_the_one_personal_subject:
  fixes dead :: "'t"
    and livingForm sameSubject :: "'t \<Rightarrow> bool"
  assumes "\<not> livingForm dead"
    "sameSubject dead"
  shows "(\<not> livingForm dead \<and> sameSubject dead) \<and> \<not> (\<forall> t. \<not> livingForm t \<longrightarrow> \<not> sameSubject t)"
  using assms by blast

lemma the_letter_to_epictetus_tracks_the_referent_of_the_body_from_its_life_to_burial:
  fixes e b :: "'p"
    and actedInLife layInTomb :: "'p \<Rightarrow> bool"
  assumes "actedInLife e"
    "layInTomb b"
    "e = b"
  shows "\<exists> p. actedInLife p \<and> layInTomb p"
  using assms by metis

lemma separation_of_soul_and_body_and_resolution_into_elements_are_distinct_claims_about_corruption:
  fixes body :: "'b"
    and separated dissolved :: "'b \<Rightarrow> bool"
  assumes "separated body"
    "\<not> dissolved body"
  shows "(separated body \<and> \<not> dissolved body) \<and> \<not> (\<forall> b. separated b \<longleftrightarrow> dissolved b)"
  using assms by blast

lemma privation_viewed_in_isolation_lacks_a_positive_active_power:
  fixes death :: "'e"
    and mereAbsence actsByItself :: "'e \<Rightarrow> bool"
  assumes "mereAbsence death"
    "\<forall> e. mereAbsence e \<longrightarrow> \<not> actsByItself e"
  shows "\<not> actsByItself death"
  using assms by blast

lemma the_united_instruments_effect_need_not_be_produced_by_the_privation_taken_in_itself:
  fixes certainDeath :: "'e"
    and inherent fromDivinity effective :: "'e \<Rightarrow> bool"
  assumes "\<not> inherent certainDeath"
    "fromDivinity certainDeath"
    "\<forall> e. fromDivinity e \<longrightarrow> effective e"
  shows "effective certainDeath \<and> \<not> (\<forall> e. effective e \<longrightarrow> inherent e)"
  using assms by blast

lemma absence_of_the_animating_principle_excludes_further_merit_under_the_completed_state_of_death:
  fixes afterDeath :: "'t"
    and animated merits :: "'t \<Rightarrow> bool"
  assumes "\<not> animated afterDeath"
    "\<forall> t. merits t \<longrightarrow> animated t"
  shows "\<not> merits afterDeath"
  using assms by blast

lemma soteriological_efficacy_is_predicated_in_different_ways_of_dying_and_of_being_dead:
  fixes dying dead :: "'t"
    and merits efficient :: "'t \<Rightarrow> bool"
  assumes "merits dying"
    "\<not> merits dead"
    "efficient dead"
  shows "(merits dying \<and> efficient dead) \<and> \<not> (\<forall> t. efficient t \<longrightarrow> merits t)"
  using assms by blast

lemma a_universal_exclusion_of_bodily_causes_would_bar_a_bodily_death_from_a_spiritual_effect:
  fixes death good :: "'e"
    and bodily spiritual :: "'e \<Rightarrow> bool"
    and effects :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "bodily death"
    "spiritual good"
    "\<forall> e g. bodily e \<longrightarrow> spiritual g \<longrightarrow> \<not> effects e g"
  shows "\<not> effects death good"
  using assms by blast

lemma bodily_death_does_not_cancel_the_instruments_relation_to_divine_efficacy:
  fixes body divinity salvation :: "'e"
    and instrumentOf produces :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and dead :: "'e \<Rightarrow> bool"
  assumes "instrumentOf body divinity"
    "produces divinity salvation"
    "\<forall> a b x. instrumentOf a b \<longrightarrow> produces b x \<longrightarrow> produces a x"
    "dead body"
  shows "(produces body salvation \<and> produces divinity salvation) \<and> dead body"
  by (rule power_derived_from_the_principal_can_belong_to_a_weak_human_instrument[where humanAct=body and divinePower=divinity and salvation=salvation and instrumentOf=instrumentOf and produces=produces and weak=dead, OF assms(1-4)])

lemma augustines_one_death_and_two_deaths_distinguish_the_number_of_causes_from_the_number_of_effects:
  fixes death spiritual bodily :: "'e"
    and overcomes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "overcomes death spiritual"
    "overcomes death bodily"
    "spiritual \<noteq> bodily"
  shows "(\<exists> a b. a \<noteq> b \<and> overcomes death a \<and> overcomes death b) \<and> \<not> (\<forall> a b. overcomes death a \<longrightarrow> overcomes death b \<longrightarrow> a = b)"
  using assms by blast

end
