theory Aquinas_ProvidenceAndTheDifferentRespectsInACalamity
  imports Aquinas_TheGoodAgentTheDefectiveActAndTheIncidentalEffect Lombard_Fault_Punishment_And_Authorship_Arguments
begin

lemma the_prophetic_use_of_evil_for_a_calamity_can_support_divine_authorship_of_something_so_named:
  fixes disaster :: "'kind"
    and publicCalamity calledEvil attributed :: "'kind \<Rightarrow> bool"
  assumes "publicCalamity disaster \<and> attributed disaster"
    "\<forall> e. publicCalamity e \<longrightarrow> calledEvil e"
  shows "(\<exists> e. calledEvil e \<and> attributed e) \<and> \<not> (\<forall> e. calledEvil e \<longrightarrow> \<not> attributed e)"
  using assms by blast

lemma unrestricted_transfer_from_every_secondary_effect_to_the_first_cause_would_include_its_defective_character:
  fixes god :: "'kind"
    and evil good :: "'kind \<Rightarrow> bool"
    and originates produces :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> e. evil e \<longrightarrow> (\<exists> g. good g \<and> produces g e)"
    "\<forall> g. good g \<longrightarrow> originates god g"
    "\<forall> x y z. originates x y \<longrightarrow> produces y z \<longrightarrow> produces x z"
  shows "\<forall> e. evil e \<longrightarrow> (\<exists> g. (good g \<and> originates god g) \<and> (produces g e \<and> produces god e))"
  using assms by blast

lemma the_pilot_example_gives_opposed_outcomes_by_presence_and_absence_and_requires_an_added_premise_to_generalize:
  fixes pilot provider :: "'person"
    and saves canOmit lossFromOmission :: "'person \<Rightarrow> bool"
  assumes "saves pilot \<and> saves provider"
    "canOmit pilot \<and> \<not> canOmit provider"
    "\<forall> p. lossFromOmission p \<longrightarrow> canOmit p"
  shows "(saves provider \<and> \<not> lossFromOmission provider) \<and> \<not> (\<forall> p. saves p \<longrightarrow> lossFromOmission p)"
  using assms by blast

lemma the_explanation_of_a_things_existence_and_the_explanation_of_its_falling_away_have_different_objects:
  fixes beingOfThing fallingAway :: "'kind"
    and explainsAsBeing tendsToNonbeing fromGod :: "'kind \<Rightarrow> bool"
  assumes "explainsAsBeing beingOfThing"
    "\<forall> x. explainsAsBeing x \<longrightarrow> fromGod x"
    "tendsToNonbeing fallingAway"
    "\<forall> x. tendsToNonbeing x \<longrightarrow> \<not> fromGod x"
  shows "(fromGod beingOfThing \<and> \<not> fromGod fallingAway) \<and> beingOfThing \<noteq> fallingAway"
  using assms by metis

lemma a_defect_of_the_operation_cannot_be_attributed_to_a_principal_cause_whose_action_has_no_defect:
  fixes god creature :: "'person"
    and fault :: "'kind"
    and lack :: "'person \<Rightarrow> bool"
    and defectiveIn :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and failureOfAction :: "'kind \<Rightarrow> bool"
  assumes "\<not> lack god"
    "failureOfAction fault"
    "\<forall> p x. failureOfAction x \<longrightarrow> defectiveIn p x \<longrightarrow> lack p"
    "defectiveIn creature fault"
  shows "(defectiveIn creature fault \<and> \<not> defectiveIn god fault) \<and> creature \<noteq> god"
  using assms by metis

lemma an_actual_loss_within_the_intended_order_presupposes_an_occurrence_in_that_order:
  fixes bearer :: "'person"
    and vulnerable :: "'person \<Rightarrow> bool"
    and due holds :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and evilIn :: "'person \<Rightarrow> bool"
    and intendedOrder :: "bool"
  assumes "intendedOrder"
    "vulnerable bearer"
    "\<forall> x. vulnerable x \<longrightarrow> (\<exists> p. due x p \<and> \<not> holds x p)"
    "\<forall> x p. due x p \<longrightarrow> \<not> holds x p \<longrightarrow> evilIn x"
  shows "intendedOrder \<and> ((\<exists> p. due bearer p \<and> \<not> holds bearer p) \<and> (\<exists> x. evilIn x))"
  using actual_corruption_requires_an_occurrence_in_addition_to_the_existence_of_a_fallible_good[where bearer=bearer and vulnerable=vulnerable and due=due and holds=holds and evilIn=evilIn] assms by blast

lemma the_death_attributed_in_hannahs_song_and_the_death_denied_in_wisdom_are_compatible_under_distinct_causal_descriptions:
  fixes death fault :: "'kind"
    and ordains culpable penalty directlyIntended :: "'kind \<Rightarrow> bool"
  assumes "ordains death"
    "penalty death"
    "culpable fault"
    "\<forall> x. culpable x \<longrightarrow> \<not> ordains x"
    "\<not> directlyIntended death"
  shows "(ordains death \<and> \<not> directlyIntended death) \<and> ((death \<noteq> fault \<and> \<not> ordains fault) \<and> \<not> (\<forall> x. ordains x \<longrightarrow> directlyIntended x))"
  using the_penalty_of_death_does_not_make_its_judge_author_of_the_deserving_fault[where death=death and fault=fault and ordains=ordains and culpable=culpable and penalty=penalty] assms by blast

lemma the_good_of_just_order_can_explain_the_penalty_without_entering_the_origin_of_the_fault_it_punishes:
  fixes penalty fault :: "'kind"
    and justResponseTo :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and ordained disorderedAct :: "'kind \<Rightarrow> bool"
  assumes "justResponseTo penalty fault"
    "\<forall> p f. justResponseTo p f \<longrightarrow> ordained p"
    "disorderedAct fault"
    "\<forall> f. disorderedAct f \<longrightarrow> \<not> ordained f"
  shows "(ordained penalty \<and> \<not> ordained fault) \<and> penalty \<noteq> fault"
  using assms by metis

lemma calling_the_citys_punishment_evil_does_not_transfer_divine_authorship_to_the_offense:
  fixes calamity offense :: "'kind"
    and ordains culpable penalty calledEvil :: "'kind \<Rightarrow> bool"
  assumes "ordains calamity"
    "penalty calamity"
    "culpable offense"
    "\<forall> x. culpable x \<longrightarrow> \<not> ordains x"
    "calledEvil calamity \<and> calledEvil offense"
  shows "(calledEvil calamity \<and> ordains calamity) \<and> ((calledEvil offense \<and> \<not> ordains offense) \<and> \<not> (\<forall> x. calledEvil x \<longrightarrow> ordains x))"
  using the_penalty_of_death_does_not_make_its_judge_author_of_the_deserving_fault[where death=calamity and fault=offense and ordains=ordains and culpable=culpable and penalty=penalty] assms by blast

lemma the_motive_power_and_the_condition_of_a_leg_explain_different_aspects_of_the_same_limping_step:
  fixes power leg :: "'person"
    and motion unevenness :: "'kind"
    and explains :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "explains power motion"
    "explains leg unevenness \<and> \<not> explains power unevenness"
  shows "(motion \<noteq> unevenness \<and> power \<noteq> leg) \<and> \<not> (\<forall> aspect. explains leg aspect \<longrightarrow> explains power aspect)"
  using assms by metis

lemma a_shipwreck_explained_by_an_omission_does_not_support_the_same_explanation_where_all_requisite_aid_is_given:
  fixes sailor god :: "'person"
    and rescue :: "'kind"
    and required does :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and negligentCause :: "'person \<Rightarrow> bool"
  assumes "required sailor rescue \<and> \<not> does sailor rescue"
    "\<forall> x. required god x \<longrightarrow> does god x"
    "\<forall> p. negligentCause p \<longleftrightarrow> (\<exists> x. required p x \<and> \<not> does p x)"
  shows "(negligentCause sailor \<and> \<not> negligentCause god) \<and> sailor \<noteq> god"
  using assms by metis

end
