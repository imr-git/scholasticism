theory Consent_Parental_Care_And_The_Limits_Of_Human_Ministry
  imports Jurisdiction_And_Care_Disputed The_Recipients_Intention_Faith_And_The_Churchs_Profession
begin

lemma the_transfer_from_the_gravity_of_a_danger_to_an_outsiders_authority_requires_a_separate_principle:
  fixes spiritual temporal :: "'d"
    and moreSerious :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
    and authorized :: "'d \<Rightarrow> bool"
  assumes "moreSerious spiritual temporal"
    "authorized temporal"
    "\<forall> d e. moreSerious d e \<longrightarrow> authorized e \<longrightarrow> authorized d"
  shows "authorized spiritual"
  by (rule ranking_two_dangers_does_not_itself_establish_an_outsiders_right_to_intervene[where moreSerious=moreSerious and outsiderAuthorized=authorized and spiritual=spiritual and temporal=temporal, OF assms(1-3)])

lemma the_intended_spiritual_benefit_does_not_by_itself_authorize_infringement_of_the_childs_relationship_of_care:
  fixes actGiven :: "'a"
    and seeksBenefit respectsCare permissible :: "'a \<Rightarrow> bool"
  assumes "seeksBenefit actGiven"
    "\<not> respectsCare actGiven"
    "\<forall> a. permissible a \<longrightarrow> respectsCare a"
  shows "\<exists> a. seeksBenefit a \<and> \<not> permissible a"
  by (rule the_desire_to_protect_a_child_does_not_remove_the_condition_of_rightful_care[where seeksBenefit=seeksBenefit and respectsCareRight=respectsCare and permissible=permissible and unauthorizedAct=actGiven, OF assms(1-3)])

lemma the_asserted_civil_status_yields_an_unrestricted_authority_over_a_child_only_on_the_objections_assumption_about_its_scope:
  fixes ruler :: "'r"
    and civilClaim unlimitedCare :: "'r \<Rightarrow> bool"
  assumes "civilClaim ruler"
    "\<forall> r. civilClaim r \<longrightarrow> unlimitedCare r"
  shows "unlimitedCare ruler"
  by (rule a_claim_to_civil_rule_would_imply_unlimited_familial_authority_only_if_distinct_domains_were_collapsed[where civilClaim=civilClaim and unlimitedParentalPower=unlimitedCare and ruler=ruler, OF assms(1,2)])

lemma the_scope_of_civil_jurisdiction_does_not_displace_the_natural_rights_that_govern_parental_care:
  fixes ruler :: "'r"
    and civilAuthority mayOverride subjectToRight :: "'r \<Rightarrow> bool"
  assumes "civilAuthority ruler"
    "subjectToRight ruler"
    "\<forall> r. subjectToRight r \<longrightarrow> \<not> mayOverride r"
  shows "\<not> (\<forall> r. civilAuthority r \<longrightarrow> mayOverride r)"
  by (rule civil_authority_does_not_supersede_the_natural_order_of_parental_care[where civilAuthority=civilAuthority and mayOverrideNaturalCare=mayOverride and subjectToNaturalRight=subjectToRight and ruler=ruler, OF assms(1-3)])

lemma a_childs_dependence_on_the_creator_gives_a_human_outsider_authority_only_if_a_further_delegation_is_assumed:
  fixes child :: "'p"
    and dependsOnGod outsiderAuthorized :: "'p \<Rightarrow> bool"
  assumes "dependsOnGod child"
    "\<forall> p. dependsOnGod p \<longrightarrow> outsiderAuthorized p"
  shows "outsiderAuthorized child"
  by (rule a_childs_dependence_on_god_does_not_by_itself_identify_the_person_authorized_to_act[where dependsOnGod=dependsOnGod and outsiderAuthorized=outsiderAuthorized and child=child, OF assms(1,2)])

lemma before_a_child_exercises_independent_reason_aquinas_places_religious_direction_with_the_parents:
  fixes child :: "'p"
    and beforeReason entrusted requiresDirection :: "'p \<Rightarrow> bool"
  assumes "beforeReason child"
    "\<forall> p. beforeReason p \<longrightarrow> entrusted p"
    "\<forall> p. entrusted p \<longrightarrow> requiresDirection p"
  shows "requiresDirection child"
  by (rule before_independent_reason_a_childs_religious_care_is_mediated_by_the_parents[where beforeReason=beforeReason and entrustedToParents=entrusted and requiresParentalDirection=requiresDirection and child=child, OF assms(1-3)])

lemma toledos_prospective_prohibition_excludes_compelling_a_person_to_enter_faith_in_the_case_it_addresses:
  fixes proposed :: "'a"
    and forcedBeginning permissible :: "'a \<Rightarrow> bool"
  assumes "forcedBeginning proposed"
    "\<forall> a. forcedBeginning a \<longrightarrow> \<not> permissible a"
  shows "\<not> permissible proposed"
  using assms by blast

lemma a_child_without_independent_choice_cannot_be_baptized_lawfully_against_the_parents_will_under_aquinass_natural_care_principle:
  fixes child :: "'p"
    and entrusted parentWills baptismInOrder :: "'p \<Rightarrow> bool"
  assumes "entrusted child"
    "\<not> parentWills child"
    "\<forall> p. entrusted p \<longrightarrow> baptismInOrder p \<longrightarrow> parentWills p"
  shows "\<not> baptismInOrder child"
  by (rule parental_care_constrains_baptism_before_the_use_of_reason[where entrusted=entrusted and parentWills=parentWills and baptismInOrder=baptismInOrder and child=child, OF assms(1-3)])

lemma the_superiority_of_christs_gift_in_romans_five_does_not_alone_establish_the_availability_of_a_humanly_administered_rite:
  fixes child :: "'p"
    and withinDivineGift withinHumanRite :: "'p \<Rightarrow> bool"
  assumes "withinDivineGift child"
    "\<forall> p. withinDivineGift p \<longrightarrow> withinHumanRite p"
  shows "withinHumanRite child"
  using assms by blast

lemma the_restriction_on_human_ministry_is_compatible_with_the_divine_gift_of_sanctification_before_birth:
  fixes prophet :: "'p"
    and born baptized sanctified :: "'p \<Rightarrow> bool"
  assumes "\<not> born prophet"
    "sanctified prophet"
    "\<forall> p. baptized p \<longrightarrow> born p"
  shows "sanctified prophet \<and> \<not> baptized prophet"
  by (rule exceptional_prenatal_sanctification_does_not_establish_prenatal_baptism[where prophet=prophet and born=born and baptized=baptized and sanctified=sanctified, OF assms(1-3)])

lemma the_mothers_washing_would_count_for_the_child_if_the_recipient_were_the_same_subject:
  fixes mother child :: "'p"
    and connected :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and washed :: "'p \<Rightarrow> bool"
  assumes "connected child mother"
    "washed mother"
    "\<forall> x y. connected x y \<longrightarrow> washed y \<longrightarrow> washed x"
  shows "washed child"
  using assms by blast

lemma bodily_connection_between_mother_and_child_is_distinguished_from_being_one_subject_of_sacramental_reception:
  fixes mother child :: "'p"
    and washed :: "'p \<Rightarrow> bool"
  assumes "washed mother"
    "\<not> washed child"
  shows "\<not> (\<forall> x y. washed x \<longrightarrow> washed y)"
  by (rule the_washing_of_one_body_does_not_automatically_count_as_washing_another[where mother=mother and child=child and washed=washed, OF assms(1,2)])

lemma ranking_two_losses_would_license_a_wrongful_means_only_with_an_unrestricted_rule_of_permission:
  fixes proposed :: "'a"
    and seeksGreaterGood permissible :: "'a \<Rightarrow> bool"
  assumes "seeksGreaterGood proposed"
    "\<forall> a. seeksGreaterGood a \<longrightarrow> permissible a"
  shows "permissible proposed"
  using assms by blast

lemma the_end_sought_does_not_make_the_intentional_killing_of_the_mother_permissible_in_aquinass_argument:
  fixes proposed :: "'a"
    and killsMotherForThatEnd permissible :: "'a \<Rightarrow> bool"
  assumes "killsMotherForThatEnd proposed"
    "\<forall> a. killsMotherForThatEnd a \<longrightarrow> \<not> permissible a"
  shows "\<not> permissible proposed"
  using assms by blast

lemma the_reference_to_tamars_children_raises_a_question_of_what_a_partial_appearance_establishes_about_the_person:
  fixes first :: "'p"
    and earlierAppearance firstFullyBorn :: "'p \<Rightarrow> bool"
  assumes "earlierAppearance first \<and> \<not> firstFullyBorn first"
  shows "\<not> (\<forall> p. earlierAppearance p \<longrightarrow> firstFullyBorn p)"
  using assms by blast

lemma uncertainty_about_the_extent_of_reception_calls_for_a_conditional_judgment_instead_of_an_assertion_of_repetition:
  fixes previouslyBaptized giveNow :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. giveNow p \<longleftrightarrow> \<not> previouslyBaptized p"
  shows "(\<forall> p. previouslyBaptized p \<longrightarrow> \<not> giveNow p) \<and> (\<forall> p. \<not> previouslyBaptized p \<longrightarrow> giveNow p)"
  by (rule the_two_branches_of_the_conditional_form_avoid_repetition_whatever_the_truth_of_the_uncertain_history[where previouslyBaptized=previouslyBaptized and giveNow=giveNow, OF assms(1)])

lemma augustines_order_of_birth_and_rebirth_excludes_identifying_every_divine_sanctification_with_the_ministered_rite:
  fixes child :: "'p"
    and born sacramentallyReborn :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. sacramentallyReborn p \<longrightarrow> born p"
    "\<not> born child"
  shows "\<not> sacramentallyReborn child"
  using assms by blast

lemma requiring_a_current_exercise_of_intention_in_every_case_would_exclude_anyone_currently_unable_to_exercise_it:
  fixes person :: "'p"
    and currentlyIntends mayReceive :: "'p \<Rightarrow> bool"
  assumes "\<not> currentlyIntends person"
    "\<forall> p. mayReceive p \<longrightarrow> currentlyIntends p"
  shows "\<not> mayReceive person"
  using assms by blast

lemma a_prior_expressed_will_can_supply_evidence_in_a_later_period_when_personal_choice_cannot_be_exercised:
  fixes person :: "'p"
    and priorIntention presentlyAble evidenceOfConsent :: "'p \<Rightarrow> bool"
  assumes "priorIntention person"
    "\<not> presentlyAble person"
    "\<forall> p. priorIntention p \<longrightarrow> evidenceOfConsent p"
  shows "evidenceOfConsent person \<and> \<not> presentlyAble person"
  by (rule a_previously_expressed_will_can_be_relevant_during_later_incapacity[where person=person and priorIntention=priorIntention and presentlyAble=presentlyAble and evidenceOfConsent=evidenceOfConsent, OF assms(1-3)])

lemma from_the_absence_of_present_reason_to_the_absence_of_rational_nature_the_objection_requires_an_identification_of_capacity_and_exercise:
  fixes person :: "'p"
    and exercisesReason rationalSubject :: "'p \<Rightarrow> bool"
  assumes "\<not> exercisesReason person"
    "\<forall> p. rationalSubject p \<longrightarrow> exercisesReason p"
  shows "\<not> rationalSubject person"
  using assms by blast

lemma the_impeding_of_an_operation_leaves_open_the_continued_possession_of_a_rational_nature:
  fixes person :: "'p"
    and rationalSubject exercisesReason :: "'p \<Rightarrow> bool"
  assumes "rationalSubject person \<and> \<not> exercisesReason person"
  shows "\<not> (\<forall> p. rationalSubject p \<longrightarrow> exercisesReason p)"
  using assms by blast

lemma the_sleeping_persons_case_would_exclude_every_person_with_greater_impairment_only_if_a_single_ranking_determined_the_rule:
  fixes sleeping impaired :: "'c"
    and moreImpeded :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
    and allowed :: "'c \<Rightarrow> bool"
  assumes "moreImpeded impaired sleeping"
    "\<not> allowed sleeping"
    "\<forall> x y. moreImpeded x y \<longrightarrow> allowed x \<longrightarrow> allowed y"
  shows "\<not> allowed impaired"
  using assms by blast

lemma the_prior_request_and_the_exceptional_circumstances_are_separate_conditions_in_aquinass_comparison_with_sleep:
  fixes person :: "'p"
    and earlierRequest urgent eligibleInSleep :: "'p \<Rightarrow> bool"
  assumes "earlierRequest person"
    "urgent person"
    "\<forall> p. earlierRequest p \<longrightarrow> urgent p \<longrightarrow> eligibleInSleep p"
  shows "eligibleInSleep person"
  using assms by blast

lemma augustines_report_about_his_friend_supplies_a_counterexample_to_a_requirement_of_awareness_at_the_instant_of_reception:
  fixes friend :: "'p"
    and receivedEffect awareAtTime :: "'p \<Rightarrow> bool"
  assumes "receivedEffect friend \<and> \<not> awareAtTime friend"
  shows "\<not> (\<forall> p. receivedEffect p \<longrightarrow> awareAtTime p)"
  using assms by blast

end
