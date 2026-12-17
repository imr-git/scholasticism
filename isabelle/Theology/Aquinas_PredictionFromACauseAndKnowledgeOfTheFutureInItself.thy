theory Aquinas_PredictionFromACauseAndKnowledgeOfTheFutureInItself
  imports Aquinas_KnowledgeOfSingularsAndProvidenceForIndividuals Lombard_Angelic_Grace_And_Power_Arguments
begin

lemma human_foreknowledge_of_some_future_event_cannot_by_comparison_establish_angelic_foreknowledge_of_every_future:
  fixes sunrise freeOutcome :: "'kind"
    and human angelic :: "'kind \<Rightarrow> bool"
  assumes "human sunrise"
    "\<forall> x. human x \<longrightarrow> angelic x"
    "\<not> angelic freeOutcome"
  shows "(angelic sunrise \<and> sunrise \<noteq> freeOutcome) \<and> \<not> (\<forall> x. angelic x)"
  using assms by metis

lemma an_unalterable_substance_need_not_make_every_successive_conception_eternally_present:
  fixes time aevum eternity :: "'kind"
    and internal attendant :: "'kind \<Rightarrow> bool"
  assumes "internal time"
    "\<not> internal aevum"
    "attendant aevum"
    "\<not> attendant eternity"
  shows "(aevum \<noteq> eternity \<and> attendant aevum) \<and> \<not> (\<forall> x. x = aevum \<longrightarrow> \<not> attendant x)"
  using aevum_between_time_and_eternity[where time=time and aevum=aevum and eternity=eternity and internal=internal and attendant=attendant] assms by blast

lemma equal_applicability_of_a_universal_form_at_two_times_yields_equal_knowledge_only_if_applicability_is_sufficient_for_both_instances:
  fixes past present future :: "'kind"
    and applies knowsInstance :: "'kind \<Rightarrow> bool"
  assumes "applies past \<and> applies present \<and> applies future"
    "\<forall> t. applies t \<longrightarrow> knowsInstance t"
  shows "knowsInstance past \<and> knowsInstance present \<and> knowsInstance future"
  using assms by blast

lemma insensitivity_to_spatial_separation_implies_insensitivity_to_future_time_only_if_the_two_separations_have_the_same_relevance:
  fixes remote future :: "'kind"
    and separated known :: "'kind \<Rightarrow> bool"
    and sameConditions :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "separated remote \<and> separated future"
    "known remote"
    "\<forall> x y. separated x \<longrightarrow> separated y \<longrightarrow> sameConditions x y \<longrightarrow> known x \<longrightarrow> known y"
  shows "(sameConditions remote future \<longrightarrow> known future) \<and> (\<not> known future \<longrightarrow> \<not> sameConditions remote future)"
  using assms by blast

lemma isaiahs_challenge_excludes_a_created_claim_to_the_divine_sign_without_excluding_all_successful_predictions:
  fixes angel :: "'person"
    and divine hasSign predicts :: "'person \<Rightarrow> bool"
  assumes "\<forall> x. hasSign x \<longrightarrow> divine x"
    "\<not> divine angel"
    "predicts angel"
  shows "(predicts angel \<and> \<not> hasSign angel) \<and> \<not> (\<forall> x. predicts x \<longrightarrow> hasSign x)"
  using assms by blast

lemma a_usual_recovery_can_ground_a_prognosis_while_a_single_compatible_failure_defeats_causal_certainty:
  fixes exceptional :: "'kind"
    and fits recovers :: "'kind \<Rightarrow> bool"
    and recoveries failures :: "nat"
  assumes "failures < recoveries"
    "fits exceptional \<and> \<not> recovers exceptional"
  shows "(failures < recoveries \<and> \<not> (\<forall> c. fits c \<longrightarrow> recovers c)) \<and> (\<exists> c. fits c \<and> \<not> recovers c)"
  using assms by blast

lemma two_results_compatible_with_the_same_observed_cause_defeat_unique_prediction_of_the_contingent_outcome:
  fixes happens fails :: "'person"
    and observed :: "'person \<Rightarrow> 'kind"
    and outcome :: "'person \<Rightarrow> bool"
  assumes "observed happens = observed fails"
    "outcome happens \<and> \<not> outcome fails"
  shows "\<not> (\<exists>predicts :: 'kind \<Rightarrow> bool. (\<forall> c. predicts (observed c) \<longleftrightarrow> outcome c))"
  using assms by metis

lemma an_event_open_in_its_cause_can_be_known_as_present_to_god_without_being_naturally_certain_to_a_created_knower:
  fixes e :: "'person"
    and t :: "'kind"
    and actual eternal divineKnown :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and openCause certain knownCause determined seesPresent :: "'person \<Rightarrow> bool"
  assumes "actual e t \<and> openCause e"
    "\<forall> x s. actual x s \<longrightarrow> eternal x s"
    "\<forall> x s. eternal x s \<longrightarrow> divineKnown x s"
    "\<forall> x. certain x \<longrightarrow> (knownCause x \<and> determined x) \<or> seesPresent x"
    "\<forall> x. \<not> seesPresent x"
    "\<forall> x. openCause x \<longrightarrow> \<not> determined x"
  shows "(divineKnown e t \<and> openCause e) \<and> \<not> certain e"
  using future_contingent_known_in_its_presence[where actualAt=actual and eternallyPresent=eternal and knownAsPresent=divineKnown and contingentInCause=openCause] future_contingents_and_knowledge_by_causes[where naturalFutureCertain=certain and knowsInCause=knownCause and fixedByCause=determined and seesAsPresent=seesPresent] assms by blast

lemma an_announcement_of_ones_own_intended_deed_does_not_establish_access_to_another_individuals_undisclosed_future:
  fixes speaker :: "'person"
    and own other :: "'kind"
    and intends announces knowsPlan :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and occurs :: "'kind \<Rightarrow> bool"
    and revealed :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "intends speaker own"
    "\<forall> s x. intends s x \<longrightarrow> knowsPlan s x"
    "announces speaker own"
    "occurs own"
    "\<not> revealed speaker own"
    "\<not> knowsPlan speaker other"
  shows "(knowsPlan speaker own \<and> own \<noteq> other) \<and> \<not> (\<forall> s x. announces s x \<longrightarrow> occurs x \<longrightarrow> revealed s x)"
  using announcing_an_intended_deed_can_give_the_appearance_of_divination_without_a_disclosure_about_someone_elses_future[where speaker=speaker and planned=own and other=other and intends=intends and announces=announces and knowsPlan=knowsPlan and willOccur=occurs and revealedExternally=revealed] assms by blast

lemma successive_acts_of_a_created_spirit_can_coexist_with_a_continuing_contemplation:
  fixes earlier later :: "'kind"
    and contemplates performs :: "'kind \<Rightarrow> bool"
  assumes "contemplates earlier \<and> contemplates later"
    "\<not> performs earlier \<and> performs later"
  shows "earlier \<noteq> later \<and> \<not> (\<forall> s t. contemplates s \<longrightarrow> contemplates t \<longrightarrow> (performs s \<longleftrightarrow> performs t))"
  using assms by metis

lemma the_same_species_can_be_available_for_a_present_and_a_future_instance_while_only_the_present_instance_now_has_the_represented_nature:
  fixes present future :: "'kind"
    and applies instantiated recognizedNow :: "'kind \<Rightarrow> bool"
  assumes "applies present \<and> applies future"
    "instantiated present \<and> \<not> instantiated future"
    "\<forall> x. applies x \<longrightarrow> instantiated x \<longrightarrow> recognizedNow x"
    "\<forall> x. recognizedNow x \<longrightarrow> instantiated x"
  shows "(recognizedNow present \<and> \<not> recognizedNow future) \<and> \<not> (\<forall> x. applies x \<longrightarrow> recognizedNow x)"
  using assms by blast

lemma spatial_and_temporal_remoteness_can_differ_in_whether_the_object_presently_exists_to_be_known:
  fixes remote future :: "'kind"
    and distant existsNow :: "'kind \<Rightarrow> bool"
  assumes "distant remote \<and> distant future"
    "existsNow remote \<and> \<not> existsNow future"
  shows "(distant remote \<and> distant future) \<and> \<not> (existsNow remote \<longleftrightarrow> existsNow future) \<and> remote \<noteq> future"
  using assms by metis

end
