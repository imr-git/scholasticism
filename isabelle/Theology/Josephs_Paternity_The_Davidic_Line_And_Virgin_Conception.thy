theory Josephs_Paternity_The_Davidic_Line_And_Virgin_Conception
  imports Aquinas_TertiaMotherAndAnnunciation
begin

lemma lukes_use_of_father_excludes_virgin_conception_only_on_a_restricted_sense_of_paternity:
  fixes calledFather begot :: "'p \<Rightarrow> bool"
    and joseph :: "'p"
    and virginal :: "bool"
  assumes "calledFather joseph"
    "\<forall> p. calledFather p \<longrightarrow> begot p"
    "begot joseph \<longrightarrow> \<not> virginal"
  shows "\<not> virginal"
  using assms by blast

lemma an_adoptive_father_already_refutes_the_restriction_of_all_paternity_to_begetting:
  fixes calledFather begot adopts marriedToMother :: "'p \<Rightarrow> bool"
    and adoptive joseph :: "'p"
  assumes "adopts adoptive \<and> \<not> begot adoptive"
    "\<forall> p. adopts p \<longrightarrow> calledFather p"
    "marriedToMother joseph"
    "\<forall> p. marriedToMother p \<longrightarrow> calledFather p"
  shows "calledFather joseph \<and> \<not> (\<forall> p. calledFather p \<longrightarrow> begot p)"
  using assms by blast

lemma the_objection_to_matthews_genealogy_requires_joseph_to_be_the_only_possible_conduit_of_descent:
  fixes davidic paternalRoute :: "'p \<Rightarrow> bool"
    and jesus :: "'p"
    and validByJoseph :: "bool"
  assumes "validByJoseph"
    "validByJoseph \<longrightarrow> paternalRoute jesus"
    "\<forall> p. paternalRoute p \<longrightarrow> davidic p"
  shows "paternalRoute jesus \<and> davidic jesus"
  using assms by blast

lemma a_davidic_mother_can_transmit_descent_to_her_child_without_a_second_descent_through_joseph:
  fixes davidic listed :: "'p \<Rightarrow> bool"
    and mother :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and mary joseph jesus :: "'p"
  assumes "davidic mary \<and> davidic joseph"
    "listed joseph"
    "mother mary jesus"
    "\<forall> p c. davidic p \<longrightarrow> mother p c \<longrightarrow> davidic c"
  shows "(listed joseph \<and> davidic joseph) \<and> davidic jesus"
  using assms by blast

lemma pauls_word_woman_implies_prior_relations_only_if_its_customary_narrow_sense_governs_the_verse:
  fixes calledWoman hasKnownMan virgin :: "'p \<Rightarrow> bool"
    and mary :: "'p"
  assumes "calledWoman mary"
    "\<forall> p. calledWoman p \<longrightarrow> hasKnownMan p"
    "\<forall> p. hasKnownMan p \<longrightarrow> \<not> virgin p"
  shows "\<not> virgin mary"
  using assms by blast

lemma the_glosss_example_of_eve_refutes_the_rule_that_the_biblical_word_woman_requires_prior_relations:
  fixes calledWoman female hasKnownMan :: "'p \<Rightarrow> bool"
    and eve mary :: "'p"
  assumes "female eve \<and> \<not> hasKnownMan eve"
    "\<forall> p. female p \<longrightarrow> calledWoman p"
    "female mary"
  shows "calledWoman mary \<and> \<not> (\<forall> p. calledWoman p \<longrightarrow> hasKnownMan p)"
  using assms by blast

lemma taking_the_species_of_a_child_to_specify_its_only_mode_of_origin_identifies_the_two_modes:
  fixes kind :: "'p \<Rightarrow> 's"
    and mode :: "'p \<Rightarrow> 'm"
    and ordinary jesus :: "'p"
  assumes "kind jesus = kind ordinary"
    "\<forall> x y. kind x = kind y \<longrightarrow> mode x = mode y"
  shows "mode jesus = mode ordinary"
  using assms by blast

lemma adam_supplies_an_internal_counterexample_to_extending_one_natural_mode_of_origin_to_every_human:
  fixes kind :: "'p \<Rightarrow> 's"
    and mode :: "'p \<Rightarrow> 'm"
    and earth ordinary :: "'m"
    and adam other :: "'p"
  assumes "kind adam = kind other"
    "mode adam = earth \<and> mode other = ordinary"
    "earth \<noteq> ordinary"
  shows "\<not> (\<forall> x y. kind x = kind y \<longrightarrow> mode x = mode y)"
  using assms by metis

lemma treating_the_usual_agent_as_indispensable_persisting_matter_changes_the_claim_about_human_form:
  fixes human adequate bothContributions :: "'b \<Rightarrow> bool"
    and body :: "'b"
  assumes "human body"
    "\<forall> b. human b \<longrightarrow> adequate b"
    "\<forall> b. adequate b \<longrightarrow> bothContributions b"
  shows "bothContributions body"
  using assms by blast

lemma the_absence_of_a_customary_agent_does_not_establish_the_absence_of_what_a_form_requires:
  fixes supplied adequateNaturally transformable acceptedMatter :: "'m \<Rightarrow> bool"
    and maternal :: "'m"
  assumes "supplied maternal \<and> \<not> adequateNaturally maternal"
    "\<forall> m. supplied m \<longrightarrow> transformable m"
    "\<forall> m. transformable m \<longrightarrow> acceptedMatter m"
  shows "acceptedMatter maternal \<and> \<not> (\<forall> m. acceptedMatter m \<longrightarrow> adequateNaturally m)"
  using assms by blast

lemma isaiahs_prediction_supports_the_confession_once_the_referent_and_fulfillment_are_specified:
  fixes foretold conceivedAsVirgin :: "'p \<Rightarrow> bool"
    and subject mary :: "'p"
  assumes "foretold subject"
    "subject = mary"
    "\<forall> p. foretold p \<longrightarrow> conceivedAsVirgin p"
  shows "conceivedAsVirgin mary"
  using assms by auto

end
