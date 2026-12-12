theory Kinds_Of_Departure_Disputed
  imports Choice_And_Correction_Disputed Faith_Apostasy
begin

lemma a_departure_present_in_every_mortal_fault_cannot_be_identified_with_loss_of_faith_in_every_case:
  fixes sinful generalDeparture lossOfFaith :: "'a \<Rightarrow> bool"
    and fault :: "'a"
  assumes "sinful fault"
    "\<forall> a. sinful a \<longrightarrow> generalDeparture a"
    "\<not> lossOfFaith fault"
  shows "\<not> (\<forall> a. generalDeparture a \<longrightarrow> lossOfFaith a)"
  using assms by blast

lemma outward_signs_in_proverbs_raise_a_question_about_the_subject_of_departure:
  fixes manifestsOutwardly isIntellectualAct :: "'a \<Rightarrow> bool"
    and gesture :: "'a"
  assumes "manifestsOutwardly gesture"
    "\<not> isIntellectualAct gesture"
  shows "\<exists> a. manifestsOutwardly a \<and> \<not> isIntellectualAct a"
  using assms by blast

lemma if_every_relation_to_unbelief_were_a_kind_of_unbelief_then_a_circumstantial_relation_would_be_excluded:
  fixes relatesToUnbelief namesSpecificKind :: "'a \<Rightarrow> bool"
    and apostasy :: "'a"
  assumes "\<not> namesSpecificKind apostasy"
    "\<forall> a. relatesToUnbelief a \<longrightarrow> namesSpecificKind a"
  shows "\<not> relatesToUnbelief apostasy"
  using assms by blast

lemma john_connects_the_departure_of_disciples_with_preceding_unbelief:
  fixes formerlyDisciple departs lacksBelief :: "'p \<Rightarrow> bool"
    and follower :: "'p"
  assumes "formerlyDisciple follower"
    "departs follower"
    "lacksBelief follower"
  shows "\<exists> p. formerlyDisciple p \<and> departs p \<and> lacksBelief p"
  using assms by blast

lemma turning_ones_will_from_a_command_can_occur_while_belief_is_retained:
  fixes turnsFromCommand retainsBelief :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "turnsFromCommand person"
    "retainsBelief person"
  shows "\<not> (\<forall> p. turnsFromCommand p \<longrightarrow> \<not> retainsBelief p)"
  using assms by blast

lemma a_sign_of_withdrawal_can_be_called_by_the_name_of_what_it_signifies:
  fixes signifies :: "'s \<Rightarrow> 'a \<Rightarrow> bool"
    and innerDeparture :: "'a \<Rightarrow> bool"
    and calledSignOfDeparture :: "'s \<Rightarrow> bool"
    and sign :: "'s"
    and act :: "'a"
  assumes "signifies sign act"
    "innerDeparture act"
    "\<forall> s a. signifies s a \<longrightarrow> innerDeparture a \<longrightarrow> calledSignOfDeparture s"
  shows "calledSignOfDeparture sign"
  using assms by blast

lemma a_path_of_departure_can_end_in_a_state_without_determining_an_additional_species_of_that_state:
  fixes endsIn :: "'p \<Rightarrow> 's"
    and onceProfessed :: "'p \<Rightarrow> bool"
    and former newcomer :: "'p"
  assumes "endsIn former = endsIn newcomer"
    "onceProfessed former \<and> \<not> onceProfessed newcomer"
  shows "\<not> (\<forall> p q. endsIn p = endsIn q \<longrightarrow> (onceProfessed p \<longleftrightarrow> onceProfessed q))"
  using assms by blast

lemma the_case_of_julians_soldiers_supplies_a_report_of_civic_obedience_despite_religious_departure:
  fixes departedFromFaith receivedCivicObedience :: "'p \<Rightarrow> bool"
    and julian :: "'p"
  assumes "departedFromFaith julian"
    "receivedCivicObedience julian"
  shows "\<not> (\<forall> p. departedFromFaith p \<longrightarrow> \<not> receivedCivicObedience p)"
  using assms by blast

lemma service_to_a_ruler_outside_ones_faith_is_attested_in_the_biblical_examples:
  fixes sharesConfession serves :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and joseph pharaoh :: "'p"
  assumes "serves joseph pharaoh"
    "\<not> sharesConfession joseph pharaoh"
  shows "\<exists> p q. serves p q \<and> \<not> sharesConfession p q"
  using assms by blast

lemma a_general_rule_deposing_a_ruler_for_every_fault_would_be_refuted_by_an_ordinary_fault:
  fixes hasFault retainsCivilTitle :: "'p \<Rightarrow> bool"
    and ruler :: "'p"
  assumes "hasFault ruler"
    "retainsCivilTitle ruler"
  shows "\<not> (\<forall> p. hasFault p \<longrightarrow> \<not> retainsCivilTitle p)"
  using assms by blast

lemma the_medieval_decree_cited_in_the_dispute_makes_release_from_an_oath_depend_on_a_judgment:
  fixes specifiedByDecree declaredReleased :: "'t \<Rightarrow> bool"
    and oath :: "'t"
  assumes "specifiedByDecree oath"
    "\<forall> t. specifiedByDecree t \<longrightarrow> declaredReleased t"
  shows "\<exists> t. specifiedByDecree t \<and> declaredReleased t"
  using assms by blast

lemma limited_civic_compliance_in_the_julian_example_is_distinct_from_religious_assent:
  fixes civicCommand conflictsWithFaith complies :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "civicCommand act"
    "\<not> conflictsWithFaith act"
    "complies act"
  shows "\<exists> a. civicCommand a \<and> complies a \<and> \<not> conflictsWithFaith a"
  using assms by blast

lemma the_jurisdictional_argument_cannot_start_from_an_earlier_profession_that_never_occurred:
  fixes priorProfession boundThroughFormerProfession :: "'p \<Rightarrow> bool"
    and ruler :: "'p"
  assumes "\<not> priorProfession ruler"
    "\<forall> p. boundThroughFormerProfession p \<longrightarrow> priorProfession p"
  shows "\<not> boundThroughFormerProfession ruler"
  using assms by blast

lemma the_scope_of_the_apostasy_argument_does_not_extend_by_definition_to_every_fault:
  fixes moralFault abandonsFaith :: "'a \<Rightarrow> bool"
    and particularFault :: "'a"
  assumes "moralFault particularFault"
    "\<not> abandonsFaith particularFault"
  shows "\<not> (\<forall> a. moralFault a \<longrightarrow> abandonsFaith a)"
  using assms by blast

end
