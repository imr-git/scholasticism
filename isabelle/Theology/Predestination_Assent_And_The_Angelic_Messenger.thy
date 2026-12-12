theory Predestination_Assent_And_The_Angelic_Messenger
  imports Nature_Of_Prophecy Betrothal_Mutual_Consent_And_The_Education_Of_The_Child
begin

lemma excluding_human_causation_excludes_a_request_for_assent_only_if_assent_is_the_cause_of_fulfillment:
  fixes consents causes :: "'e \<Rightarrow> bool"
    and choice :: "'e"
  assumes "\<not> causes choice"
    "\<forall> e. consents e \<longrightarrow> causes e"
  shows "\<not> consents choice"
  using assms by blast

lemma a_consenting_will_can_take_part_in_a_predestined_event_without_being_its_causing_principle:
  fixes responds assents determines :: "'e \<Rightarrow> bool"
    and fiat :: "'e"
  assumes "responds fiat"
    "\<forall> e. responds e \<longrightarrow> assents e"
    "\<not> determines fiat"
  shows "(assents fiat \<and> \<not> determines fiat) \<and> \<not> (\<forall> e. assents e \<longrightarrow> determines e)"
  using assms by blast

lemma antecedent_faith_in_the_incarnation_makes_instruction_redundant_only_for_the_identical_proposition:
  fixes known needsInstruction :: "'p \<Rightarrow> bool"
    and incarnation announcement :: "'p"
  assumes "known incarnation"
    "\<forall> p. known p \<longrightarrow> \<not> needsInstruction p"
    "incarnation = announcement"
  shows "\<not> needsInstruction announcement"
  using assms by auto

lemma one_may_believe_the_incarnation_while_still_needing_to_be_told_of_ones_own_part_in_it:
  fixes teacher disclosed known :: "'p \<Rightarrow> bool"
    and incarnation marysPart :: "'p"
  assumes "disclosed incarnation"
    "\<not> disclosed marysPart"
    "teacher marysPart"
    "\<forall> p. known p \<longleftrightarrow> disclosed p"
  shows "(known incarnation \<and> \<not> known marysPart) \<and> \<not> (\<forall> p. teacher p \<longrightarrow> known p)"
proof -
  have prior: "known incarnation \<and> \<not> (\<forall>p. teacher p \<longrightarrow> known p)" by (rule receiving_one_disclosure_does_not_give_all_the_contents_of_its_source[where knownToTeacher=teacher and disclosed=disclosed and knownFromRevelation=known and one=incarnation and another=marysPart, OF assms])
  from prior assms(2,4) show ?thesis by blast
qed

lemma pauls_analogy_of_spiritual_formation_excludes_a_personal_message_only_if_the_analogy_preserves_that_feature:
  fixes personalMessage :: "'e \<Rightarrow> bool"
    and inSoul inBody :: "'e"
  assumes "\<not> personalMessage inSoul"
    "personalMessage inBody \<longrightarrow> personalMessage inSoul"
  shows "\<not> personalMessage inBody"
  using assms by blast

lemma the_truth_received_from_preaching_and_the_certainty_of_ones_own_grace_are_different_objects:
  fixes heard believes knowsFaith knowsGrace :: "'p \<Rightarrow> bool"
    and hearer :: "'p"
  assumes "heard hearer"
    "\<forall> p. heard p \<longrightarrow> believes p"
    "\<forall> p. believes p \<longrightarrow> knowsFaith p"
    "\<not> knowsGrace hearer"
  shows "(believes hearer \<and> knowsFaith hearer) \<and> \<not> (\<forall> p. knowsFaith p \<longrightarrow> knowsGrace p)"
  using assms by blast

lemma lukes_report_of_the_words_to_mary_establishes_an_announcement_before_the_reported_birth:
  fixes earlier :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and announced :: "'t \<Rightarrow> bool"
    and greeting birth :: "'t"
  assumes "announced greeting"
    "earlier greeting birth"
  shows "\<exists> t. announced t \<and> earlier t birth"
  using assms by blast

lemma marys_election_would_imply_immediate_angelic_knowledge_only_if_dignity_determined_the_mode_of_every_revelation:
  fixes outranks immediate :: "'p \<Rightarrow> bool"
    and mary :: "'p"
  assumes "outranks mary"
    "\<forall> p. outranks p \<longrightarrow> immediate p"
  shows "immediate mary"
  using assms by blast

lemma the_dignity_of_the_one_chosen_and_the_knowledge_proper_to_the_wayfarer_order_different_things:
  fixes dignity wayfarer comprehensor canBeTaught :: "'p \<Rightarrow> bool"
    and mary christ :: "'p"
  assumes "dignity mary \<and> wayfarer mary \<and> \<not> comprehensor mary"
    "comprehensor christ"
    "\<forall> p. wayfarer p \<longrightarrow> \<not> comprehensor p \<longrightarrow> canBeTaught p"
  shows "(dignity mary \<and> canBeTaught mary) \<and> comprehensor christ"
  using assms by blast

lemma instructions_about_learning_in_the_assembly_apply_to_this_announcement_only_under_a_universal_mediation_rule:
  fixes spouseRecipient learnsThroughHusband :: "'p \<Rightarrow> bool"
    and mary :: "'p"
  assumes "spouseRecipient mary"
    "\<forall> p. spouseRecipient p \<longrightarrow> learnsThroughHusband p"
  shows "learnsThroughHusband mary"
  using assms by blast

lemma the_sequence_of_the_two_announcements_precludes_josephs_later_instruction_from_being_the_source_of_marys_earlier_one:
  fixes before :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and maryMessage conception josephMessage :: "'t"
  assumes "before maryMessage conception"
    "before conception josephMessage"
    "\<forall> x y z. before x y \<longrightarrow> before y z \<longrightarrow> before x z"
    "\<forall> x y. before x y \<longrightarrow> \<not> before y x"
  shows "before maryMessage josephMessage \<and> \<not> before josephMessage maryMessage"
  using assms by blast

lemma a_messengers_requirement_to_know_the_message_does_not_itself_demand_comprehension_of_every_reason:
  fixes knows canAnnounce :: "'p \<Rightarrow> bool"
    and mystery :: "'p"
  assumes "\<not> knows mystery"
    "\<forall> p. canAnnounce p \<longrightarrow> knows p"
  shows "\<not> canAnnounce mystery"
  using assms by blast

lemma the_announcer_can_know_what_will_occur_while_still_asking_how_the_mystery_is_accomplished:
  fixes divine disclosed known announce :: "'p \<Rightarrow> bool"
    and event manner :: "'p"
  assumes "disclosed event"
    "\<not> disclosed manner"
    "divine manner"
    "\<forall> p. known p \<longleftrightarrow> disclosed p"
    "\<forall> p. known p \<longrightarrow> announce p"
  shows "(announce event \<and> \<not> known manner) \<and> \<not> (\<forall> p. divine p \<longrightarrow> known p)"
proof -
  have prior: "known event \<and> \<not> (\<forall>p. divine p \<longrightarrow> known p)" by (rule receiving_one_disclosure_does_not_give_all_the_contents_of_its_source[where knownToTeacher=divine and disclosed=disclosed and knownFromRevelation=known and one=event and another=manner, OF assms(1-4)])
  from prior assms(2,4,5) show ?thesis by blast
qed

lemma the_gravity_of_the_message_excludes_gabriel_only_given_the_requirement_of_the_highest_order_absolutely:
  fixes suitable highest :: "'p \<Rightarrow> bool"
    and gabriel :: "'p"
  assumes "\<not> highest gabriel"
    "\<forall> p. suitable p \<longrightarrow> highest p"
  shows "\<not> suitable gabriel"
  using assms by blast

lemma standing_highest_among_archangels_does_not_entail_standing_highest_among_all_angelic_orders:
  fixes archangel :: "'p \<Rightarrow> bool"
    and atLeast :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and gabriel higher :: "'p"
  assumes "archangel gabriel"
    "\<forall> p. archangel p \<longrightarrow> atLeast gabriel p"
    "\<not> atLeast gabriel higher"
  shows "(archangel gabriel \<and> (\<forall> p. archangel p \<longrightarrow> atLeast gabriel p)) \<and> \<not> (\<forall> p. atLeast gabriel p)"
  using assms by blast

lemma lukes_identification_of_gabriel_supplies_the_messenger_in_the_report_of_divine_sending:
  fixes sentToMary sentByGod :: "'p \<Rightarrow> bool"
    and gabriel :: "'p"
  assumes "sentByGod gabriel"
    "sentToMary gabriel"
  shows "\<exists> p. sentByGod p \<and> sentToMary p"
  using assms by blast

end
