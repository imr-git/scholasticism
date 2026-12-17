theory AccidentsXLIX
  imports Main
begin

text \<open>DM XLIX.1, paragraphs 3–10. One change can be described from the side of the agent that
    brings it about and from the side of the subject that undergoes it. These are the categories
    traditionally called action and passion. Where the dependence is one, the two descriptions pick out
    the same event.\<close>
lemma dm_49_1_one_change_two_respects:
  fixes fromAgent underActiveAccount receivedBySubject underPassiveAccount :: "'change \<Rightarrow> bool"
    and dependenceFor :: "'dependence \<Rightarrow> 'change \<Rightarrow> bool"
    and action :: "'dependence"
    and change :: "'change"
    and passion :: "'dependence"
  assumes same_change: "dependenceFor action change \<and> dependenceFor passion change"
    and unique_dependence: "\<forall>u v. dependenceFor u change \<and> dependenceFor v change \<longrightarrow> (u = v)"
    and active_description: "fromAgent change \<longrightarrow> underActiveAccount change"
    and passive_description: "receivedBySubject change \<longrightarrow> underPassiveAccount change"
    and produced_and_received: "fromAgent change \<and> receivedBySubject change"
  shows "(action = passion) \<and> underActiveAccount change \<and> underPassiveAccount change"
  using assms by blast

text \<open>DM XLIX.2, paragraphs 9–15, 19–21. Change understood as the realization of a capacity in a
    subject has the same positive basis as that subject’s undergoing the change. Descriptions can still
    differ in whether they mention the agent or emphasize succession.\<close>
lemma dm_49_2_motion_as_received_change:
  fixes changeFullyConsidered realizationOfCapacityForChange changeAsUndergone motionConsideredAbstractly
        canOmitAgentInConcept undergoingFullyConsidered involvesReceptionFromAgent :: "'change \<Rightarrow> bool"
    and m :: "'change"
  assumes change_in_subject: "changeFullyConsidered m \<longleftrightarrow> realizationOfCapacityForChange m"
    and reception_in_subject: "changeAsUndergone m \<longleftrightarrow> realizationOfCapacityForChange m"
    and abstract_description: "motionConsideredAbstractly m \<longrightarrow> canOmitAgentInConcept m"
    and full_description: "undergoingFullyConsidered m \<longrightarrow> involvesReceptionFromAgent m"
  shows "(changeFullyConsidered m \<longleftrightarrow> changeAsUndergone m) \<and> ((motionConsideredAbstractly m \<longrightarrow>
        canOmitAgentInConcept m) \<and> (undergoingFullyConsidered m \<longrightarrow> involvesReceptionFromAgent m))"
  using assms by blast

text \<open>DM XLIX.3, paragraphs 4–12. Undergoing a productive change requires that production actually
    be received in a subject. A resulting feature can sometimes persist apart from its former bearer.
    The original event of undergoing change ends when actual reception ends.\<close>
lemma dm_49_3_passion_requires_actual_inherence:
  fixes passion receivedProduction actuallyInheres mereAptitude :: "'candidate \<Rightarrow> bool"
    and p :: "'candidate"
  assumes undergone_production: "passion p \<longrightarrow> receivedProduction p"
    and actual_reception: "receivedProduction p \<longrightarrow> actuallyInheres p"
    and unexercised_capacity: "mereAptitude p \<longrightarrow> \<not> actuallyInheres p"
  shows "mereAptitude p \<longrightarrow> \<not> passion p"
  using assms by blast

text \<open>DM XLIX.4, paragraphs 2–12. Both instantaneous and extended changes can be undergone. A
    difference in speed due solely to the agent leaves the kind of change open. When the outcomes
    themselves require different modes of production, that intrinsic difference can distinguish kinds.\<close>
lemma dm_49_4_succession_and_species:
  fixes onlyAgentDeterminesRate sameKindOfOutcome differentKindDueToRate intrinsicallyDifferentOutcomes
        differentKinds :: "'change \<Rightarrow> 'change \<Rightarrow> bool"
    and a b :: "'change"
  assumes variation_due_to_agent: "onlyAgentDeterminesRate a b \<longrightarrow> sameKindOfOutcome a b"
    and common_outcome: "sameKindOfOutcome a b \<longrightarrow> \<not> differentKindDueToRate a b"
    and intrinsic_difference: "intrinsicallyDifferentOutcomes a b \<longrightarrow> differentKinds a b"
  shows "(onlyAgentDeterminesRate a b \<longrightarrow> \<not> differentKindDueToRate a b) \<and> (intrinsicallyDifferentOutcomes a b \<longrightarrow>
        differentKinds a b)"
  using assms by blast

end
