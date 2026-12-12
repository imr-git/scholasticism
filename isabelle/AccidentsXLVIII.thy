theory AccidentsXLVIII
  imports Main
begin

text \<open>DM XLVIII.1, paragraphs 14–20. An action is the producing of an effect by a particular
    agent. Dependence on that agent is essential to the production. A resulting quality can continue to
    exist when the agent stops acting, which distinguishes the quality from its production.\<close>
lemma dm_48_1_action_as_dependence:
  fixes actionOf flowsFrom intrinsicallyRefers independentOfSource :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and a c q :: "'a"
  assumes production_has_source: "actionOf a c \<longrightarrow> flowsFrom a c"
    and source_is_essential: "flowsFrom a c \<longrightarrow> intrinsicallyRefers a c"
    and independent_existence_test: "independentOfSource q c \<longrightarrow> \<not> intrinsicallyRefers q c"
  shows "actionOf a c \<and> independentOfSource q c \<longrightarrow> (a \<noteq> q)"
  using assms by blast

text \<open>DM XLVIII.2, paragraphs 8–19, 21–25. An agent can produce a state that remains in the agent,
    as in thinking. The resulting state and the agent’s producing it play different roles. The
    dependence involved in producing it counts as action even though nothing passes to an external
    recipient.\<close>
lemma dm_48_2_immanent_action_has_term:
  fixes remainsInAgent :: "'outcome \<Rightarrow> bool"
    and categoricalAction :: "'process \<Rightarrow> bool"
    and productionWithinAgent produces hasOutcome :: "'process \<Rightarrow> 'outcome \<Rightarrow> bool"
    and a :: "'process"
    and q :: "'outcome"
  assumes internal_outcome: "productionWithinAgent a q \<longrightarrow> produces a q \<and> remainsInAgent q"
    and production_and_result: "produces a q \<longrightarrow> hasOutcome a q \<and> categoricalAction a"
  shows "productionWithinAgent a q \<longrightarrow> hasOutcome a q \<and> categoricalAction a \<and> remainsInAgent q"
  using assms by blast

text \<open>DM XLVIII.3, paragraphs 10–11, 15–22. The identity of an individual action depends on both
    its source and its particular outcome. Its kind depends principally on the kind of outcome. Suárez
    thinks a difference of agent alone probably makes no difference in kind where the complete outcomes
    and their natural modes of production agree.\<close>
lemma dm_48_3_specification_by_terminus:
  fixes sameKindOfOutcome sameNaturalModeOfProduction sameSpecificationOfOutcome differentActionKinds
        distinctSources sameIndividualAction sameSource sameParticularOutcome :: "'action \<Rightarrow> 'action \<Rightarrow> bool"
    and a b :: "'action"
  assumes sameness_of_outcome: "sameKindOfOutcome a b \<and> sameNaturalModeOfProduction a b \<longrightarrow>
        sameSpecificationOfOutcome a b"
    and kind_depends_on_outcome: "differentActionKinds a b \<longrightarrow> \<not> sameSpecificationOfOutcome a b"
    and sources_differ: "distinctSources a b"
    and identity_requires_source: "sameIndividualAction a b \<longrightarrow> sameSource a b \<and> sameParticularOutcome a b"
    and distinct_sources: "distinctSources a b \<longrightarrow> \<not> sameSource a b"
  shows "(sameKindOfOutcome a b \<and> sameNaturalModeOfProduction a b \<longrightarrow> distinctSources a b \<and> \<not>
        differentActionKinds a b) \<and> (\<not> sameIndividualAction a b)"
  using assms by blast

text \<open>DM XLVIII.4, paragraphs 10–16. In creation, a cause can produce a subsisting thing without
    working on a prior recipient. A prior bearer is therefore no general condition on action. Where the
    outcome is a feature of an existing subject, the productive change occurs in that subject.\<close>
lemma dm_48_4_creation_without_recipient:
  fixes creation realAction requiresPriorRecipient everyActionNeedsRecipient :: "'a \<Rightarrow> bool"
    and producesFeatureInBearer dependsOnOutcome inheresIn receivedIn :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and a q t s :: "'a"
  assumes creation_without_subject: "creation a \<longrightarrow> realAction a \<and> \<not> requiresPriorRecipient a"
    and universal_recipient_test: "everyActionNeedsRecipient a \<longrightarrow> (realAction a \<longrightarrow> requiresPriorRecipient a)"
    and particular_production: "producesFeatureInBearer q t \<longrightarrow> dependsOnOutcome q t"
    and subject_of_result: "dependsOnOutcome q t \<and> inheresIn t s \<longrightarrow> receivedIn q s"
  shows "(creation a \<longrightarrow> realAction a \<and> \<not> everyActionNeedsRecipient a) \<and> (producesFeatureInBearer q t \<and>
        inheresIn t s \<longrightarrow> receivedIn q s)"
  using assms by blast

text \<open>DM XLVIII.5, paragraphs 1–4. An individual counts as acting because it exercises an active
    capacity. An effect produced in a recipient also grounds a description of that recipient as
    undergoing a change. Creation supplies a case in which agency requires neither a pre-existing
    recipient nor motion in matter.\<close>
lemma dm_48_5_denominating_the_agent:
  fixes individualAgent :: "'bearer \<Rightarrow> bool"
    and derivedFromAgent creation action presupposesMatter allActionNeedsMatter :: "'process \<Rightarrow> bool"
    and producesThrough :: "'process \<Rightarrow> 'bearer \<Rightarrow> bool"
    and exercisesPower :: "'bearer \<Rightarrow> 'process \<Rightarrow> bool"
    and beingProducedIn receivedInBearer bearerUndergoesChange :: "'process \<Rightarrow> 'bearer \<Rightarrow> bool"
    and a :: "'process"
    and s p :: "'bearer"
  assumes productive_role: "producesThrough a s \<longrightarrow> exercisesPower s a"
    and agent_of_exercise: "exercisesPower s a \<longrightarrow> individualAgent s"
    and received_production: "beingProducedIn a p \<longrightarrow> derivedFromAgent a \<and> receivedInBearer a p"
    and passive_description: "derivedFromAgent a \<and> receivedInBearer a p \<longrightarrow> bearerUndergoesChange a p"
    and creation_without_matter: "creation a \<longrightarrow> action a \<and> \<not> presupposesMatter a"
    and matter_requirement: "allActionNeedsMatter a \<longrightarrow> (action a \<longrightarrow> presupposesMatter a)"
  shows "(producesThrough a s \<longrightarrow> individualAgent s) \<and> (beingProducedIn a p \<longrightarrow> bearerUndergoesChange a p) \<and>
        (creation a \<longrightarrow> \<not> allActionNeedsMatter a)"
  using assms by blast

text \<open>DM XLVIII.6, paragraphs 2–10. Bringing a substance into existence from a prior subject
    counts as generation. Bringing one into existence without such a subject counts as creation.
    Producing a feature can take place within the agent or in another subject. Suárez thinks the common
    description of all these cases as action is plausibly analogical.\<close>
lemma dm_48_6_classes_of_production:
  fixes production productionOfSubstance productionOfFeature creation generation withinAgent inAnotherBearer
        :: "'production \<Rightarrow> bool"
    and a :: "'production"
  assumes two_sorts_of_outcome: "production a \<longrightarrow> productionOfSubstance a \<or> productionOfFeature a"
    and production_of_substance: "productionOfSubstance a \<longrightarrow> creation a \<or> generation a"
    and production_of_feature: "productionOfFeature a \<longrightarrow> withinAgent a \<or> inAnotherBearer a"
  shows "production a \<longrightarrow> (creation a \<or> generation a) \<or> withinAgent a \<or> inAnotherBearer a"
  using assms by blast

end
