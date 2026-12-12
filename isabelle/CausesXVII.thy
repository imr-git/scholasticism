theory CausesXVII
  imports Main
begin

text \<open>DM XVII.1, paragraphs 1–6. An efficient cause is a source whose action brings about an
    effect. A subject that merely receives a change and a goal that explains why an agent acts
    have different roles. A subordinate agent can genuinely produce an effect, and production
    need not involve movement from place to place.\<close>
lemma dm_17_01_efficient_origin:
    fixes activeSourceOfEffect actionPerformedBy produces efficientCause :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and agent subject effect :: "'a"
    assumes premise_origin: "activeSourceOfEffect agent effect"
      and premise_action: "\<forall> x. activeSourceOfEffect x effect \<longleftrightarrow> (\<exists> a. actionPerformedBy a x \<and> produces a effect)"
      and premise_efficiency: "\<forall> x. efficientCause x effect \<longleftrightarrow> (\<exists> a. actionPerformedBy a x \<and> produces a effect)"
      and premise_receptivity: "\<not> activeSourceOfEffect subject effect"
    shows "efficientCause agent effect \<and> \<not> efficientCause subject effect"
  using assms by blast

text \<open>DM XVII.2, paragraphs 2–7, 11, 15–21. An instrument can contribute directly to the very
    effect its user produces. The distinction turns on whether the effect falls within the
    agent’s own power or requires a higher agent to enable it to act beyond that power.
    Dependence on God therefore leaves room for created agents to act as principal causes.\<close>
lemma dm_17_02_principal_and_instrumental:
    fixes principalAgent reallyProduces proportionatePower strictInstrument :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and subordinateToFirst :: "'a \<Rightarrow> bool"
      and a e :: "'a"
    assumes premise_principal: "principalAgent a e \<longleftrightarrow> reallyProduces a e \<and> proportionatePower a e"
      and premise_instrument: "strictInstrument a e \<longrightarrow> \<not> proportionatePower a e"
      and premise_secondary: "subordinateToFirst a \<and> reallyProduces a e \<and> proportionatePower a e"
    shows "subordinateToFirst a \<and> principalAgent a e \<and> \<not> strictInstrument a e"
  using assms by blast

text \<open>DM XVII.2, paragraphs 2–6, 17–22. A cause is secondary if it depends on a prior agent. A
    living thing that produces offspring of its own kind can still act by its own adequate power.
    Suárez calls it a principal cause in producing this effect, and a univocal cause because
    producer and product share a kind. These classifications answer different questions.\<close>
lemma dm_17_02_orders_of_secondary_agency:
    fixes dependsOnPriorAgent secondaryAgent :: "'a \<Rightarrow> bool"
      and producesSomethingOfItsOwnKind proportionatePower sameKindProducerOf principalAgentFor :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and a e :: "'a"
    assumes premise_dependence: "dependsOnPriorAgent a"
      and premise_secondary: "dependsOnPriorAgent a \<longrightarrow> secondaryAgent a"
      and premise_production: "producesSomethingOfItsOwnKind a e \<and> proportionatePower a e"
      and premise_univocality: "producesSomethingOfItsOwnKind a e \<longrightarrow> sameKindProducerOf a e"
      and premise_power: "producesSomethingOfItsOwnKind a e \<and> proportionatePower a e \<longrightarrow> principalAgentFor a e"
    shows "secondaryAgent a \<and> sameKindProducerOf a e \<and> principalAgentFor a e"
  using assms by blast

end
