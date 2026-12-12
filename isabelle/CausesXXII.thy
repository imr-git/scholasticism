theory CausesXXII
  imports Main
begin

text \<open>DM XXII.1, paragraphs 7–11, 17–19. An effect’s first coming into existence needs the source
    that immediately sustains its existence. God must therefore act in the original production as
    well as in its continuation. The created agent can really produce the effect while God
    directly exercises divine power in that same production.\<close>
lemma dm_22_01_immediate_concurrence:
    fixes producedByCreature :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and immediatelyDependsForBeing dependsInProductionOnFirst divinePowerActsDirectlyOn godPersonallyActsDirectlyOn :: "'a \<Rightarrow> bool"
      and a e :: "'a"
    assumes premise_production: "producedByCreature e a"
      and premise_dependence: "producedByCreature e a \<longrightarrow> immediatelyDependsForBeing e"
      and premise_origin: "immediatelyDependsForBeing e \<longrightarrow> dependsInProductionOnFirst e"
      and premise_immediacy: "dependsInProductionOnFirst e \<longrightarrow> divinePowerActsDirectlyOn e \<and> godPersonallyActsDirectlyOn e"
    shows "producedByCreature e a \<and> divinePowerActsDirectlyOn e \<and> godPersonallyActsDirectlyOn e"
  using assms by blast

text \<open>DM XXII.2, paragraphs 15–19, 32. On the side of the effect, God’s cooperation consists in the
    action through which it depends on God. Introducing a newly imparted power before each action
    would require an account of where that extra power came from. God can determine which
    contribution to make while leaving the creature’s own power intact.\<close>
lemma dm_22_02_concurrence_as_action:
    fixes jointProduction possibleWithoutNewlyImpartedPower requiresNewlyImpartedPower :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and dependsOnGodsAction concurrenceInAction godDeterminesParticularContribution :: "'a \<Rightarrow> bool"
      and a e :: "'a"
    assumes premise_joint: "jointProduction a e"
      and premise_dependence: "jointProduction a e \<longrightarrow> dependsOnGodsAction e"
      and premise_exercise: "dependsOnGodsAction e \<longrightarrow> concurrenceInAction e"
      and premise_specification: "godDeterminesParticularContribution e"
      and premise_sufficient: "jointProduction a e \<and> godDeterminesParticularContribution e \<longrightarrow> possibleWithoutNewlyImpartedPower a e"
      and premise_necessity: "requiresNewlyImpartedPower a e \<longrightarrow> \<not> possibleWithoutNewlyImpartedPower a e"
    shows "concurrenceInAction e \<and> \<not> requiresNewlyImpartedPower a e"
  using assms by blast

text \<open>DM XXII.3, paragraphs 2–5, 11–12. The same action can proceed from God as first cause and
    from the creature as secondary cause. When the action affects another thing, that thing
    receives it. When it stays within the agent, the agent receives it. A second action linking
    God to the creature’s action would add an unnecessary step.\<close>
lemma dm_22_03_one_joint_action:
    fixes fromAgent actsOnAnotherRecipient receivedIn takesPlaceWithinAgent :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and jointAction :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
      and act first second patient :: "'a"
    assumes premise_origins: "fromAgent act first \<and> fromAgent act second"
      and premise_joint: "fromAgent act first \<and> fromAgent act second \<longrightarrow> jointAction act first second"
      and premise_transitive: "actsOnAnotherRecipient act patient \<longrightarrow> receivedIn act patient"
      and premise_immanent: "takesPlaceWithinAgent act second \<longrightarrow> receivedIn act second"
    shows "jointAction act first second \<and> (actsOnAnotherRecipient act patient \<longrightarrow> receivedIn act patient) \<and> (takesPlaceWithinAgent act second \<longrightarrow> receivedIn act second)"
  using assms by blast

text \<open>DM XXII.4, paragraphs 3–8, 14–21. For a free agent, God can offer enough cooperation for
    either of two acts, conditional on the agent’s choice. For a natural agent whose conditions
    for a determinate action are all present, the ordinary offer concerns that one act. An offer
    that suffices for a free choice therefore leaves open whether that choice occurs.\<close>
lemma dm_22_04_offer_of_concurrence:
    fixes sufficientCooperationOffered actualJointAct chooses :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and w a b :: "'a"
    assumes premise_free_offer: "sufficientCooperationOffered w a \<and> sufficientCooperationOffered w b"
      and premise_efficacy: "\<forall> x. actualJointAct w x \<longleftrightarrow> sufficientCooperationOffered w x \<and> chooses w x"
      and premise_election: "chooses w a \<and> \<not> chooses w b"
    shows "actualJointAct w a \<and> sufficientCooperationOffered w b \<and> \<not> actualJointAct w b"
  using assms by blast

text \<open>DM XXII.4, paragraphs 3–7, 14–15, 21. Hold fixed what God has freely decreed to offer here
    and now. A fully enabled natural agent receives cooperation for one particular act and
    performs it. A free agent can have sufficient cooperation available for two alternatives and
    perform only the one it chooses. Divine necessity here is conditional on the decree.\<close>
lemma dm_22_04_determinate_and_conditional_concurrence:
    fixes allConditionsForNaturalAction offers occurs chooses :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and natural free determined chosen omitted :: "'a"
    assumes premise_full_application: "allConditionsForNaturalAction natural determined \<and> offers natural determined"
      and premise_single_offer: "\<forall> x. offers natural x \<longrightarrow> x = determined"
      and premise_natural_exercise: "allConditionsForNaturalAction natural determined \<and> offers natural determined \<longrightarrow> occurs natural determined"
      and premise_no_act_without_concurrence: "\<forall> x. occurs natural x \<longrightarrow> offers natural x"
      and premise_free_offers: "offers free chosen \<and> offers free omitted"
      and premise_determination_by_will: "chooses free chosen \<and> \<not> chooses free omitted"
      and premise_free_exercise: "\<forall> x. occurs free x \<longleftrightarrow> offers free x \<and> chooses free x"
    shows "(\<forall> x. occurs natural x \<longleftrightarrow> x = determined) \<and> chosen \<noteq> omitted \<and> occurs free chosen \<and> offers free omitted \<and> \<not> occurs free omitted"
  using assms by metis

text \<open>DM XXII.5, paragraphs 10–16. Every created agent needs God’s cooperation. A particular agent
    may also need a second created agent if its own power is insufficient for a particular
    effect. That additional dependence does not establish that one creature must act directly in
    every created action.\<close>
lemma dm_22_05_dependence_on_other_agents:
    fixes lacksEnoughPowerFor actsWithout secondaryAction needsFirstCause :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and needsHelpToProduce :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
      and universalCreatedSource :: "'a \<Rightarrow> bool"
      and a e helper other :: "'a"
    assumes premise_limited: "lacksEnoughPowerFor a e"
      and premise_completion: "lacksEnoughPowerFor a e \<longrightarrow> needsHelpToProduce a helper e"
      and premise_independent_case: "actsWithout other helper"
      and premise_universality: "universalCreatedSource helper \<longrightarrow> \<not> actsWithout other helper"
      and premise_first: "secondaryAction a e \<and> (secondaryAction a e \<longrightarrow> needsFirstCause a e)"
    shows "needsFirstCause a e \<and> needsHelpToProduce a helper e \<and> \<not> universalCreatedSource helper"
  using assms by blast

end
