theory CausesXVIII
  imports Main
begin

text \<open>DM XVIII.1, paragraphs 5–9, 14–17. Suárez holds that bodies and spirits have powers through
    which they genuinely contribute to effects, even as they depend on God in acting. A body that
    generates another substance gives form to existing matter. Its real contribution therefore
    falls short of creating that substance from nothing.\<close>
lemma dm_18_01_secondary_efficiency:
    fixes introducesInto :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
      and produces presupposes createsFromNothing :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and dependsOnFirstInActing :: "'a \<Rightarrow> bool"
      and a m f :: "'a"
    assumes premise_generation: "introducesInto a f m"
      and premise_activity: "introducesInto a f m \<longrightarrow> produces a f"
      and premise_subject: "introducesInto a f m \<longrightarrow> presupposes a m"
      and premise_creation: "createsFromNothing a f \<longrightarrow> \<not> presupposes a m"
      and premise_concurrence: "dependsOnFirstInActing a"
    shows "produces a f \<and> dependsOnFirstInActing a \<and> \<not> createsFromNothing a f"
  using assms by blast

text \<open>DM XVIII.2, paragraphs 3, 15, 22–28, 40–41. A substantial form gives an agent the basic power
    to generate another substance. Active properties serve as instruments through which the agent
    produces the new form. If such an instrument acts apart from its own substantial form, a
    higher agent must supply the missing productive contribution and have the power to do so.\<close>
lemma dm_18_02_principal_form_and_instrument:
    fixes producesAsInstrument receivesPowerFromOwnForm :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and contributesHigherProductivePower :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
      and i f :: "'a"
    assumes premise_production: "producesAsInstrument i f"
      and premise_proportion: "producesAsInstrument i f \<longrightarrow> receivesPowerFromOwnForm i f \<or> (\<exists> g. contributesHigherProductivePower g i f)"
      and premise_separation: "\<not> receivesPowerFromOwnForm i f"
    shows "producesAsInstrument i f \<and> (\<exists> g. contributesHigherProductivePower g i f)"
  using assms by blast

text \<open>DM XVIII.2, paragraphs 15, 22–28. In ordinary reproduction within a species, both the
    parent’s substantial form and an active property can contribute directly to the offspring’s
    form. The first supplies the principal power and the second exercises instrumental power.
    Directness therefore does not force a choice between them.\<close>
lemma dm_18_02_joint_substantial_production:
    fixes contributesNewSubstantialForm actsBeyondItsOwnPowerAsAProperty directlyProducesAsPrincipal directlyProducesAsInstrument directlyContributesTo :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and form quality newForm :: "'a"
    assumes premise_substance: "contributesNewSubstantialForm form newForm"
      and premise_quality_rule: "actsBeyondItsOwnPowerAsAProperty quality newForm"
      and premise_principal: "contributesNewSubstantialForm form newForm \<longrightarrow> directlyProducesAsPrincipal form newForm"
      and premise_instrument: "actsBeyondItsOwnPowerAsAProperty quality newForm \<longrightarrow> directlyProducesAsInstrument quality newForm"
      and premise_common: "\<forall> x. directlyProducesAsPrincipal x newForm \<or> directlyProducesAsInstrument x newForm \<longrightarrow> directlyContributesTo x newForm"
    shows "directlyProducesAsPrincipal form newForm \<and> directlyProducesAsInstrument quality newForm \<and> directlyContributesTo form newForm \<and> directlyContributesTo quality newForm"
  using assms by blast

text \<open>DM XVIII.3, paragraphs 3, 12, 15–19. Some properties follow naturally from a substance or
    from an earlier property. When a distinct action produces a property, Suárez takes a property
    of the agent to supply its immediate power. He presents his reason for excluding a created
    substance acting alone in this second way as an inference from observed cases.\<close>
lemma dm_18_03_proper_action_and_resultance:
    fixes followsDirectlyFrom immediateSourceOf :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and producedByDistinctAction productivePowerOfAProperty :: "'a \<Rightarrow> bool"
      and a b s :: "'a"
    assumes premise_resultance: "followsDirectlyFrom a s"
      and premise_resultant_origin: "followsDirectlyFrom a s \<longrightarrow> immediateSourceOf s a"
      and premise_proper_action: "producedByDistinctAction b"
      and premise_active_power: "producedByDistinctAction b \<longrightarrow> (\<exists> p. productivePowerOfAProperty p \<and> immediateSourceOf p b)"
    shows "immediateSourceOf s a \<and> (\<exists> p. productivePowerOfAProperty p \<and> immediateSourceOf p b)"
  using assms by blast

text \<open>DM XVIII.4, paragraphs 3–8. Suárez locates the immediate power for a bodily action in a
    quality of the agent. He finds active examples among habits and dispositions, natural powers,
    and qualities such as heat. Other features can help an action occur. The shape of an edge,
    for example, can help it cut without itself supplying the active power.\<close>
lemma dm_18_04_active_qualities:
    fixes proximateActivePrinciple activeQuality habitualOrDispositional activePower qualitySuchAsHeatOrColor qualityOfShape :: "'a \<Rightarrow> bool"
      and q shape :: "'a"
    assumes premise_activity: "proximateActivePrinciple q \<longrightarrow> activeQuality q"
      and premise_classification: "activeQuality q \<longrightarrow> habitualOrDispositional q \<or> activePower q \<or> qualitySuchAsHeatOrColor q"
      and premise_agent: "proximateActivePrinciple q"
      and premise_figure: "qualityOfShape shape"
      and premise_inactive: "qualityOfShape shape \<longrightarrow> \<not> activeQuality shape"
      and premise_criterion: "proximateActivePrinciple shape \<longrightarrow> activeQuality shape"
    shows "(habitualOrDispositional q \<or> activePower q \<or> qualitySuchAsHeatOrColor q) \<and> \<not> proximateActivePrinciple shape"
  using assms by blast

text \<open>DM XVIII.5, paragraphs 2–5. Hot water can heat another body by the heat it now possesses,
    even after the fire has ceased to act. A living operation differs in a relevant respect. An
    organ or power can perform it only while the soul actively contributes.\<close>
lemma dm_18_05_accidents_acting_without_their_form:
    fixes heatsByOwnPower :: "'a \<Rightarrow> bool"
      and actsWithoutCurrentHelpFrom vitalPowerOf needsActiveCooperationFrom :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and heat fire power soul :: "'a"
    assumes premise_hot_water: "heatsByOwnPower heat"
      and premise_heat_power: "heatsByOwnPower heat \<longrightarrow> actsWithoutCurrentHelpFrom heat fire"
      and premise_vital: "vitalPowerOf power soul"
      and premise_life: "vitalPowerOf power soul \<longrightarrow> needsActiveCooperationFrom power soul"
      and premise_incompatible: "needsActiveCooperationFrom power soul \<longrightarrow> \<not> actsWithoutCurrentHelpFrom power soul"
    shows "actsWithoutCurrentHelpFrom heat fire \<and> \<not> actsWithoutCurrentHelpFrom power soul"
  using assms by blast

text \<open>DM XVIII.6, paragraphs 2–4. The concrete individual acts through its properties. When a
    property has enough power for the effect, it supplies the principal power by which that
    individual acts. A vital power that needs the soul’s active cooperation can also be called an
    instrument united to the living agent.\<close>
lemma dm_18_06_measure_of_accidental_power:
    fixes producesByOwnSpecificPower hasPowerAdequateFor strictInstrumentFor principalPowerFor :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and a e :: "'a"
    assumes premise_action: "producesByOwnSpecificPower a e"
      and premise_measure: "producesByOwnSpecificPower a e \<longrightarrow> hasPowerAdequateFor a e"
      and premise_strict_instrument: "strictInstrumentFor a e \<longrightarrow> \<not> hasPowerAdequateFor a e"
      and premise_principal: "producesByOwnSpecificPower a e \<and> hasPowerAdequateFor a e \<longrightarrow> principalPowerFor a e"
    shows "principalPowerFor a e \<and> \<not> strictInstrumentFor a e"
  using assms by blast

text \<open>DM XVIII.7, paragraphs 9–14, 19, 23, 41–51. In bodily action that passes into a recipient,
    the source of activity and the receiver must differ in some real respect. A feature that
    follows naturally from its bearer can arise in that same bearer, even though a distinct agent
    generated the bearer. In acts such as thinking, explaining the activity and explaining its
    reception may require only two descriptions.\<close>
lemma dm_18_07_agent_and_patient:
    fixes transitivePhysicalChange incompatibleInSamePart distinctActiveAndPassiveParts followsNaturallyFromItsSource sameProximateSubject distinctGeneratingAgent :: "'a \<Rightarrow> bool"
      and act result :: "'a"
    assumes premise_physical: "transitivePhysicalChange act"
      and premise_opposition: "transitivePhysicalChange act \<longrightarrow> incompatibleInSamePart act"
      and premise_separation: "incompatibleInSamePart act \<longrightarrow> distinctActiveAndPassiveParts act"
      and premise_resultance: "followsNaturallyFromItsSource result \<and> sameProximateSubject result"
      and premise_source: "followsNaturallyFromItsSource result \<longrightarrow> distinctGeneratingAgent result"
    shows "distinctActiveAndPassiveParts act \<and> sameProximateSubject result \<and> distinctGeneratingAgent result"
  using assms by blast

text \<open>DM XVIII.8, paragraphs 14–19, 24, 40–41. Suárez requires a finite natural agent to be present
    to what it first affects. To reach a more distant recipient it must act through an
    intervening medium. The medium can transmit the same kind of power or exercise a power
    ordered to the result. It need not be an instrument in every case.\<close>
lemma dm_18_08_proximity_of_action:
    fixes actsAtDistance receivesTransmittedCausalPower actsNaturally directlyPresentTo :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and intervenes :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
      and a p :: "'a"
    assumes premise_transmission: "actsAtDistance a p \<longrightarrow> (\<exists> m. intervenes m a p \<and> receivesTransmittedCausalPower m a)"
      and premise_vacuum: "\<not> (\<exists> m. intervenes m a p)"
      and premise_immediacy: "actsNaturally a p \<longrightarrow> directlyPresentTo a p \<or> actsAtDistance a p"
    shows "\<not> actsAtDistance a p \<and> (actsNaturally a p \<longrightarrow> directlyPresentTo a p)"
  using assms by blast

text \<open>DM XVIII.9, paragraphs 7–12, 19, 23, 38. A recipient must lack the particular degree of a
    quality it is about to acquire. It may already possess that kind of quality at a lower
    degree. Combining ordinary agents of the same intensity does not by itself give them the
    power to produce an arbitrarily higher intensity.\<close>
lemma dm_18_09_dissimilarity_in_the_terminus:
    fixes producesNewDegreeIn :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
      and acquires alreadyFullyHas :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and a p degree :: "'a"
    assumes premise_production: "producesNewDegreeIn a p degree \<longrightarrow> acquires p degree"
      and premise_privation: "acquires p degree \<longrightarrow> \<not> alreadyFullyHas p degree"
      and premise_saturation: "alreadyFullyHas p degree"
    shows "\<not> producesNewDegreeIn a p degree"
  using assms by blast

text \<open>DM XVIII.10, paragraphs 1, 5–8. The agent’s action is how it produces the effect and how the
    effect depends on it. If connecting the agent to this action required another productive
    action of the same sort, the same question would arise again. Treating the action itself as
    the exercise of causal power ends that regress.\<close>
lemma dm_18_10_action_is_causality:
    fixes directlyConnectsProducerAndEffect :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
      and a e act c :: "'a"
    assumes premise_action: "directlyConnectsProducerAndEffect act a e"
      and premise_causality: "directlyConnectsProducerAndEffect c a e"
      and premise_unity: "\<forall> x y. directlyConnectsProducerAndEffect x a e \<and> directlyConnectsProducerAndEffect y a e \<longrightarrow> x = y"
    shows "c = act"
  using assms by metis

text \<open>DM XVIII.11, paragraphs 2–6. A producer brings about some positive state. If the new form is
    incompatible with the old one, the old one ceases to exist. A thing can also cease when its
    sustaining cause stops acting. An agent can intend destruction in either way without having
    to produce nonexistence as a further effect.\<close>
lemma dm_18_11_destruction_and_production:
    fixes introduces excludes directlyProducesLoss :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and ceases bringsNonexistenceAboutAsAProduct :: "'a \<Rightarrow> bool"
      and a new old :: "'a"
    assumes premise_production: "introduces a new"
      and premise_incompatibility: "excludes new old"
      and premise_replacement: "introduces a new \<and> excludes new old \<longrightarrow> ceases old"
      and premise_positive: "directlyProducesLoss a old \<longrightarrow> bringsNonexistenceAboutAsAProduct a"
      and premise_termination: "\<not> bringsNonexistenceAboutAsAProduct a"
    shows "ceases old \<and> \<not> directlyProducesLoss a old"
  using assms by blast

end
