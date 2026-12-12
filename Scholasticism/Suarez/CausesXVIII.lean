import Aesop

namespace Suarez.Causes

/-- DM XVIII.1, §§5–9, 14–17. Suárez holds that bodies and spirits have powers through which they
    genuinely contribute to effects, even as they depend on God in acting. A body that generates
    another substance gives form to existing matter. Its real contribution therefore falls short
    of creating that substance from nothing. -/
theorem dm_18_01_secondary_efficiency {α : Type u}
    (introducesInto : α → α → α → Prop)
    (produces presupposes createsFromNothing : α → α → Prop)
    (dependsOnFirstInActing : α → Prop)
    (a m f : α)
    (generation : introducesInto a f m)
    (activity : introducesInto a f m → produces a f)
    (subject : introducesInto a f m → presupposes a m)
    (creation : createsFromNothing a f → ¬ presupposes a m)
    (concurrence : dependsOnFirstInActing a) :
    produces a f ∧ dependsOnFirstInActing a ∧ ¬ createsFromNothing a f := by
  aesop

/-- DM XVIII.2, §§3, 15, 22–28, 40–41. A substantial form gives an agent the basic power to
    generate another substance. Active properties serve as instruments through which the agent
    produces the new form. If such an instrument acts apart from its own substantial form, a
    higher agent must supply the missing productive contribution and have the power to do so. -/
theorem dm_18_02_principal_form_and_instrument {α : Type u}
    (producesAsInstrument receivesPowerFromOwnForm : α → α → Prop)
    (contributesHigherProductivePower : α → α → α → Prop)
    (i f : α)
    (production : producesAsInstrument i f)
    (proportion : producesAsInstrument i f → receivesPowerFromOwnForm i f ∨ (∃ g, contributesHigherProductivePower g i f))
    (separation : ¬ receivesPowerFromOwnForm i f) :
    producesAsInstrument i f ∧ (∃ g, contributesHigherProductivePower g i f) := by
  aesop

/-- DM XVIII.2, §§15, 22–28. In ordinary reproduction within a species, both the parent’s
    substantial form and an active property can contribute directly to the offspring’s form. The
    first supplies the principal power and the second exercises instrumental power. Directness
    therefore does not force a choice between them. -/
theorem dm_18_02_joint_substantial_production {α : Type u}
    (contributesNewSubstantialForm actsBeyondItsOwnPowerAsAProperty directlyProducesAsPrincipal directlyProducesAsInstrument directlyContributesTo : α → α → Prop)
    (form quality newForm : α)
    (substance : contributesNewSubstantialForm form newForm)
    (quality_rule : actsBeyondItsOwnPowerAsAProperty quality newForm)
    (principal : contributesNewSubstantialForm form newForm → directlyProducesAsPrincipal form newForm)
    (instrument : actsBeyondItsOwnPowerAsAProperty quality newForm → directlyProducesAsInstrument quality newForm)
    (common : ∀ x, directlyProducesAsPrincipal x newForm ∨ directlyProducesAsInstrument x newForm → directlyContributesTo x newForm) :
    directlyProducesAsPrincipal form newForm ∧ directlyProducesAsInstrument quality newForm ∧ directlyContributesTo form newForm ∧ directlyContributesTo quality newForm := by
  aesop

/-- DM XVIII.3, §§3, 12, 15–19. Some properties follow naturally from a substance or from an
    earlier property. When a distinct action produces a property, Suárez takes a property of the
    agent to supply its immediate power. He presents his reason for excluding a created substance
    acting alone in this second way as an inference from observed cases. -/
theorem dm_18_03_proper_action_and_resultance {α : Type u}
    (followsDirectlyFrom immediateSourceOf : α → α → Prop)
    (producedByDistinctAction productivePowerOfAProperty : α → Prop)
    (a b s : α)
    (resultance : followsDirectlyFrom a s)
    (resultant_origin : followsDirectlyFrom a s → immediateSourceOf s a)
    (proper_action : producedByDistinctAction b)
    (active_power : producedByDistinctAction b → (∃ p, productivePowerOfAProperty p ∧ immediateSourceOf p b)) :
    immediateSourceOf s a ∧ (∃ p, productivePowerOfAProperty p ∧ immediateSourceOf p b) := by
  aesop

/-- DM XVIII.4, §§3–8. Suárez locates the immediate power for a bodily action in a quality of the
    agent. He finds active examples among habits and dispositions, natural powers, and qualities
    such as heat. Other features can help an action occur. The shape of an edge, for example, can
    help it cut without itself supplying the active power. -/
theorem dm_18_04_active_qualities {α : Type u}
    (proximateActivePrinciple activeQuality habitualOrDispositional activePower qualitySuchAsHeatOrColor qualityOfShape : α → Prop)
    (q shape : α)
    (activity : proximateActivePrinciple q → activeQuality q)
    (classification : activeQuality q → habitualOrDispositional q ∨ activePower q ∨ qualitySuchAsHeatOrColor q)
    (agent : proximateActivePrinciple q)
    (figure : qualityOfShape shape)
    (inactive : qualityOfShape shape → ¬ activeQuality shape)
    (criterion : proximateActivePrinciple shape → activeQuality shape) :
    (habitualOrDispositional q ∨ activePower q ∨ qualitySuchAsHeatOrColor q) ∧ ¬ proximateActivePrinciple shape := by
  aesop

/-- DM XVIII.5, §§2–5. Hot water can heat another body by the heat it now possesses, even after
    the fire has ceased to act. A living operation differs in a relevant respect. An organ or
    power can perform it only while the soul actively contributes. -/
theorem dm_18_05_accidents_acting_without_their_form {α : Type u}
    (heatsByOwnPower : α → Prop)
    (actsWithoutCurrentHelpFrom vitalPowerOf needsActiveCooperationFrom : α → α → Prop)
    (heat fire power soul : α)
    (hot_water : heatsByOwnPower heat)
    (heat_power : heatsByOwnPower heat → actsWithoutCurrentHelpFrom heat fire)
    (vital : vitalPowerOf power soul)
    (life : vitalPowerOf power soul → needsActiveCooperationFrom power soul)
    (incompatible : needsActiveCooperationFrom power soul → ¬ actsWithoutCurrentHelpFrom power soul) :
    actsWithoutCurrentHelpFrom heat fire ∧ ¬ actsWithoutCurrentHelpFrom power soul := by
  aesop

/-- DM XVIII.6, §§2–4. The concrete individual acts through its properties. When a property has
    enough power for the effect, it supplies the principal power by which that individual acts. A
    vital power that needs the soul’s active cooperation can also be called an instrument united
    to the living agent. -/
theorem dm_18_06_measure_of_accidental_power {α : Type u}
    (producesByOwnSpecificPower hasPowerAdequateFor strictInstrumentFor principalPowerFor : α → α → Prop)
    (a e : α)
    (action : producesByOwnSpecificPower a e)
    (measure : producesByOwnSpecificPower a e → hasPowerAdequateFor a e)
    (strict_instrument : strictInstrumentFor a e → ¬ hasPowerAdequateFor a e)
    (principal : producesByOwnSpecificPower a e ∧ hasPowerAdequateFor a e → principalPowerFor a e) :
    principalPowerFor a e ∧ ¬ strictInstrumentFor a e := by
  aesop

/-- DM XVIII.7, §§9–14, 19, 23, 41–51. In bodily action that passes into a recipient, the source
    of activity and the receiver must differ in some real respect. A feature that follows
    naturally from its bearer can arise in that same bearer, even though a distinct agent
    generated the bearer. In acts such as thinking, explaining the activity and explaining its
    reception may require only two descriptions. -/
theorem dm_18_07_agent_and_patient {α : Type u}
    (transitivePhysicalChange incompatibleInSamePart distinctActiveAndPassiveParts followsNaturallyFromItsSource sameProximateSubject distinctGeneratingAgent : α → Prop)
    (act result : α)
    (physical : transitivePhysicalChange act)
    (opposition : transitivePhysicalChange act → incompatibleInSamePart act)
    (separation : incompatibleInSamePart act → distinctActiveAndPassiveParts act)
    (resultance : followsNaturallyFromItsSource result ∧ sameProximateSubject result)
    (source : followsNaturallyFromItsSource result → distinctGeneratingAgent result) :
    distinctActiveAndPassiveParts act ∧ sameProximateSubject result ∧ distinctGeneratingAgent result := by
  aesop

/-- DM XVIII.8, §§14–19, 24, 40–41. Suárez requires a finite natural agent to be present to what
    it first affects. To reach a more distant recipient it must act through an intervening
    medium. The medium can transmit the same kind of power or exercise a power ordered to the
    result. It need not be an instrument in every case. -/
theorem dm_18_08_proximity_of_action {α : Type u}
    (actsAtDistance receivesTransmittedCausalPower actsNaturally directlyPresentTo : α → α → Prop)
    (intervenes : α → α → α → Prop)
    (a p : α)
    (transmission : actsAtDistance a p → (∃ m, intervenes m a p ∧ receivesTransmittedCausalPower m a))
    (vacuum : ¬ (∃ m, intervenes m a p))
    (immediacy : actsNaturally a p → directlyPresentTo a p ∨ actsAtDistance a p) :
    ¬ actsAtDistance a p ∧ (actsNaturally a p → directlyPresentTo a p) := by
  aesop

/-- DM XVIII.9, §§7–12, 19, 23, 38. A recipient must lack the particular degree of a quality it
    is about to acquire. It may already possess that kind of quality at a lower degree. Combining
    ordinary agents of the same intensity does not by itself give them the power to produce an
    arbitrarily higher intensity. -/
theorem dm_18_09_dissimilarity_in_the_terminus {α : Type u}
    (producesNewDegreeIn : α → α → α → Prop)
    (acquires alreadyFullyHas : α → α → Prop)
    (a p degree : α)
    (production : producesNewDegreeIn a p degree → acquires p degree)
    (privation : acquires p degree → ¬ alreadyFullyHas p degree)
    (saturation : alreadyFullyHas p degree) :
    ¬ producesNewDegreeIn a p degree := by
  aesop

/-- DM XVIII.10, §§1, 5–8. The agent’s action is how it produces the effect and how the effect
    depends on it. If connecting the agent to this action required another productive action of
    the same sort, the same question would arise again. Treating the action itself as the
    exercise of causal power ends that regress. -/
theorem dm_18_10_action_is_causality {α : Type u}
    (directlyConnectsProducerAndEffect : α → α → α → Prop)
    (a e act c : α)
    (action : directlyConnectsProducerAndEffect act a e)
    (causality : directlyConnectsProducerAndEffect c a e)
    (unity : ∀ x y, directlyConnectsProducerAndEffect x a e ∧ directlyConnectsProducerAndEffect y a e → x = y) :
    c = act := by
  exact unity c act ⟨causality, action⟩

/-- DM XVIII.11, §§2–6. A producer brings about some positive state. If the new form is
    incompatible with the old one, the old one ceases to exist. A thing can also cease when its
    sustaining cause stops acting. An agent can intend destruction in either way without having
    to produce nonexistence as a further effect. -/
theorem dm_18_11_destruction_and_production {α : Type u}
    (introduces excludes directlyProducesLoss : α → α → Prop)
    (ceases bringsNonexistenceAboutAsAProduct : α → Prop)
    (a new old : α)
    (production : introduces a new)
    (incompatibility : excludes new old)
    (replacement : introduces a new ∧ excludes new old → ceases old)
    (positive : directlyProducesLoss a old → bringsNonexistenceAboutAsAProduct a)
    (termination : ¬ bringsNonexistenceAboutAsAProduct a) :
    ceases old ∧ ¬ directlyProducesLoss a old := by
  aesop

end Suarez.Causes
