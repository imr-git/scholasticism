import Aesop

namespace Suarez.Causes

/-- DM XXII.1, §§7–11, 17–19. An effect’s first coming into existence needs the source that
    immediately sustains its existence. God must therefore act in the original production as well
    as in its continuation. The created agent can really produce the effect while God directly
    exercises divine power in that same production. -/
theorem dm_22_01_immediate_concurrence {α : Type u}
    (producedByCreature : α → α → Prop)
    (immediatelyDependsForBeing dependsInProductionOnFirst divinePowerActsDirectlyOn godPersonallyActsDirectlyOn : α → Prop)
    (a e : α)
    (production : producedByCreature e a)
    (dependence : producedByCreature e a → immediatelyDependsForBeing e)
    (origin : immediatelyDependsForBeing e → dependsInProductionOnFirst e)
    (immediacy : dependsInProductionOnFirst e → divinePowerActsDirectlyOn e ∧ godPersonallyActsDirectlyOn e) :
    producedByCreature e a ∧ divinePowerActsDirectlyOn e ∧ godPersonallyActsDirectlyOn e := by
  aesop

/-- DM XXII.2, §§15–19, 32. On the side of the effect, God’s cooperation consists in the action
    through which it depends on God. Introducing a newly imparted power before each action would
    require an account of where that extra power came from. God can determine which contribution
    to make while leaving the creature’s own power intact. -/
theorem dm_22_02_concurrence_as_action {α : Type u}
    (jointProduction possibleWithoutNewlyImpartedPower requiresNewlyImpartedPower : α → α → Prop)
    (dependsOnGodsAction concurrenceInAction godDeterminesParticularContribution : α → Prop)
    (a e : α)
    (joint : jointProduction a e)
    (dependence : jointProduction a e → dependsOnGodsAction e)
    (exercise : dependsOnGodsAction e → concurrenceInAction e)
    (specification : godDeterminesParticularContribution e)
    (sufficient : jointProduction a e ∧ godDeterminesParticularContribution e → possibleWithoutNewlyImpartedPower a e)
    (necessity : requiresNewlyImpartedPower a e → ¬ possibleWithoutNewlyImpartedPower a e) :
    concurrenceInAction e ∧ ¬ requiresNewlyImpartedPower a e := by
  aesop

/-- DM XXII.3, §§2–5, 11–12. The same action can proceed from God as first cause and from the
    creature as secondary cause. When the action affects another thing, that thing receives it.
    When it stays within the agent, the agent receives it. A second action linking God to the
    creature’s action would add an unnecessary step. -/
theorem dm_22_03_one_joint_action {α : Type u}
    (fromAgent actsOnAnotherRecipient receivedIn takesPlaceWithinAgent : α → α → Prop)
    (jointAction : α → α → α → Prop)
    (act first second patient : α)
    (origins : fromAgent act first ∧ fromAgent act second)
    (joint : fromAgent act first ∧ fromAgent act second → jointAction act first second)
    (transitive : actsOnAnotherRecipient act patient → receivedIn act patient)
    (immanent : takesPlaceWithinAgent act second → receivedIn act second) :
    jointAction act first second ∧ (actsOnAnotherRecipient act patient → receivedIn act patient) ∧ (takesPlaceWithinAgent act second → receivedIn act second) := by
  aesop

/-- DM XXII.4, §§3–8, 14–21. For a free agent, God can offer enough cooperation for either of two
    acts, conditional on the agent’s choice. For a natural agent whose conditions for a
    determinate action are all present, the ordinary offer concerns that one act. An offer that
    suffices for a free choice therefore leaves open whether that choice occurs. -/
theorem dm_22_04_offer_of_concurrence {α : Type u}
    (sufficientCooperationOffered actualJointAct chooses : α → α → Prop)
    (w a b : α)
    (free_offer : sufficientCooperationOffered w a ∧ sufficientCooperationOffered w b)
    (efficacy : ∀ x, actualJointAct w x ↔ sufficientCooperationOffered w x ∧ chooses w x)
    (election : chooses w a ∧ ¬ chooses w b) :
    actualJointAct w a ∧ sufficientCooperationOffered w b ∧ ¬ actualJointAct w b := by
  aesop

/-- DM XXII.4, §§3–7, 14–15, 21. Hold fixed what God has freely decreed to offer here and now. A
    fully enabled natural agent receives cooperation for one particular act and performs it. A
    free agent can have sufficient cooperation available for two alternatives and perform only
    the one it chooses. Divine necessity here is conditional on the decree. -/
theorem dm_22_04_determinate_and_conditional_concurrence {α : Type u}
    (allConditionsForNaturalAction offers occurs chooses : α → α → Prop)
    (natural free determined chosen omitted : α)
    (full_application : allConditionsForNaturalAction natural determined ∧ offers natural determined)
    (single_offer : ∀ x, offers natural x → x = determined)
    (natural_exercise : allConditionsForNaturalAction natural determined ∧ offers natural determined → occurs natural determined)
    (no_act_without_concurrence : ∀ x, occurs natural x → offers natural x)
    (free_offers : offers free chosen ∧ offers free omitted)
    (determination_by_will : chooses free chosen ∧ ¬ chooses free omitted)
    (free_exercise : ∀ x, occurs free x ↔ offers free x ∧ chooses free x) :
    (∀ x, occurs natural x ↔ x = determined) ∧ chosen ≠ omitted ∧ occurs free chosen ∧ offers free omitted ∧ ¬ occurs free omitted := by
  constructor
  · intro x
    constructor
    · exact fun hx => single_offer x (no_act_without_concurrence x hx)
    · intro same
      cases same
      exact natural_exercise full_application
  · refine ⟨?_, (free_exercise chosen).2 ⟨free_offers.1, determination_by_will.1⟩, free_offers.2, ?_⟩
    · intro same
      cases same
      exact determination_by_will.2 determination_by_will.1
    · exact fun h => determination_by_will.2 ((free_exercise omitted).1 h).2

/-- DM XXII.5, §§10–16. Every created agent needs God’s cooperation. A particular agent may also
    need a second created agent if its own power is insufficient for a particular effect. That
    additional dependence does not establish that one creature must act directly in every created
    action. -/
theorem dm_22_05_dependence_on_other_agents {α : Type u}
    (lacksEnoughPowerFor actsWithout secondaryAction needsFirstCause : α → α → Prop)
    (needsHelpToProduce : α → α → α → Prop)
    (universalCreatedSource : α → Prop)
    (a e helper other : α)
    (limited : lacksEnoughPowerFor a e)
    (completion : lacksEnoughPowerFor a e → needsHelpToProduce a helper e)
    (independent_case : actsWithout other helper)
    (universality : universalCreatedSource helper → ¬ actsWithout other helper)
    (first : secondaryAction a e ∧ (secondaryAction a e → needsFirstCause a e)) :
    needsFirstCause a e ∧ needsHelpToProduce a helper e ∧ ¬ universalCreatedSource helper := by
  aesop

end Suarez.Causes
