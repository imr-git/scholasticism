import Scholasticism.Aquinas.Truth

namespace Aquinas.Prima

/-- ST I.18.1. Life and immanent operation. -/
theorem life_and_an_intrinsic_source_of_operation
    (E F : Type)
    (animal : E)
    (operationOf intrinsicTo : F → E → Prop)
    (alive : E → Prop)
    (witness : ∃ f, operationOf f animal ∧ intrinsicTo f animal)
    (criterion : ∀ x, alive x ↔ ∃ f, operationOf f x ∧ intrinsicTo f x)
    : alive animal ∧ (∀ x, (∀ f, operationOf f x → ¬ intrinsicTo f x) → ¬ alive x) := by
  refine ⟨(criterion animal).mpr witness, ?_⟩
  intro x external live
  obtain ⟨f, acts, own⟩ := (criterion x).mp live
  exact external f acts own

/-- ST I.18.2. The source and the significance of the name life. -/
theorem life_denotes_the_subject_of_living_operations
    (E : Type)
    (restingAnimal : E)
    (hasIntrinsicPrinciple naturallyCapable currentlyActs living : E → Prop)
    (principle : hasIntrinsicPrinciple restingAnimal)
    (rest : ¬ currentlyActs restingAnimal)
    (nature : ∀ x, hasIntrinsicPrinciple x → naturallyCapable x)
    (signification : ∀ x, living x ↔ naturallyCapable x)
    : living restingAnimal ∧ ¬ currentlyActs restingAnimal := ⟨(signification restingAnimal).mpr (nature restingAnimal principle), rest⟩

/-- ST I.18.3. Independence in the degrees of life. -/
theorem highest_life_through_independent_operation
    (E : Type)
    (god : E)
    (operative receivesForm receivesEnd : E → Prop)
    (independent : E → Prop)
    (acts : operative god)
    (form : ¬ receivesForm god)
    (endDetermination : ¬ receivesEnd god)
    (hierarchy : ∀ x, operative x → ¬ receivesForm x → ¬ receivesEnd x → independent x)
    : independent god ∧ ¬ receivesEnd god := ⟨hierarchy god acts form endDetermination, endDetermination⟩

/-- ST I.18.4. The life of things in God. -/
theorem effects_in_the_divine_intellect_are_life
    (E F : Type)
    (made : E → Prop)
    (idea : E → F)
    (divineUnderstanding divineLife : F)
    (exemplar : ∀ x, made x → idea x = divineUnderstanding)
    (identity : divineUnderstanding = divineLife)
    : ∀ x, made x → idea x = divineLife := fun x h => (exemplar x h).trans identity

/-- ST I.19.1. Will as inclination to the intelligible good. -/
theorem the_divine_intellect_has_intellectual_appetite
    (E F : Type)
    (god : E)
    (knowsPossessedGood delightsIn : E → F → Prop)
    (good : F)
    (hasWill : E → Prop)
    (selfKnowledge : knowsPossessedGood god good)
    (fruition : ∀ x f, knowsPossessedGood x f → delightsIn x f)
    (appetite : ∀ x f, delightsIn x f → hasWill x)
    : delightsIn god good ∧ hasWill god := ⟨fruition god good selfKnowledge, appetite god good (fruition god good selfKnowledge)⟩

/-- ST I.19.2. One end and the communication of its goodness. -/
theorem willing_perfection_and_its_communication
    (E : Type)
    (god : E)
    (creature participant willed : E → Prop)
    (orderedTo : E → E → Prop)
    (ownGood : willed god)
    (likeness : ∀ x, creature x → participant x)
    (communication : ∀ x, participant x → willed x ∧ orderedTo x god)
    : willed god ∧ (∀ x, creature x → willed x ∧ orderedTo x god) := ⟨ownGood, fun x h => communication x (likeness x h)⟩

/-- ST I.19.3. Necessity upon supposition. -/
theorem necessary_upon_supposition_and_absolute_necessity
    (E T : Type)
    (actualHistory otherHistory : E)
    (now : T)
    (wills : E → T → Prop)
    (choice : wills actualHistory now)
    (permanence : ∀ w t u, wills w t → wills w u)
    (sufficiency : ¬ wills otherHistory now)
    : (∀ t, wills actualHistory t) ∧ ¬ (∀ w, wills w now) := ⟨fun t => permanence actualHistory now t choice, fun absolute => sufficiency (absolute otherHistory)⟩

/-- ST I.19.4. The first agent and intentional determination. -/
theorem the_first_agent_acts_by_will
    (E : Type)
    (god : E)
    (naturalOnly intellectual : E → Prop)
    (directs : E → E → Prop)
    (division : naturalOnly god ∨ intellectual god)
    (endGiven : ∀ x, naturalOnly x → ∃ y, directs y x)
    (first : ∀ y, ¬ directs y god)
    : intellectual god := by
  cases division with
  | inl byNature =>
    obtain ⟨y, higher⟩ := endGiven god byNature
    exact (first y higher).elim
  | inr byWill => exact byWill

/-- ST I.19.5. One act wills an order of ends and means. -/
theorem an_order_of_objects_without_causation_between_volitions
    (E F : Type)
    (endAct meansAct : E)
    (means endTerm : F)
    (causes : E → E → Prop)
    (orderedTo : F → F → Prop)
    (single : endAct = meansAct)
    (irreflexive : ∀ x, ¬ causes x x)
    (order : orderedTo means endTerm)
    : orderedTo means endTerm ∧ ¬ causes endAct meansAct := ⟨order, fun relation => irreflexive meansAct (single ▸ relation)⟩

/-- ST I.19.6. The scope of the universal cause. -/
theorem interfering_causes_remain_within_universal_order
    (E F : Type)
    (occurs : E → Prop)
    (particular universal : F → Prop)
    (produces : F → E → Prop)
    (withinOrder : E → Prop)
    (provenance : ∀ x, occurs x → ∃ c, particular c ∧ produces c x)
    (universality : ∀ c, particular c → universal c)
    (reach : ∀ c x, universal c → produces c x → withinOrder x)
    : ∀ x, occurs x → withinOrder x := by
  intro x h
  obtain ⟨c, localCause, induced⟩ := provenance x h
  exact reach c x (universality c localCause) induced

/-- ST I.19.7. A changed will and a will for changing things. -/
theorem unchanging_good_and_knowledge_exclude_change_of_will
    (E : Type)
    (god : E)
    (willChanges goodChanges appraisalChanges : E → Prop)
    (alternatives : ∀ x, willChanges x → goodChanges x ∨ appraisalChanges x)
    (nature : ¬ goodChanges god)
    (knowledge : ¬ appraisalChanges god)
    : ¬ willChanges god := by
  intro change
  cases alternatives god change with
  | inl newGood => exact nature newGood
  | inr newJudgment => exact knowledge newJudgment

/-- ST I.19.8. The mode of an effect under providence. -/
theorem contingency_of_the_mode_willed
    (E F : Type)
    (intendedContingently : E → Prop)
    (appoints : F → E → Prop)
    (contingentCause : F → Prop)
    (occursContingently : E → Prop)
    (selection : ∀ x, intendedContingently x → ∃ c, appoints c x ∧ contingentCause c)
    (mode : ∀ c x, appoints c x → contingentCause c → occursContingently x)
    : ∀ x, intendedContingently x → ∃ c, appoints c x ∧ occursContingently x := by
  intro x h
  obtain ⟨c, chosen, deficient⟩ := selection x h
  exact ⟨c, chosen, mode c x chosen deficient⟩

/-- ST I.19.9. Willing good with a concomitant loss. -/
theorem evil_as_such_and_an_accompanying_loss
    (E : Type)
    (evilAsSuch goodAspect chosen : E → Prop)
    (accompanies : E → E → Prop)
    (appetite : ∀ x, chosen x → goodAspect x)
    (privation : ∀ x, evilAsSuch x → ¬ goodAspect x)
    (consequence : ∃ g l, chosen g ∧ accompanies l g)
    : (∀ x, evilAsSuch x → ¬ chosen x) ∧ (∃ g l, goodAspect g ∧ accompanies l g) := by
  obtain ⟨g, l, choice, loss⟩ := consequence
  exact ⟨fun x evil h => privation x evil (appetite x h), ⟨g, l, appetite g choice, loss⟩⟩

/-- ST I.19.10. The range of divine free choice. -/
theorem freedom_with_respect_to_created_goods
    (E : Type)
    (god : E)
    (willed necessary freeChoice : E → Prop)
    (self : necessary god)
    (other : ∀ x, x ≠ god → willed x → ¬ necessary x)
    (criterion : ∀ x, willed x → ¬ necessary x → freeChoice x)
    : necessary god ∧ (∀ x, x ≠ god → willed x → freeChoice x) := ⟨self, fun x h choice => criterion x choice (other x h choice)⟩

/-- ST I.19.11. A sign of willing can be called will. -/
theorem signs_receive_the_name_of_the_act
    (E F : Type)
    (command : E)
    (volition : F)
    (signs : E → F → Prop)
    (conventionallyDiscloses figurativelyNamed : E → F → Prop)
    (directive : conventionallyDiscloses command volition)
    (index : ∀ x f, conventionallyDiscloses x f → signs x f)
    (transfer : ∀ x f, signs x f → figurativelyNamed x f)
    : signs command volition ∧ figurativelyNamed command volition := ⟨index command volition directive, transfer command volition (index command volition directive)⟩

/-- ST I.19.12. The five signs of divine willing. -/
theorem five_signs_from_modes_of_manifestation
    (E : Type)
    (sign own directed direct indirect binding persuasive positive negative : E → Prop)
    (division : ∀ x, sign x → own x ∨ directed x)
    (selfAction : ∀ x, own x → direct x ∨ indirect x)
    (another : ∀ x, directed x → binding x ∨ persuasive x)
    (necessity : ∀ x, binding x → positive x ∨ negative x)
    : ∀ x, sign x → direct x ∨ indirect x ∨ positive x ∨ negative x ∨ persuasive x := by
  intro x h
  rcases division x h with act | directive
  · rcases selfAction x act with done | allowed
    · exact Or.inl done
    · exact Or.inr (Or.inl allowed)
  · rcases another x directive with binds | counsels
    · rcases necessity x binds with prescribe | prohibit
      · exact Or.inr (Or.inr (Or.inl prescribe))
      · exact Or.inr (Or.inr (Or.inr (Or.inl prohibit)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr counsels)))

end Aquinas.Prima
