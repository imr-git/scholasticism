import Scholasticism.Aquinas.Paradise

namespace Aquinas.Prima

/-- ST I.103.1. Governance and the perfection of creatures. -/
theorem creation_by_the_highest_good_entails_direction_to_completion
    (E : Type)
    (creature : E)
    (producedByGood orderedToCompletion governed : E → Prop)
    (creation : producedByGood creature)
    (goodness : ∀ x, producedByGood x → orderedToCompletion x)
    (endRule : ∀ x, orderedToCompletion x → governed x)
    : governed creature := endRule creature (goodness creature creation)

/-- ST I.103.2. The universal final good. -/
theorem the_universal_final_good_transcends_created_goods
    (E : Type)
    (finalGood : E)
    (created participates goodByEssence : E → Prop)
    (endNature : goodByEssence finalGood)
    (creatures : ∀ x, created x → participates x)
    (received : ∀ x, participates x → ¬ goodByEssence x)
    : ¬ created finalGood := fun h => received finalGood (creatures finalGood h) endNature

/-- ST I.103.3. The unity required for governance. -/
theorem a_plurality_of_coordinators_requires_unity_of_direction
    (E : Type)
    (agents : E)
    (concordant coordinatedByOne pluralGovernance : E → Prop)
    (agreement : ∀ x, pluralGovernance x → concordant x)
    (condition : ∀ x, concordant x → coordinatedByOne x)
    (members : pluralGovernance agents)
    : coordinatedByOne agents := condition agents (agreement agents members)

/-- ST I.103.4. Two effects of governance. -/
theorem conservation_and_communication_of_goodness_are_distinct_effects
    (E : Type)
    (creature neighbor : E)
    (remainsGood communicates imitatesBeingGood imitatesCausingGood : E → Prop)
    (movesToGood : E → E → Prop)
    (preservation : remainsGood creature)
    (action : movesToGood creature neighbor)
    (ownGood : ∀ x, remainsGood x → imitatesBeingGood x)
    (secondaryCause : ∀ x y, movesToGood x y → communicates x)
    (likeness : ∀ x, communicates x → imitatesCausingGood x)
    : imitatesBeingGood creature ∧ imitatesCausingGood creature := ⟨ownGood creature preservation, likeness creature (secondaryCause creature neighbor action)⟩

/-- ST I.103.5. The universality of divine governance. -/
theorem every_created_being_falls_within_the_order_to_the_divine_good
    (E : Type)
    (created orderedToGood governed : E → Prop)
    (universalEnd : ∀ x, created x → orderedToGood x)
    (direction : ∀ x, orderedToGood x → governed x)
    : ¬ (∃ x, created x ∧ ¬ governed x) := fun ⟨x, existsCreated, excluded⟩ => excluded (direction x (universalEnd x existsCreated))

/-- ST I.103.6. The teacher who makes teachers. -/
theorem immediate_providence_and_delegated_execution_are_compatible
    (E : Type)
    (pupil neighbor : E)
    (directlyPlanned instructed teacherFor : E → Prop)
    (guides : E → E → Prop)
    (plan : ∀ x, directlyPlanned x)
    (gift : instructed pupil)
    (communicated : ∀ x, instructed x → teacherFor x)
    (teaches : ∀ x, teacherFor x → guides x neighbor)
    : directlyPlanned neighbor ∧ guides pupil neighbor := ⟨plan neighbor, teaches pupil (communicated pupil gift)⟩

/-- ST I.103.7. Exceptions to a particular causal order. -/
theorem an_event_outside_one_particular_order_can_remain_in_universal_order
    (E F : Type)
    (event : E)
    (particularOrder other : F)
    (within : E → F → Prop)
    (universal : E → Prop)
    (miss : ¬ within event particularOrder)
    (concurrence : within event other)
    (inclusion : ∀ e c, within e c → universal e)
    : ¬ within event particularOrder ∧ universal event := ⟨miss, inclusion event other concurrence⟩

/-- ST I.103.8. Resistance to a particular command and order to the good. -/
theorem voluntary_pursuit_of_a_good_presupposes_the_universal_order
    (E : Type)
    (action : E)
    (freelyChosen seeksApparentGood takesPartInOrder : E → Prop)
    (will : freelyChosen action)
    (appetite : ∀ x, freelyChosen x → seeksApparentGood x)
    (relation : ∀ x, seeksApparentGood x → takesPartInOrder x)
    : takesPartInOrder action := relation action (appetite action will)

/-- ST I.104.1. Conservation of participated being. -/
theorem participated_existence_requires_continued_causation
    (E : Type)
    (creature : E)
    (participates existsNow dependsNow : E → Prop)
    (sourceActive : E → Prop)
    (creation : participates creature)
    (current : existsNow creature)
    (dependence : ∀ x, participates x → existsNow x → dependsNow x)
    (cause : ∀ x, dependsNow x → sourceActive x)
    : sourceActive creature := cause creature (dependence creature creation current)

/-- ST I.104.2. First and secondary conservation. -/
theorem secondary_preservation_presupposes_the_first_preserving_cause
    (E : Type)
    (first secondary effect : E)
    (conserves : E → E → Prop)
    (sustaining : E → E → Prop)
    (proximate : conserves secondary effect)
    (derived : sustaining first secondary)
    (hierarchy : ∀ x y z, sustaining x y → conserves y z → conserves x z)
    : conserves first effect ∧ conserves secondary effect := ⟨hierarchy first secondary effect derived proximate, proximate⟩

/-- ST I.104.3. The power to withdraw being. -/
theorem withdrawal_of_the_gift_of_being_would_leave_no_subsisting_effect
    (E : Type)
    (creature : E)
    (existsNow sustained : E → Prop)
    (canWithdraw : E → Prop)
    (dependence : ∀ x, existsNow x → sustained x)
    (freedom : canWithdraw creature)
    : canWithdraw creature ∧ (¬ sustained creature → ¬ existsNow creature) := ⟨freedom, fun absent e => absent (dependence creature e)⟩

/-- ST I.104.4. Whether any creature actually returns to nothing. -/
theorem natural_corruption_and_supernatural_manifestation_do_not_entail_annihilation
    (E : Type)
    (annihilated naturalAnnihilation extraordinaryAnnihilation : E → Prop)
    (ways : ∀ x, annihilated x → naturalAnnihilation x ∨ extraordinaryAnnihilation x)
    (nature : ∀ x, ¬ naturalAnnihilation x)
    (economy : ∀ x, ¬ extraordinaryAnnihilation x)
    : ¬ (∃ x, annihilated x) := fun ⟨x, h⟩ => (ways x h).elim (nature x) (economy x)

/-- ST I.105.1. Immediate movement of matter to form. -/
theorem the_creator_can_actualize_the_passive_potency_of_matter
    (E F : Type)
    (god : E)
    (matter : F)
    (produces holdsPowerOver canActualize : E → F → Prop)
    (first : produces god matter)
    (range : ∀ x m, produces x m → holdsPowerOver x m)
    (act : ∀ x m, holdsPowerOver x m → canActualize x m)
    : canActualize god matter := act god matter (range god matter first)

/-- ST I.105.2. Bodily movement and the gift of form. -/
theorem giving_form_includes_disposing_for_and_following_upon_form
    (E F : Type)
    (god : E)
    (body : F)
    (canGiveForm canDispose canMoveAccordingToForm : E → F → Prop)
    (formal : canGiveForm god body)
    (preparation : ∀ x b, canGiveForm x b → canDispose x b)
    (consequence : ∀ x b, canGiveForm x b → canMoveAccordingToForm x b)
    : canDispose god body ∧ canMoveAccordingToForm god body := ⟨preparation god body formal, consequence god body formal⟩

/-- ST I.105.3. The mover of intellect. -/
theorem giving_intellectual_power_and_species_moves_the_created_intellect
    (E F : Type)
    (god : E)
    (mind : F)
    (givesLight impressesSpecies movesIntellect : E → F → Prop)
    (power : givesLight god mind)
    (likeness : impressesSpecies god mind)
    (actualization : ∀ x m, givesLight x m → impressesSpecies x m → movesIntellect x m)
    : movesIntellect god mind := actualization god mind power likeness

/-- ST I.105.4. God’s movement of the will. -/
theorem movement_of_the_will_as_object_and_as_intrinsic_inclination
    (E : Type)
    (god : E)
    (universalGood causesAppetite movesAsObject movesWithin : E → Prop)
    (endNature : universalGood god)
    (origin : causesAppetite god)
    (objective : ∀ x, universalGood x → movesAsObject x)
    (intrinsic : ∀ x, causesAppetite x → movesWithin x)
    : movesAsObject god ∧ movesWithin god := ⟨objective god endNature, intrinsic god origin⟩

/-- ST I.105.5. God acting in each created agent. -/
theorem operative_secondary_causality_depends_on_a_sustained_power
    (E F : Type)
    (god agent : E)
    (effect : F)
    (actsOn : E → F → Prop)
    (suppliesPower : E → E → Prop)
    (actsThrough : E → E → F → Prop)
    (createdAct : actsOn agent effect)
    (continuing : suppliesPower god agent)
    (instrument : ∀ x y e, suppliesPower x y → actsOn y e → actsThrough x y e)
    : actsOn agent effect ∧ actsThrough god agent effect := ⟨createdAct, instrument god agent effect continuing createdAct⟩

/-- ST I.105.6. Action outside the instituted created order. -/
theorem an_effect_can_exceed_the_order_of_secondary_causes
    (E : Type)
    (effect : E)
    (withinCustom producedByFirst withinDivineOrder : E → Prop)
    (beyond : ¬ withinCustom effect)
    (direct : producedByFirst effect)
    (firstOrder : ∀ e, producedByFirst e → withinDivineOrder e)
    : ¬ withinCustom effect ∧ withinDivineOrder effect := ⟨beyond, firstOrder effect direct⟩

/-- ST I.105.7. Wonder relative to an observer and miracle simply. -/
theorem the_same_eclipse_can_be_wonderful_to_one_observer
    (E F : Type)
    (observer astronomer : E)
    (eclipse : F)
    (sees knowsCause wonders : E → F → Prop)
    (visible : sees observer eclipse)
    (hidden : ¬ knowsCause observer eclipse)
    (learned : knowsCause astronomer eclipse)
    (surprise : ∀ x e, sees x e → ¬ knowsCause x e → wonders x e)
    (explanation : ∀ x e, knowsCause x e → ¬ wonders x e)
    : wonders observer eclipse ∧ ¬ wonders astronomer eclipse := ⟨surprise observer eclipse visible hidden, explanation astronomer eclipse learned⟩

/-- ST I.105.8. Grades of miracles with respect to nature. -/
theorem unusual_mode_of_restoration_differs_from_an_impossible_natural_effect
    (E : Type)
    (cure : E)
    (naturalEffect ordinaryMode exceedsInMode exceedsInSubstance : E → Prop)
    (potential : naturalEffect cure)
    (sudden : ¬ ordinaryMode cure)
    (manner : ∀ x, naturalEffect x → ¬ ordinaryMode x → exceedsInMode x)
    (substantial : ∀ x, exceedsInSubstance x → ¬ naturalEffect x)
    : exceedsInMode cure ∧ ¬ exceedsInSubstance cure := ⟨manner cure potential sudden, fun h => substantial cure h potential⟩

end Aquinas.Prima
