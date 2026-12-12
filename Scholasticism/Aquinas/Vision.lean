import Scholasticism.Aquinas.Eternity

namespace Aquinas.Prima

/-- ST I.12.1. The natural desire to know a cause. -/
theorem desire_to_know_the_first_cause
    (E : Type)
    (rational : E → Prop)
    (wonders desiresCause canAttain : E → Prop)
    (observer : ∃ x, rational x ∧ wonders x)
    (wonder : ∀ x, wonders x → desiresCause x)
    (fulfillment : ∀ x, rational x → desiresCause x → canAttain x)
    : ∃ x, rational x ∧ canAttain x := by
  obtain ⟨x, hr, hw⟩ := observer
  exact ⟨x, hr, fulfillment x hr (wonder x hw)⟩

/-- ST I.12.2. Created light and the object of vision. -/
theorem no_created_species_suffices_for_vision
    (F : Type)
    (created represents finiteMode : F → Prop)
    (visionsThrough : F → Prop)
    (creature : ∀ f, created f → finiteMode f)
    (disproportion : ∀ f, finiteMode f → ¬ represents f)
    (medium : ∀ f, visionsThrough f → represents f)
    : ∀ f, created f → ¬ visionsThrough f := fun f h v => disproportion f (creature f h) (medium f v)

/-- ST I.12.3. The range of sensation. -/
theorem bodily_sense_cannot_see_incorporeal_essence
    (E F : Type)
    (god : E)
    (sensory usesOrgan : F → Prop)
    (perceives : F → E → Prop)
    (corporeal : E → Prop)
    (organ : ∀ f, sensory f → usesOrgan f)
    (proportionality : ∀ f x, usesOrgan f → perceives f x → corporeal x)
    (immaterial : ¬ corporeal god)
    : ∀ f, sensory f → ¬ perceives f god := fun f h vision => immaterial (proportionality f god (organ f h) vision)

/-- ST I.12.4. The natural proportion of a knower. -/
theorem no_natural_vision_of_subsistent_being
    (E : Type)
    (god : E)
    (created participated : E → Prop)
    (naturallySees outruns : E → E → Prop)
    (received : ∀ x, created x → participated x)
    (disparity : ∀ x, participated x → outruns god x)
    (proportion : ∀ x y, naturallySees x y → ¬ outruns y x)
    : ∀ x, created x → ¬ naturallySees x god := fun x h sees => proportion x god sees (disparity x (received x h))

/-- ST I.12.5. A disposition proportioned to vision. -/
theorem vision_requires_superadded_light
    (E F : Type)
    (created sees beyond : E → Prop)
    (gift light : E → F → Prop)
    (excess : ∀ x, created x → beyond x)
    (disposition : ∀ x, sees x → beyond x → ∃ f, gift x f)
    (illumination : ∀ x f, gift x f → light x f)
    : ∀ x, created x → sees x → ∃ f, gift x f ∧ light x f := by
  intro x hx v
  obtain ⟨f, hf⟩ := disposition x v (excess x hx)
  exact ⟨f, hf, illumination x f hf⟩

/-- ST I.12.6. Degrees of vision. -/
theorem charity_and_degrees_of_vision
    (E : Type)
    (moreCharity moreDesire moreLight clearerVision : E → E → Prop)
    (love : ∀ x y, moreCharity x y → moreDesire x y)
    (readiness : ∀ x y, moreDesire x y → moreLight x y)
    (power : ∀ x y, moreLight x y → clearerVision x y)
    : ∀ x y, moreCharity x y → clearerVision x y := fun x y h => power x y (readiness x y (love x y h))

/-- ST I.12.7. Vision and comprehension. -/
theorem vision_falls_short_of_comprehension
    (E : Type)
    (created comprehends unlimitedLight : E → Prop)
    (finiteParticipation : ∀ x, created x → ¬ unlimitedLight x)
    (adequateKnowledge : ∀ x, comprehends x → unlimitedLight x)
    : ∀ x, created x → ¬ comprehends x := fun x h comp => finiteParticipation x h (adequateKnowledge x comp)

/-- ST I.12.8. The possible effects of the divine power. -/
theorem all_possible_effects_would_comprehend_power
    (E F : Type)
    (created comprehends : E → Prop)
    (possibleEffect : F → Prop)
    (seen : E → F → Prop)
    (exhaustion : ∀ x, (∀ f, possibleEffect f → seen x f) → comprehends x)
    (finite : ∀ x, created x → ¬ comprehends x)
    : ∀ x, created x → ∃ f, possibleEffect f ∧ ¬ seen x f := by
  intro x h
  apply Classical.byContradiction
  intro none
  apply finite x h
  apply exhaustion x
  intro f possible
  exact Classical.byContradiction (fun blind => none ⟨f, possible, blind⟩)

/-- ST I.12.9. The medium of knowledge in the Word. -/
theorem things_seen_in_the_word_share_one_medium
    (E F : Type)
    (essence : F)
    (seenInWord : E → Prop)
    (medium likenessIn : E → F → Prop)
    (joined : F → Prop)
    (united : joined essence)
    (exemplary : ∀ x, seenInWord x → likenessIn x essence)
    (presentation : ∀ x f, likenessIn x f → joined f → medium x f)
    : ∀ x, seenInWord x → medium x essence := fun x h => presentation x essence (exemplary x h) united

/-- ST I.12.10. Simultaneity of what is seen in the Word. -/
theorem objects_seen_together_in_the_word
    (E F : Type)
    (essence : F)
    (seen : E → Prop)
    (throughForm : E → F → Prop)
    (simultaneous : E → E → Prop)
    (commonForm : ∀ x, seen x → throughForm x essence)
    (joint : ∀ f x y, throughForm x f → throughForm y f → simultaneous x y)
    : ∀ x y, seen x → seen y → simultaneous x y := fun x y hx hy => joint essence x y (commonForm x hx) (commonForm y hy)

/-- ST I.12.11. Knowledge in ordinary mortal life. -/
theorem ordinary_embodied_mode_excludes_vision
    (E F : Type)
    (ordinary sees : E → Prop)
    (uses : E → F → Prop)
    (material : F → Prop)
    (adequate : F → Prop)
    (embodied : ∀ x, ordinary x → sees x → ∃ f, material f ∧ uses x f ∧ adequate f)
    (disproportion : ∀ f, material f → ¬ adequate f)
    : ∀ x, ordinary x → ¬ sees x := by
  intro x hx v
  obtain ⟨f, m, _, fit⟩ := embodied x hx v
  exact disproportion f m fit

/-- ST I.12.12. Knowing that God is from sensible things. -/
theorem natural_knowledge_from_sensible_effects
    (E : Type)
    (god effect : E)
    (perceived inadequate : E → Prop)
    (causeOf : E → E → Prop)
    (knownToExist knownByEssence : E → Prop)
    (observation : perceived effect)
    (origin : causeOf god effect)
    (dependence : ∀ c e, perceived e → causeOf c e → knownToExist c)
    (limited : inadequate effect)
    (medium : knownByEssence god → ¬ inadequate effect)
    : knownToExist god ∧ ¬ knownByEssence god := ⟨dependence god effect observation origin, fun vision => medium vision limited⟩

/-- ST I.12.13. A revealed sign can extend natural knowledge. -/
theorem revealed_signs_extend_what_is_known
    (E F : Type)
    (naturallyKnown knownByGrace : E → Prop)
    (signOf : F → E → Prop)
    (revealedSign : F → Prop)
    (retention : ∀ x, naturallyKnown x → knownByGrace x)
    (sign : ∃ f x, revealedSign f ∧ signOf f x ∧ ¬ naturallyKnown x)
    (disclosure : ∀ f x, revealedSign f → signOf f x → knownByGrace x)
    : (∀ x, naturallyKnown x → knownByGrace x) ∧ (∃ x, knownByGrace x ∧ ¬ naturallyKnown x) := by
  obtain ⟨f, x, given, signifies, beyond⟩ := sign
  exact ⟨retention, ⟨x, disclosure f x given signifies, beyond⟩⟩

end Aquinas.Prima
