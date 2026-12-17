import Scholasticism.Aquinas.Evil

namespace Aquinas.Prima

/-- ST I.50.1. Incorporeal intellectual creatures. -/
theorem intellectual_likeness_requires_an_incorporeal_power
    (E : Type)
    (creature intellectual whollyCorporeal : E → Prop)
    (receivesUniversal : E → Prop)
    (perfection : ∃ x, creature x ∧ intellectual x)
    (object : ∀ x, intellectual x → receivesUniversal x)
    (individuated : ∀ x, whollyCorporeal x → ¬ receivesUniversal x)
    : ∃ x, creature x ∧ intellectual x ∧ ¬ whollyCorporeal x := by
  obtain ⟨x, created, intellect⟩ := perfection
  exact ⟨x, created, intellect, fun body => individuated x body (object x intellect)⟩

/-- ST I.50.2. The substantial mode and the mode of understanding. -/
theorem an_intellectual_substance_cannot_be_materially_composite
    (E : Type)
    (angel : E)
    (immaterialOperation materialSubstance materialOperation : E → Prop)
    (act : immaterialOperation angel)
    (proportion : ∀ x, materialSubstance x → materialOperation x)
    (opposed : ∀ x, immaterialOperation x → ¬ materialOperation x)
    : ¬ materialSubstance angel := fun matter => opposed angel act (proportion angel matter)

/-- ST I.50.3. The multitude of immaterial beings. -/
theorem abundance_of_the_immaterial_order
    (E : Type)
    (intellectual bodily : E)
    (morePerfect abundantInKind outnumbers : E → E → Prop)
    (higher : morePerfect intellectual bodily)
    (providence : ∀ a b, morePerfect a b → abundantInKind a b)
    (mode : abundantInKind intellectual bodily → outnumbers intellectual bodily)
    : outnumbers intellectual bodily := mode (providence intellectual bodily higher)

/-- ST I.50.4. Numerical individuation within a species. -/
theorem distinct_angels_differ_in_species
    (E F : Type)
    (speciesOf : E → F)
    (angel materiallyIndividuated : E → Prop)
    (individuation : ∀ a b, a ≠ b → speciesOf a = speciesOf b → materiallyIndividuated a)
    (immaterial : ∀ a, angel a → ¬ materiallyIndividuated a)
    : ∀ a b, angel a → a ≠ b → speciesOf a ≠ speciesOf b := fun a b spiritual distinct common => immaterial a spiritual (individuation a b distinct common)

/-- ST I.50.5. Natural incorruptibility of a subsisting form. -/
theorem a_subsisting_form_is_naturally_incorruptible
    (E : Type)
    (angel corruptible losesForm material : E → Prop)
    (corruption : ∀ x, corruptible x → losesForm x)
    (separation : ∀ x, losesForm x → material x)
    (subsistence : ∀ x, angel x → ¬ material x)
    : ∀ x, angel x → ¬ corruptible x := fun x h decays => subsistence x h (separation x (corruption x decays))

/-- ST I.51.1. Why an angel has no body naturally united to it. -/
theorem perfect_intellectual_substance_requires_no_natural_organ
    (E : Type)
    (perfect subsistsEmbodied receivesFromSenses : E → Prop)
    (dependence : ∀ x, subsistsEmbodied x → receivesFromSenses x)
    (perfection : ∀ x, perfect x → ¬ receivesFromSenses x)
    (order : ∃ x, perfect x)
    : ∃ x, perfect x ∧ ¬ subsistsEmbodied x := by
  obtain ⟨x, hx⟩ := order
  exact ⟨x, hx, fun embodied => perfection x hx (dependence x embodied)⟩

/-- ST I.51.2. Shared witnesses to an apparition. -/
theorem a_public_angelic_apparition_requires_an_assumed_body
    (E F : Type)
    (visitor : E)
    (appearance : F)
    (publicVision bodilyMedium : F → Prop)
    (naturallyBodied assumesFor : E → F → Prop)
    (testimony : publicVision appearance)
    (perception : ∀ a, publicVision a → bodilyMedium a)
    (alternatives : ∀ a, bodilyMedium a → naturallyBodied visitor a ∨ assumesFor visitor a)
    (separate : ∀ a, ¬ naturallyBodied visitor a)
    : assumesFor visitor appearance := by
  rcases alternatives appearance (perception appearance testimony) with own | taken
  · exact (separate appearance own).elim
  · exact taken

/-- ST I.51.3. Appearances of living activity. -/
theorem bodily_motion_without_a_vital_operation
    (E : Type)
    (assumedBody : E)
    (outwardSound alive vitalSpeech : E → Prop)
    (outward : outwardSound assumedBody)
    (inanimate : ¬ alive assumedBody)
    (life : ∀ x, vitalSpeech x → alive x)
    : outwardSound assumedBody ∧ ¬ vitalSpeech assumedBody := ⟨outward, fun act => inanimate (life assumedBody act)⟩

/-- ST I.52.1. Angelic place through the application of power. -/
theorem presence_by_power_without_dimensional_contact
    (E F : Type)
    (angel : E)
    (place : F)
    (applies presentAt commensurate : E → F → Prop)
    (hasMagnitude : E → Prop)
    (operation : applies angel place)
    (location : ∀ a l, applies a l → presentAt a l)
    (measure : ∀ a l, commensurate a l → hasMagnitude a)
    (incorporeal : ¬ hasMagnitude angel)
    : presentAt angel place ∧ ¬ commensurate angel place := ⟨location angel place operation, fun h => incorporeal (measure angel place h)⟩

/-- ST I.52.2. A determinate place of immediate action. -/
theorem one_immediate_field_of_angelic_action
    (E F : Type)
    (angel : E)
    (location immediate : E → F → Prop)
    (fieldOf : E → F)
    (action : ∀ a p, location a p → immediate a p)
    (determinate : ∀ a p, immediate a p → p = fieldOf a)
    : ∀ p q, location angel p → location angel q → p = q := fun p q hp hq => (determinate angel p (action angel p hp)).trans (determinate angel q (action angel q hq)).symm

/-- ST I.52.3. Complete immediate causation and one place. -/
theorem uniqueness_of_a_complete_immediate_cause
    (E F : Type)
    (sharesPlace completeCause : E → F → Prop)
    (effectAt : F → F)
    (contact : ∀ a p, sharesPlace a p → completeCause a (effectAt p))
    (uniqueness : ∀ a b x, completeCause a x → completeCause b x → a = b)
    : ∀ a b p, sharesPlace a p → sharesPlace b p → a = b := fun a b p ha hb => uniqueness a b (effectAt p) (contact a p ha) (contact b p hb)

/-- ST I.53.1. Motion as succession in the application of power. -/
theorem successive_applications_yield_local_motion
    (E F T : Type)
    (angel : E)
    (early late : T)
    (region : T → F)
    (applies : E → T → F)
    (moves : E → T → T → Prop)
    (initial : applies angel early = region early)
    (final : applies angel late = region late)
    (distinct : region early ≠ region late)
    (criterion : ∀ a u v, applies a u ≠ applies a v → moves a u v)
    : moves angel early late := by
  apply criterion
  intro stationary
  exact distinct (initial.symm.trans (stationary.trans final))

/-- ST I.53.2. A discrete model for discontinuous change. -/
theorem a_discontinuous_change_can_omit_an_intermediate_place
    (F : Type)
    (start middle finish : F)
    (atStep : Bool → F)
    (initial : atStep false = start)
    (final : atStep true = finish)
    (intervening : middle ≠ start ∧ middle ≠ finish)
    : (∃ i, atStep i = start) ∧ (∃ j, atStep j = finish) ∧ ¬ ∃ k, atStep k = middle := by
  refine ⟨⟨false, initial⟩, ⟨true, final⟩, ?_⟩
  rintro ⟨k, h⟩
  cases k with
  | false => exact intervening.1 (h.symm.trans initial)
  | true => exact intervening.2 (h.symm.trans final)

/-- ST I.53.3. Two instants even in discontinuous motion. -/
theorem two_diverse_places_require_distinct_instants
    (F T : Type)
    (old new : F)
    (last first : T)
    (position : T → F)
    (before : position last = old)
    (after : position first = new)
    (different : old ≠ new)
    : last ≠ first := fun eq => different (before.symm.trans ((congrArg position eq).trans after))

end Aquinas.Prima
