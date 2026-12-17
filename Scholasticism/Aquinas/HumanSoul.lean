import Scholasticism.Aquinas.SixDays

namespace Aquinas.Prima

/-- ST I.75.1. First principle of life. -/
theorem a_body_is_not_the_first_principle_of_life_as_body
    (E : Type)
    (soul stone : E)
    (corporeal lives firstPrinciple : E → Prop)
    (first : firstPrinciple soul)
    (stoneBody : corporeal stone)
    (lifeless : ¬ lives stone)
    (asBody : ∀ x, firstPrinciple x → corporeal x → ∀ y, corporeal y → lives y)
    : ¬ corporeal soul := fun body => lifeless (asBody soul first body stone stoneBody)

/-- ST I.75.2. Knowing bodily natures and having a subsistent operation. -/
theorem unrestricted_intellection_and_subsistence
    (E F : Type)
    (soul : E)
    (bodily organBound operatesApart subsists : E → Prop)
    (knows : E → F → Prop)
    (range : ∀ f, knows soul f)
    (determinate : ∀ x, bodily x ∨ organBound x → ∃ f, ¬ knows x f)
    (exercise : ∀ x, ¬ organBound x → operatesApart x)
    (being : ∀ x, operatesApart x → subsists x)
    : ¬ bodily soul ∧ subsists soul := by
  have unrestricted : ¬ (bodily soul ∨ organBound soul) := fun h => (determinate soul h).elim (fun f fails => fails (range f))
  exact ⟨fun h => unrestricted (Or.inl h), being soul (exercise soul (fun h => unrestricted (Or.inr h)))⟩

/-- ST I.75.3. Sensitive operations and subsistence. -/
theorem the_brute_soul_lacks_an_independent_operation
    (E F : Type)
    (soul : E)
    (subsists : E → Prop)
    (performs requiresOrgan : E → F → Prop)
    (operation : ∀ x, subsists x → ∃ f, performs x f ∧ ¬ requiresOrgan x f)
    (sensory : ∀ f, performs soul f → requiresOrgan soul f)
    : ¬ subsists soul := fun h => (operation soul h).elim (fun f ⟨works, apart⟩ => apart (sensory f works))

/-- ST I.75.4. The subject who senses. -/
theorem the_subject_of_sensation_is_more_than_the_soul_alone
    (E F : Type)
    (person soul : E)
    (sight : F)
    (carries : E → F → Prop)
    (personSees : carries person sight)
    (soulAlone : ¬ carries soul sight)
    : person ≠ soul := fun same => soulAlone (same ▸ personSees)

/-- ST I.75.5. The mode in which an intellect receives a form. -/
theorem universal_reception_excludes_material_composition
    (E F : Type)
    (intellect : E)
    (stoneForm : F)
    (composed : E → Prop)
    (received individuated universalMode : E → F → Prop)
    (knowing : received intellect stoneForm)
    (universal : universalMode intellect stoneForm)
    (matter : ∀ x f, composed x → received x f → individuated x f)
    (restriction : ∀ x f, individuated x f → ¬ universalMode x f)
    : ¬ composed intellect := fun mat => restriction intellect stoneForm (matter intellect stoneForm mat knowing) universal

/-- ST I.75.6. A subsistent form and the two modes of corruption. -/
theorem two_modes_of_corruption_are_excluded_for_a_subsistent_form
    (E : Type)
    (soul : E)
    (perSe perAccidens corruptible subsists pureForm losesForm : E → Prop)
    (division : ∀ x, corruptible x → perSe x ∨ perAccidens x)
    (selfStanding : subsists soul)
    (dependence : ∀ x, subsists x → ¬ perAccidens x)
    (formAlone : pureForm soul)
    (separation : ∀ x, perSe x → losesForm x)
    (identity : ∀ x, pureForm x → ¬ losesForm x)
    : ¬ corruptible soul := fun h => (division soul h).elim (fun direct => identity soul formAlone (separation soul direct)) (dependence soul selfStanding)

/-- ST I.75.7. Human souls and angels differ in species. -/
theorem essential_orientation_to_a_body_distinguishes_soul_from_angel
    (E : Type)
    (soul angel : E)
    (sameSpecies : E → E → Prop)
    (fitsBody : E → Prop)
    (embodiedNature : fitsBody soul)
    (separateNature : ¬ fitsBody angel)
    (commonNature : ∀ x y, sameSpecies x y → (fitsBody x ↔ fitsBody y))
    : ¬ sameSpecies soul angel := fun h => separateNature ((commonNature soul angel h).mp embodiedNature)

/-- ST I.76.1. The intellectual principle as form of this human being. -/
theorem the_principle_by_which_this_person_understands_is_form
    (E F : Type)
    (person intellect : E)
    (thinking : F)
    (acts : E → F → Prop)
    (firstBy : E → F → E)
    (informs : E → E → Prop)
    (understands : acts person thinking)
    (principle : firstBy person thinking = intellect)
    (actuality : ∀ x f, acts x f → informs (firstBy x f) x)
    : informs intellect person := by simpa only [principle] using actuality person thinking understands

/-- ST I.76.2. Two persons thinking of the same nature. -/
theorem distinct_acts_of_thinking_exclude_one_intellect_for_all
    (E F G : Type)
    (plato socrates : E)
    (intellectOf : E → F)
    (actOf : E → G)
    (principalOperation : F → G)
    (personalActs : actOf plato ≠ actOf socrates)
    (sameObject : ∀ x, actOf x = principalOperation (intellectOf x))
    : intellectOf plato ≠ intellectOf socrates := fun h => personalActs ((sameObject plato).trans ((congrArg principalOperation h).trans (sameObject socrates).symm))

/-- ST I.76.3. One soul exercising several grades of life. -/
theorem one_intellective_soul_suffices_for_lower_vital_powers
    (E F : Type)
    (intellective sensitive nutritive : E)
    (exercises : E → F → Prop)
    (includesPower : E → E → Prop)
    (animal : includesPower intellective sensitive)
    (plant : includesPower sensitive nutritive)
    (retention : ∀ x y f, includesPower x y → exercises y f → exercises x f)
    : (∀ f, exercises sensitive f → exercises intellective f) ∧ (∀ f, exercises nutritive f → exercises intellective f) := ⟨fun f h => retention intellective sensitive f animal h, fun f h => retention intellective sensitive f animal (retention sensitive nutritive f plant h)⟩

/-- ST I.76.4. Substantial form and qualification of an existing subject. -/
theorem a_prior_substantial_form_would_make_the_soul_accidental
    (E : Type)
    (soul : E)
    (priorForm actualBefore givesUnqualifiedBeing substantial : E → Prop)
    (source : substantial soul)
    (substantialBeing : ∀ f, substantial f → givesUnqualifiedBeing f)
    (prior : ∀ f, priorForm f → actualBefore f)
    (already : ∀ f, actualBefore f → ¬ givesUnqualifiedBeing f)
    : ¬ priorForm soul := fun h => already soul (prior soul h) (substantialBeing soul source)

/-- ST I.76.5. Bodily organization and the sense of touch. -/
theorem the_human_body_is_fitted_to_knowledge_through_sense
    (E : Type)
    (humanBody : E)
    (learnsFromSense requiresTouch needsMean : E → Prop)
    (manner : learnsFromSense humanBody)
    (organic : ∀ x, learnsFromSense x → requiresTouch x)
    (receptive : ∀ x, requiresTouch x → needsMean x)
    : needsMean humanBody := receptive humanBody (organic humanBody manner)

/-- ST I.76.6. Accidents presuppose substantial existence. -/
theorem an_accident_cannot_mediate_the_first_substantial_actuality
    (E : Type)
    (matter : E)
    (interposed alreadyActual awaitsFirst : E → Prop)
    (initial : awaitsFirst matter)
    (accidentalSubject : ∀ x, interposed x → alreadyActual x)
    (priority : ∀ x, awaitsFirst x → ¬ alreadyActual x)
    : ¬ interposed matter := fun h => priority matter initial (accidentalSubject matter h)

/-- ST I.76.7. Union as form and matter. -/
theorem formal_union_requires_no_intermediate_body
    (E : Type)
    (soul body : E)
    (informs mediated : E → E → Prop)
    (intermediate : E → E → E → Prop)
    (formal : informs soul body)
    (proposed : ∀ x y, mediated x y → ∃ z, intermediate z x y)
    (immediate : ∀ x y z, informs x y → ¬ intermediate z x y)
    : ¬ mediated soul body := fun h => (proposed soul body h).elim (fun z middle => immediate soul body z formal middle)

/-- ST I.76.8. The soul’s essence and its powers in the bodily parts. -/
theorem whole_essence_in_a_part_does_not_require_every_power
    (E F : Type)
    (eye ear : E)
    (vision : F)
    (livingPart essencePresent : E → Prop)
    (organFor : E → F → Prop)
    (organs : livingPart eye ∧ livingPart ear)
    (substantial : ∀ p, livingPart p → essencePresent p)
    (sight : organFor eye vision)
    (hearing : ¬ organFor ear vision)
    : essencePresent eye ∧ essencePresent ear ∧ organFor eye vision ∧ ¬ (∀ p, livingPart p → organFor p vision) := ⟨substantial eye organs.1, substantial ear organs.2, sight, fun every => hearing (every ear organs.2)⟩

end Aquinas.Prima
