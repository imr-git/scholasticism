import Scholasticism.Aquinas.AngelicEnd

namespace Aquinas.Prima

/-- ST I.65.1. Visible and invisible creation. -/
theorem visible_beings_share_the_first_good_source
    (E : Type)
    (god : E)
    (visible existsFromFirst : E → Prop)
    (hasBeing : E → Prop)
    (madeBy : E → E → Prop)
    (manifest : ∀ x, visible x → hasBeing x)
    (universality : ∀ x, hasBeing x → existsFromFirst x)
    (creation : ∀ x, existsFromFirst x → madeBy god x)
    : ∀ x, visible x → madeBy god x := fun x seen => creation x (universality x (manifest x seen))

/-- ST I.65.2. Bodily things belong to the intended whole. -/
theorem corporeal_creation_has_an_intended_final_good
    (E F : Type)
    (god : F)
    (bodily : E → Prop)
    (contribution : E → F)
    (perfectsWhole : F → Prop)
    (orderedTo : F → F → Prop)
    (part : ∀ x, bodily x → perfectsWhole (contribution x))
    (endOfWhole : ∀ c, perfectsWhole c → orderedTo c god)
    : ∀ x, bodily x → orderedTo (contribution x) god := fun x body => endOfWhole (contribution x) (part x body)

/-- ST I.65.3. The immediate creator of bodily substance. -/
theorem a_creator_of_matter_must_be_the_first_cause
    (E F : Type)
    (god : E)
    (body : F)
    (creates suppliesAllBeing : E → F → Prop)
    (universal : ∀ a x, creates a x → suppliesAllBeing a x)
    (unique : ∀ a x, suppliesAllBeing a x → a = god)
    (production : ∃ a, creates a body)
    : creates god body := by
  obtain ⟨a, source⟩ := production
  have same := unique a body (universal a body source)
  exact same ▸ source

/-- ST I.65.4. Secondary formation and the divine exemplar. -/
theorem natural_agents_bring_potential_forms_to_act
    (E F : Type)
    (agent : E)
    (form : F)
    (causesActual inducesFromPotential : E → F → Prop)
    (explainsOrder : F → Prop)
    (education : inducesFromPotential agent form)
    (change : ∀ a f, inducesFromPotential a f → causesActual a f)
    (exemplar : ∀ f, (∃ a, causesActual a f) → explainsOrder f)
    : causesActual agent form ∧ explainsOrder form := by
  have natural := change agent form education
  exact ⟨natural, exemplar form ⟨agent, natural⟩⟩

/-- ST I.66.1. Two meanings of formless matter. -/
theorem absolutely_formless_matter_cannot_exist_earlier
    (E T : Type)
    (matter : E)
    (existsAt hasAnyForm : E → T → Prop)
    (actuality : ∀ x t, existsAt x t → hasAnyForm x t)
    : ¬ ∃ t, existsAt matter t ∧ ¬ hasAnyForm matter t := by
  rintro ⟨t, existent, formless⟩
  exact formless (actuality matter t existent)

/-- ST I.66.2. Analogy of matter in ancient cosmology. -/
theorem different_potencies_in_the_two_kinds_of_body
    (E F : Type)
    (heaven element : E)
    (matterOf : E → F)
    (canReceiveSubstantialForm : F → Prop)
    (celestial : ¬ canReceiveSubstantialForm (matterOf heaven))
    (elementary : canReceiveSubstantialForm (matterOf element))
    : matterOf heaven ≠ matterOf element := fun same => celestial (same.symm ▸ elementary)

/-- ST I.66.3. The proposed empyrean heaven. -/
theorem the_empyrean_under_a_particular_reading_of_heaven
    (E : Type)
    (initial starry : E)
    (createdFirst : E → Prop)
    (scripturalReading : createdFirst initial)
    (secondDay : ¬ createdFirst starry)
    : initial ≠ starry := fun eq => secondDay (eq ▸ scripturalReading)

/-- ST I.66.4. Counting time among the first creatures. -/
theorem temporal_priority_requires_a_measure_of_duration
    (E : Type)
    (earlyFormation durationBefore measurable : E → Prop)
    (succession : ∀ x, earlyFormation x → durationBefore x)
    (measure : ∀ x, durationBefore x → measurable x)
    : ∀ x, earlyFormation x → measurable x := fun x earlier => measure x (succession x earlier)

/-- ST I.67.1. The two scopes of light. -/
theorem literal_light_depends_on_the_scope_of_the_name
    (E : Type)
    (insight : E)
    (visible manifests : E → Prop)
    (literalBroad literalNarrow : E → Prop)
    (mental : manifests insight)
    (immaterial : ¬ visible insight)
    (usage : ∀ x, literalBroad x ↔ manifests x)
    (imposition : ∀ x, literalNarrow x → visible x)
    : literalBroad insight ∧ ¬ literalNarrow insight := ⟨(usage insight).mpr mental, fun narrow => immaterial (imposition insight narrow)⟩

/-- ST I.67.2. A historical argument against classifying light as a body. -/
theorem light_and_air_in_a_common_place
    (E F : Type)
    (light air : E)
    (region : F)
    (occupies : E → F → Prop)
    (body : E → Prop)
    (medium : body air)
    (distinct : light ≠ air)
    (coexistence : occupies light region ∧ occupies air region)
    (exclusion : ∀ a b r, body a → body b → occupies a r → occupies b r → a = b)
    : ¬ body light := fun corporeal => distinct (exclusion light air region corporeal medium coexistence.1 coexistence.2)

/-- ST I.67.3. The classification of illumination. -/
theorem illumination_as_a_natural_quality
    (E : Type)
    (light : E)
    (merelyIntentional substantialForm quality sensible naturallyActive : E → Prop)
    (options : merelyIntentional light ∨ substantialForm light ∨ quality light)
    (effect : naturallyActive light)
    (seen : sensible light)
    (intentional : ∀ x, merelyIntentional x → ¬ naturallyActive x)
    (substance : ∀ x, substantialForm x → ¬ sensible x)
    : quality light := by
  rcases options with image | form | accident
  · exact (intentional light image effect).elim
  · exact (substance light form seen).elim
  · exact accident

/-- ST I.67.4. Light at the beginning of the work of distinction. -/
theorem illumination_and_the_first_day
    (E : Type)
    (day : E)
    (aDay lightPresent : E → Prop)
    (intelligibleLight corporealLight : E → Prop)
    (first : aDay day)
    (visibility : ∀ x, aDay x → lightPresent x)
    (readings : ∀ x, lightPresent x → intelligibleLight x ∨ corporealLight x)
    : lightPresent day ∧ (intelligibleLight day ∨ corporealLight day) := ⟨visibility day first, readings day (visibility day first)⟩

/-- ST I.68.1. Scriptural truth and competing physical readings. -/
theorem discarding_a_reading_contradicted_by_evidence
    (E : Type)
    (scriptural : E)
    (proposes secured refuted admissible : E → Prop)
    (fidelity : secured scriptural)
    (proposal : ∀ x, proposes x → admissible x → ¬ refuted x)
    : secured scriptural ∧ (∀ x, proposes x → refuted x → ¬ admissible x) := ⟨fidelity, fun x p evidence claim => proposal x p claim evidence⟩

/-- ST I.68.2. Waters above the firmament. -/
theorem the_waters_above_and_the_identity_of_the_firmament
    (E F : Type)
    (firmament : E)
    (upperWaters : F)
    (above : F → E → Prop)
    (airy starry : E → Prop)
    (textual : above upperWaters firmament)
    (readings : airy firmament ∨ starry firmament)
    : (airy firmament ∧ above upperWaters firmament) ∨ (starry firmament ∧ above upperWaters firmament) := readings.elim (fun air => Or.inl ⟨air, textual⟩) (fun stars => Or.inr ⟨stars, textual⟩)

/-- ST I.68.3. Division of waters. -/
theorem a_division_between_two_regions_of_water
    (E F : Type)
    (sky : E)
    (upper lower : F)
    (above below : F → E → Prop)
    (high : above upper sky)
    (low : below lower sky)
    (incompatible : ∀ x y, above x y → ¬ below x y)
    : upper ≠ lower := fun same => incompatible lower sky (same ▸ high) low

/-- ST I.68.4. One heaven and many heavens. -/
theorem one_heaven_and_several_regions
    (E F : Type)
    (regionA regionB : E)
    (whole : F)
    (belongs : E → F → Prop)
    (commonName : F → Prop)
    (unity : belongs regionA whole ∧ belongs regionB whole)
    (plurality : regionA ≠ regionB)
    (sense : commonName whole)
    : commonName whole ∧ (∃ a b, a ≠ b ∧ belongs a whole ∧ belongs b whole) := ⟨sense, ⟨regionA, regionB, plurality, unity⟩⟩

end Aquinas.Prima
