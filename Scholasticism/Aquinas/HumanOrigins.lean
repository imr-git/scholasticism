import Scholasticism.Aquinas.ReflectiveKnowledge

namespace Aquinas.Prima

/-- ST I.90.1. The soul and the divine substance. -/
theorem a_potential_intellect_cannot_share_the_divine_substance
    (E : Type)
    (soul god : E)
    (sometimesPotential : E → Prop)
    (ofSubstance : E → E → Prop)
    (learning : sometimesPotential soul)
    (pureAct : ¬ sometimesPotential god)
    (essential : ∀ x y, ofSubstance x y → (sometimesPotential x ↔ sometimesPotential y))
    : ¬ ofSubstance soul god := fun same => pureAct ((essential soul god same).mp learning)

/-- ST I.90.2. Creation of the individual rational soul. -/
theorem a_subsistent_soul_comes_to_be_without_preexisting_matter
    (E : Type)
    (soul : E)
    (produced generatedBodily transformedSpiritually created : E → Prop)
    (begins : produced soul)
    (alternatives : ∀ x, produced x → generatedBodily x ∨ transformedSpiritually x ∨ created x)
    (incorporeal : ¬ generatedBodily soul)
    (noSpiritualMatter : ¬ transformedSpiritually soul)
    : created soul := ((alternatives soul begins).resolve_left incorporeal).resolve_left noSpiritualMatter

/-- ST I.90.3. The immediate creator of the soul. -/
theorem the_soul_has_no_created_maker_as_intermediate_creator
    (E F : Type)
    (god : E)
    (soul : F)
    (produces creates : E → F → Prop)
    (production : ∃ x, produces x soul)
    (mode : ∀ x, produces x soul → creates x soul)
    (firstCause : ∀ x y, creates x y → x = god)
    : produces god soul ∧ (∀ x, produces x soul → x = god) := by
  obtain ⟨x, h⟩ := production
  have only := fun y hy => firstCause y soul (mode y hy)
  exact ⟨only x h ▸ h, only⟩

/-- ST I.90.4. The soul’s natural perfection at its institution. -/
theorem initial_integrity_excludes_the_souls_creation_in_isolation
    (E : Type)
    (soul : E)
    (initiallyPerfect naturallyEmbodied madeApart : E → Prop)
    (institution : initiallyPerfect soul)
    (union : naturallyEmbodied soul)
    (incompleteness : ∀ x, naturallyEmbodied x → madeApart x → ¬ initiallyPerfect x)
    : ¬ madeApart soul := fun h => incompleteness soul union h institution

/-- ST I.91.1. The earth and water of Genesis. -/
theorem the_mixture_called_slime_contains_earth_and_water
    (E : Type)
    (material : E)
    (earthy watery mixed lowerElementsAbundant calledSlime : E → Prop)
    (abundance : lowerElementsAbundant material)
    (composition : ∀ x, lowerElementsAbundant x → earthy x ∧ watery x)
    (bodyMixture : mixed material)
    (termRule : ∀ x, mixed x → earthy x → watery x → calledSlime x)
    : calledSlime material := termRule material bodyMixture (composition material abundance).1 (composition material abundance).2

/-- ST I.91.2. First formation and ordinary generation. -/
theorem the_first_human_body_lacks_a_prior_human_generator
    (E : Type)
    (firstBody : E)
    (ordinaryGeneration directlyFormed : E → Prop)
    (priorOfKind : E → E → Prop)
    (alternatives : ordinaryGeneration firstBody ∨ directlyFormed firstBody)
    (generation : ∀ b, ordinaryGeneration b → ∃ p, priorOfKind p b)
    (first : ∀ p, ¬ priorOfKind p firstBody)
    : directlyFormed firstBody := alternatives.resolve_left (fun h => (generation firstBody h).elim (fun p prior => first p prior))

/-- ST I.91.3. The measure of fitting bodily organization. -/
theorem the_best_arrangement_is_relative_to_form_and_operation
    (E F : Type)
    (humanBody : E)
    (rationalActivity : F)
    (proximateEnd : E → F)
    (fittedFor : E → F → Prop)
    (wiselyFormed : E → Prop)
    (art : wiselyFormed humanBody)
    (purpose : proximateEnd humanBody = rationalActivity)
    (design : ∀ b, wiselyFormed b → fittedFor b (proximateEnd b))
    : fittedFor humanBody rationalActivity := purpose ▸ design humanBody art

/-- ST I.91.4. Reply 1. Divine hands and the image. -/
theorem divine_workmanship_is_shared_by_humankind_and_the_heavens
    (E : Type)
    (human heavens : E)
    (divineWork bearsImage : E → Prop)
    (sky : divineWork heavens)
    (image : bearsImage human)
    (celestial : ¬ bearsImage heavens)
    : ¬ (∀ x, divineWork x → bearsImage x) ∧ bearsImage human := ⟨fun allWork => celestial (allWork heavens sky), image⟩

/-- ST I.91.4. Reply 2. The plural of divine persons. -/
theorem let_us_make_and_the_scope_of_creative_authorship
    (E : Type)
    (participant angel : E → Prop)
    (divinePerson : E → Prop)
    (pluralReading : ∀ x, participant x → divinePerson x)
    (distinction : ∀ x, angel x → ¬ divinePerson x)
    : ∀ x, angel x → ¬ participant x := fun x isAngel named => distinction x isAngel (pluralReading x named)

/-- ST I.91.4. Reply 3. The breath as explanatory of formation. -/
theorem the_living_soul_clause_identifies_the_breath_as_animation
    (E : Type)
    (breath : E)
    (explainsAnimalLife mereGiftOfSpirit animates : E → Prop)
    (paul : explainsAnimalLife breath)
    (rival : ∀ x, mereGiftOfSpirit x → ¬ explainsAnimalLife x)
    (reading : animates breath ∨ mereGiftOfSpirit breath)
    : animates breath := reading.resolve_right (fun h => rival breath h paul)

/-- ST I.91.4. Reply 4. Life manifest in the face. -/
theorem the_sensible_organs_explain_the_narrative_reference_to_the_face
    (E : Type)
    (face : E)
    (sensesLocated lifeManifest narrativelyNamed : E → Prop)
    (senses : sensesLocated face)
    (appearance : ∀ p, sensesLocated p → lifeManifest p)
    (wording : ∀ p, lifeManifest p → narrativelyNamed p)
    : narrativelyNamed face := wording face (appearance face senses)

/-- ST I.91.4. Reply 5. The soul and the sixth day. -/
theorem simultaneous_six_days_place_the_soul_at_the_sixth
    (E F : Type)
    (firstDay sixthDay : E)
    (timeOf : E → F)
    (soulAt : F → Prop)
    (together : timeOf firstDay = timeOf sixthDay)
    (withAngels : soulAt (timeOf firstDay))
    : soulAt (timeOf sixthDay) := together ▸ withAngels

/-- ST I.92.1. The help named in Genesis. -/
theorem generation_as_a_shared_task_in_the_genesis_reading
    (E F : Type)
    (man woman : E)
    (generation : F)
    (contributes : E → F → Prop)
    (sharedTask : F → Prop)
    (male : contributes man generation)
    (female : contributes woman generation)
    (distinct : man ≠ woman)
    (collaboration : ∀ f x y, contributes x f → contributes y f → x ≠ y → sharedTask f)
    : sharedTask generation := collaboration generation man woman male female distinct

/-- ST I.92.2. The first pair’s lasting union. -/
theorem origin_from_a_spouse_as_a_sign_of_enduring_union
    (E : Type)
    (pair : E)
    (sharedOrigin attachment lastingAssociation : E → Prop)
    (formation : sharedOrigin pair)
    (kinship : ∀ p, sharedOrigin p → attachment p)
    (marriage : ∀ p, attachment p → lastingAssociation p)
    : lastingAssociation pair := marriage pair (kinship pair formation)

/-- ST I.92.3. The symbolism of the rib. -/
theorem the_side_signifies_companionship_in_the_rib_reading
    (E F : Type)
    (head foot side : E)
    (domination servitude companionship : F)
    (signifies : E → F)
    (headSign : signifies head = domination)
    (footSign : signifies foot = servitude)
    (ribSign : signifies side = companionship)
    (limits : companionship ≠ domination ∧ companionship ≠ servitude)
    : signifies side ≠ signifies head ∧ signifies side ≠ signifies foot := by simpa only [ribSign, headSign, footSign] using limits

/-- ST I.92.4. Formation from the rib and the instituted natural order. -/
theorem formation_from_a_rib_exceeds_the_assumed_mode_of_generation
    (E : Type)
    (rib : E)
    (naturalMatter naturalProduction extraordinaryWork : E → Prop)
    (material : ¬ naturalMatter rib)
    (restriction : ∀ m, naturalProduction m → naturalMatter m)
    (formation : naturalProduction rib ∨ extraordinaryWork rib)
    : extraordinaryWork rib := formation.resolve_left (fun h => material (restriction rib h))

end Aquinas.Prima
