import Scholasticism.Aquinas.PersonalUnion
import Scholasticism.Aquinas.PartsAndFirstCause

namespace Aquinas.CreedAndTheUnityOfNatures

/-- III.2.1 arg. 1, s.c. and ad 1. A common subsisting bearer is compatible with a difference of natures. The proposed inference from Cyril requires that all natures of a single bearer be identical. Chalcedon supplies a counterinstance. The Fifth Council reads Cyril’s expression of personal union accordingly. -/
theorem a_single_subsisting_word_does_not_identify_the_natures_he_bears {Bearer Essence : Type}
    (word : Bearer)
    (divine human : Essence)
    (bears : Bearer → Essence → Prop)
    (eternal : bears word divine)
    (assumption : bears word human)
    (preserved : divine ≠ human) :
    (∃ b, bears b divine ∧ bears b human) ∧ ¬ (∀ b n m, bears b n → bears b m → n = m) := by
  exact ⟨⟨word,eternal,assumption⟩,fun collapse => preserved (collapse _ _ _ eternal assumption)⟩

/-- III.2.1 arg. 2. The fuller objection separates the creed’s analogy of one subject from the extension to one nature. The extension follows if every matched example preserves substantial composition. The reply denies precisely this extra premise once the two cases differ in formal constitution. -/
theorem the_creeds_analogy_needs_an_extra_premise_to_transport_formal_composition {Case : Type}
    (human christ : Case)
    (singleBearer combinedEssence : Case → Prop)
    (likeInSubject : Case → Case → Prop)
    (creed : singleBearer human ∧ singleBearer christ ∧ likeInSubject human christ)
    (animation : combinedEssence human)
    (distinct : ¬ combinedEssence christ) :
    (singleBearer human ∧ singleBearer christ) ∧ ¬ (∀ a b, likeInSubject a b → combinedEssence a → combinedEssence b) := by
  exact ⟨⟨creed.1,creed.2.1⟩,fun extend => distinct (extend _ _ creed.2.2 animation)⟩

/-- III.2.1 co. and ad 2. Apply I.3.8 to the proposed bodily form and to the material alternative. A finite human soul can perfect its body by informing it. To make divinity do so in the same manner would assign to the First a constituent role dependent on a prior actuality. -/
theorem a_formal_constituent_would_require_a_prior_principle_that_the_word_excludes {Entity : Type}
    (word soul : Entity)
    (material formedPart potency participates : Entity → Prop)
    (prior : Entity → Entity → Prop)
    (matter : ∀ x, material x → potency x)
    (actFirst : ∀ x, potency x → ∃ a, prior a x)
    (formRule : ∀ x, formedPart x → participates x)
    (essenceFirst : ∀ x, participates x → ∃ a, prior a x)
    (first : ¬ ∃ a, prior a word)
    (animates : formedPart soul) :
    ¬ material word ∧ ¬ formedPart word ∧ soul ≠ word := by
  have excluded := Aquinas.PartsAndFirstCause.firstness_excludes_material_and_participated_formal_constituency word material formedPart potency participates prior matter actFirst formRule essenceFirst first
  exact ⟨excluded.1,excluded.2,fun e => excluded.2 (e ▸ animates)⟩

/-- III.2.1 arg. 3 and ad 3. The objection infers conversion from reciprocal denominations. Damascene reads deified as belonging to the Word. A characteristic preserved in the flesh and absent from the divine nature witnesses the continuing difference. -/
theorem a_preserved_characteristic_blocks_the_inference_from_deified_flesh_to_conversion {Essence Person : Type}
    (flesh divine : Essence)
    (word : Person)
    (proper : Essence → Prop)
    (belongs : Essence → Person → Prop)
    (deified incarnate : Essence → Prop)
    (ofWord : belongs flesh word)
    (names : (belongs flesh word → deified flesh) ∧ (belongs flesh word → incarnate divine))
    (retained : proper flesh)
    (difference : ¬ proper divine) :
    (deified flesh ∧ incarnate divine) ∧ flesh ≠ divine ∧ ¬ (∀ x y, deified x → incarnate y → x = y) := by
  have d := names.1 ofWord
  have i := names.2 ofWord
  have ne : flesh ≠ divine := fun h => difference (h ▸ retained)
  exact ⟨⟨d,i⟩,ne,fun rule => ne (rule _ _ d i)⟩

/-- III.2.1 co. A heap can lack the order of the house. In both cases distinct stones can remain actual. Arrangement does not make them numerically one. Furthermore the configuration of the house has an artisan as its source, where the alleged new nature needs an intrinsic principle. -/
theorem order_preserves_the_actual_stones_while_art_gives_the_house_its_configuration {Part Whole : Type}
    (stone timber : Part)
    (house : Whole)
    (actualIn : Part → Whole → Prop)
    (artificial intrinsic : Whole → Prop)
    (materials : actualIn stone house ∧ actualIn timber house)
    (several : stone ≠ timber)
    (craft : artificial house)
    (origin : ∀ w, artificial w → ¬ intrinsic w) :
    (∃ x y, actualIn x house ∧ actualIn y house ∧ x ≠ y) ∧ ¬ intrinsic house := by
  exact ⟨⟨stone,timber,materials.1,materials.2,several⟩,origin _ craft⟩

/-- III.2.1 co. Genuine mixture introduces a third kind, losing likeness in species to both parents. If the smaller ingredient disappears into the larger, as a drop of water into a vessel of wine, only the dominant species remains. The maternal consubstantiality also rules out this second proposal. -/
theorem a_mixture_or_an_overwhelming_ingredient_fails_one_of_the_two_kinships {Essence : Type}
    (result father mother : Essence)
    (mixed overwhelmed : Prop)
    (newKind : mixed → result ≠ father ∧ result ≠ mother)
    (dominates : overwhelmed → result = father)
    (distinct : father ≠ mother)
    (motherhood : result = mother) :
    ¬ mixed ∧ ¬ overwhelmed := by
  have noMix := Aquinas.PersonalUnion.mixture_loses_consubstantiality result father mother mixed newKind (Or.inr motherhood)
  exact ⟨noMix,fun h => distinct ((dominates h).symm.trans motherhood)⟩

/-- III.2.1 co. The proposed new specific account is communicable. Two distinct possible bearers instantiating it would each qualify as Christ if the specific account sufficed. The argument concerns communicability and does not infer that another incarnation actually occurred. -/
theorem a_communicable_third_species_would_allow_distinct_possible_bearers_of_christhood {PossibleSubject : Type}
    (first second : PossibleSubject)
    (hasKind isChrist : PossibleSubject → Prop)
    (distinct : first ≠ second)
    (instances : hasKind first ∧ hasKind second)
    (sufficient : ∀ x, hasKind x → isChrist x) :
    (isChrist first ∧ isChrist second) ∧ ¬ (∀ x y, isChrist x → isChrist y → x = y) := by
  obtain ⟨one,two⟩ := instances
  exact ⟨⟨sufficient _ one,sufficient _ two⟩,fun unique => distinct (unique _ _ (sufficient _ one) (sufficient _ two))⟩

/-- III.2.1 arg. 1–3. Cyril’s expression, the comparison with soul and body, and reciprocal denomination are three different starting points. To argue for a single essence the objectors must respectively read the formula as a claim of composition, extend the comparison to specific constitution, or infer conversion and then unity from the reciprocal names. -/
theorem the_three_objections_reach_one_nature_only_on_their_respective_additional_premises
    (cyrilsFormula commonBearer mutualNames animation merged converts : Prop)
    (cyril : cyrilsFormula)
    (creed : commonBearer)
    (humanExample : animation)
    (damascene : mutualNames) :
    ( (cyrilsFormula → merged) → merged) ∧ ((commonBearer → animation → merged) → merged) ∧ ((mutualNames → converts) → (converts → merged) → merged) := by
  exact ⟨fun gloss => gloss cyril,fun extend => extend creed humanExample,fun names collapse => collapse (names damascene)⟩

end Aquinas.CreedAndTheUnityOfNatures
