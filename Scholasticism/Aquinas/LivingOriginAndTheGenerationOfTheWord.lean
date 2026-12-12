import Scholasticism.Aquinas.OriginWithinAnIntellectualAgent

namespace Aquinas.Prima

/-- ST I. 27.2, arg. 1 Generation and corruption. -/
theorem material_generation_excludes_a_divine_instance_if_it_is_taken_as_the_only_kind_of_generation
    (Kind : Type)
    (generated materialChange divine : Kind → Prop)
    (reading : ∀ p, generated p → materialChange p)
    (simplicity : ∀ p, divine p → ¬ materialChange p)
    : ¬ (∃ p, divine p ∧ generated p) := by
  rintro ⟨p,h,g⟩
  exact simplicity _ h (reading _ g)

/-- ST I. 27.2, arg. 2 The human comparison. -/
theorem the_analogy_with_a_human_word_carries_over_its_nonfiliation_only_under_a_uniformity_assumption
    (Kind : Type)
    (humanWord divineWord : Kind)
    (intellectual begotten : Kind → Prop)
    (words : intellectual humanWord ∧ intellectual divineWord)
    (human : ¬ begotten humanWord)
    (uniform : ∀ p q, intellectual p → intellectual q → (begotten p ↔ begotten q))
    : ¬ begotten divineWord := fun h => human ((uniform _ _ words.1 words.2).mpr h)

/-- ST I. 27.2, arg. 3 Receiving being from another. -/
theorem from_the_generator_does_not_exclude_subsistence_unless_received_being_requires_a_substrate
    (Kind : Type)
    (born fromAnother inSubject subsistent : Kind → Prop)
    (origin : ∀ p, born p → fromAnother p)
    (transfer : ∀ p, fromAnother p → inSubject p)
    (dependence : ∀ p, inSubject p → ¬ subsistent p)
    : (∀ p, born p → ¬ subsistent p) ∧ ¬ (∃ p, born p ∧ subsistent p) := by
  have n : ∀ p, born p → ¬ subsistent p := fun p h => dependence _ (transfer _ (origin p h))
  exact ⟨n,fun ex => by obtain ⟨p,h,s⟩ := ex; exact n p h s⟩

/-- ST I. 27.2, s. c. The psalmist’s today. -/
theorem the_eternal_today_reading_of_the_psalm_precludes_a_stage_at_which_the_son_is_still_to_be_begotten
    (Kind : Type)
    (isSon born : Kind → Prop)
    (beforeCompletion : Kind → Prop)
    (eternal : ∀ t, isSon t)
    (sonship : ∀ t, isSon t → born t)
    (pending : ∀ t, beforeCompletion t → ¬ born t)
    : (∀ t, born t) ∧ ¬ (∃ t, beforeCompletion t) := by
  have h := Lombard.eternal_generation_excludes_an_unfinished_birth isSon born eternal sonship
  exact ⟨h.1,fun ex => by obtain ⟨t,n⟩ := ex; exact pending t n (h.1 t)⟩

/-- ST I. 27.2, co. Hair, a worm, and an offspring of the same kind. -/
theorem living_origin_and_kind_specific_likeness_supply_the_test_that_hair_and_generic_resemblance_do_not_meet
    (Kind : Type)
    (hair worm child : Kind)
    (fromLiving isLiving genericLike sameKind offspring : Kind → Prop)
    (examples : fromLiving hair ∧ ¬ isLiving hair)
    (genusOnly : genericLike worm ∧ ¬ sameKind worm)
    (proper : ∀ p, offspring p → isLiving p ∧ sameKind p)
    (childCase : offspring child)
    : (¬ offspring hair ∧ ¬ offspring worm) ∧ (isLiving child ∧ sameKind child) ∧ ¬ (∀ p, genericLike p → offspring p) := by
  have n : ¬ offspring worm := fun h => genusOnly.2 (proper _ h).2
  exact ⟨⟨fun h => examples.2 (proper _ h).1,n⟩,proper _ childCase,fun r => n (r _ genusOnly.1)⟩

/-- ST I. 27.2, co. The Word as Son. -/
theorem intelligible_proceeding_qualifies_as_living_generation_when_the_word_lives_by_the_same_nature
    (Kind : Type)
    (word : Kind)
    (livingFrom expresses sharesNature generation changes : Kind → Prop)
    (life : livingFrom word)
    (likeness : expresses word)
    (nature : sharesNature word)
    (definitionOfFiliation : ∀ p, livingFrom p → expresses p → sharesNature p → generation p)
    (pureAct : ¬ changes word)
    : generation word ∧ ¬ changes word ∧ ¬ (∀ p, generation p → changes p) := by
  have h := the_word_proceeds_by_generation Kind word livingFrom expresses sharesNature generation life likeness nature definitionOfFiliation
  exact ⟨h,pureAct,fun r => pureAct (r _ h)⟩

/-- ST I. 27.2, ad 1 The first sense falls away. -/
theorem excluding_change_from_potential_life_establishes_only_the_absence_of_material_generation
    (Kind : Type)
    (word : Kind)
    (fromPotency materialBirth vitalOrigin : Kind → Prop)
    (pure : ¬ fromPotency word)
    (material : ∀ p, materialBirth p → fromPotency p)
    (life : vitalOrigin word)
    : ¬ materialBirth word ∧ ¬ (∀ p, vitalOrigin p → materialBirth p) := by
  have n : ¬ materialBirth word := fun h => pure (material _ h)
  exact ⟨n,fun r => n (r _ life)⟩

/-- ST I. 27.2, ad 2 Conception in Proverbs and in human thought. -/
theorem wisdoms_conception_language_and_the_human_concept_share_likeness_while_filiation_additionally_requires_nature
    (Kind : Type)
    (humanWord divineWord : Kind)
    (likeness oneNature begotten : Kind → Prop)
    (human : likeness humanWord ∧ ¬ oneNature humanWord)
    (divine : likeness divineWord ∧ oneNature divineWord)
    (criterion : ∀ w, begotten w ↔ likeness w ∧ oneNature w)
    : (likeness humanWord ∧ likeness divineWord) ∧ ¬ begotten humanWord ∧ begotten divineWord := ⟨⟨human.1,divine.1⟩,fun h => human.2 ((criterion _).mp h).2,(criterion _).mpr divine⟩

/-- ST I. 27.2, ad 3 Receiving from and receiving in. -/
theorem the_origin_of_a_subsistent_person_and_the_reception_of_a_form_in_a_substrate_have_different_requirements
    (Person Kind : Type)
    (father son whole : Person)
    (nature : Person → Kind)
    (fromPerson : Person → Person → Prop)
    (given inheres : Person → Prop)
    (unity : nature son = nature father)
    (filial : fromPerson son father)
    (unoriginate : ∀ p, ¬ fromPerson father p)
    (created : given whole ∧ ¬ inheres whole)
    : (nature son = nature father ∧ fromPerson son father ∧ ¬ fromPerson father son) ∧ ¬ (∀ x, given x → inheres x) := by
  have h := Lombard.god_from_god_has_directed_personal_reference father son nature fromPerson unity filial unoriginate
  exact ⟨h,fun r => created.2 (r _ created.1)⟩

end Aquinas.Prima
