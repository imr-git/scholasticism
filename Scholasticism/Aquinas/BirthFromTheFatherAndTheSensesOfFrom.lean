import Scholasticism.Aquinas.WillingAnOriginAndChoosingWhatToMake

namespace Aquinas.Prima

/-- ST I. 41.3, arg. 1 The objector’s two material alternatives. -/
theorem alien_material_and_a_persisting_subject_of_change_would_both_be_excluded_as_the_source_of_the_son
    (Person : Type)
    (father son : Person)
    (alienInSon materialOfFather fromNothing : Prop)
    (different : father ≠ son)
    (pure : ¬ alienInSon)
    (remaining : materialOfFather → father = son)
    (division : alienInSon ∨ materialOfFather ∨ fromNothing)
    : fromNothing ∧ ¬ materialOfFather := by
  have no := fun h => different (remaining h)
  exact ⟨division.elim (fun h => False.elim (pure h)) (fun h => h.resolve_left no),no⟩

/-- ST I. 41.3, arg. 2 The missing alternative in a division. -/
theorem when_material_and_active_are_the_only_available_principles_a_nonsubstrate_essence_would_have_to_be_the_agent
    (Kind : Type)
    (essence : Kind)
    (fromIt material agent : Kind → Prop)
    (division : ∀ x, fromIt x → material x ∨ agent x)
    (noMatter : ¬ material essence)
    (noBegetting : ¬ agent essence)
    : ¬ fromIt essence ∧ ¬ (material essence ∨ agent essence) := by
  have no := fun (h : material essence ∨ agent essence) => h.elim noMatter noBegetting
  exact ⟨fun h => no (division _ h),no⟩

/-- ST I. 41.3, arg. 3 Three statues and one gold. -/
theorem augustines_warning_against_a_common_material_stuff_applies_to_the_son_only_if_every_use_of_from_means_that_kind_of_dependency
    (Kind : Type)
    (personTerm essenceTerm : Kind)
    (denotes : Kind → Kind)
    (materialFrom : Kind → Kind → Prop)
    (sameness : denotes personTerm = denotes essenceTerm)
    (foreignStuff : ∀ a b, materialFrom a b → denotes a ≠ denotes b)
    : ¬ materialFrom personTerm essenceTerm ∧ ¬ (∀ a b, denotes a = denotes b → materialFrom a b) := by
  have no := fun h => foreignStuff _ _ h sameness
  exact ⟨no,fun general => no (general _ _ sameness)⟩

/-- ST I. 41.3, arg. 4 Wisdom’s speech in Sirach. -/
theorem the_argument_from_created_wisdom_depends_on_assigning_both_sayings_to_the_son_under_one_respect
    (Person Kind : Type)
    (son : Person)
    (birthVerse creationVerse : Kind)
    (names : Kind → Person → Prop)
    (appliesCreated : Kind → Prop)
    (created fromNothing : Person → Prop)
    (reading : names birthVerse son ∧ names creationVerse son)
    (words : appliesCreated creationVerse)
    (transfer : ∀ v p, appliesCreated v → names v p → created p)
    (rule : ∀ p, created p → fromNothing p)
    : created son ∧ fromNothing son := by
  have h := transfer _ _ words reading.2
  exact ⟨h,rule _ h⟩

/-- ST I. 41.3, arg. 4 The two prophetic texts. -/
theorem identifying_every_created_spirit_named_in_a_prophet_with_the_holy_spirit_would_assign_creation_to_him
    (Person Kind : Type)
    (holy namedSpirit : Person)
    (prophecy : Kind)
    (speaksOf : Kind → Person → Prop)
    (created : Person → Prop)
    (datum : speaksOf prophecy namedSpirit ∧ created namedSpirit)
    (identification : ∀ x, speaksOf prophecy x → x = holy)
    : created holy ∧ namedSpirit = holy := by
  have e := identification _ datum.1
  exact ⟨e ▸ datum.2,e⟩

/-- ST I. 41.3, s. c. The pledge of equal birth. -/
theorem the_fathers_eternal_communication_of_his_own_nature_excludes_a_later_acquisition_of_equal_deity
    (Kind : Type)
    (eternalBirth equalDeity : Kind → Prop)
    (withoutBeginning : ∀ t, eternalBirth t)
    (communicated : ∀ t, eternalBirth t → equalDeity t)
    : (∀ t, equalDeity t) ∧ ¬ (∃ earlier later, ¬ equalDeity earlier ∧ equalDeity later) := by
  have h := fun t => communicated t (withoutBeginning t)
  exact ⟨h,fun ⟨x,_,no,_⟩ => no (h x)⟩

/-- ST I. 41.3, co. A work does not have its maker as natural father. -/
theorem true_filiation_excludes_production_as_an_artifact_and_so_removes_creation_from_nothing_from_the_personal_origin
    (Person : Type)
    (son : Person)
    (madeFromNothing asArtifact trueSon : Person → Prop)
    (sonship : trueSon son)
    (work : ∀ x, madeFromNothing x → asArtifact x)
    (limit : ∀ x, asArtifact x → ¬ trueSon x)
    : ¬ asArtifact son ∧ ¬ madeFromNothing son := by
  have no := fun h => limit _ h sonship
  exact ⟨no,fun h => no (work _ h)⟩

/-- ST I. 41.3, co. Only-begotten and firstborn among brethren. -/
theorem one_natural_son_and_many_adopted_children_are_compatible_because_their_titles_have_different_grounds
    (Person : Type)
    (son adopted : Person)
    (naturalSon resembles childTitle : Person → Prop)
    (uniqueSon : ∀ p, naturalSon p ↔ p = son)
    (likeness : resembles adopted)
    (titles : ∀ p, naturalSon p ∨ resembles p → childTitle p)
    (different : son ≠ adopted)
    : (naturalSon son ∧ ¬ naturalSon adopted) ∧ (childTitle son ∧ childTitle adopted) ∧ ¬ (∀ p, childTitle p → naturalSon p) := by
  have n := (uniqueSon son).2 rfl
  have no := fun h => different ((uniqueSon adopted).1 h).symm
  have member := titles adopted (Or.inr likeness)
  exact ⟨⟨n,no⟩,⟨titles _ (Or.inl n),member⟩,fun all => no (all _ member)⟩

/-- ST I. 41.3, co. The substance communicated. -/
theorem the_paternal_source_is_left_after_excluding_creation_and_an_alien_nature_and_imparts_the_whole_undivided_nature
    (Kind : Type)
    (source : Kind)
    (fromNothing alien paternal : Prop)
    (partialShare whole : Kind → Prop)
    (alternatives : fromNothing ∨ alien ∨ paternal)
    (naturalSon : ¬ fromNothing)
    (noAlien : ¬ alien)
    (communication : paternal → partialShare source ∨ whole source)
    (indivisibility : ¬ partialShare source)
    : paternal ∧ whole source ∧ ¬ partialShare source := by
  have p := Lombard.excluding_nothing_and_an_alien_source_leaves_the_paternal_source fromNothing alien paternal alternatives naturalSon noAlien
  exact ⟨p,(communication p).resolve_left indivisibility,indivisibility⟩

/-- ST I. 41.3, ad 1 A source of birth need not be its matter. -/
theorem the_unchangeable_paternal_nature_cannot_be_a_subject_receiving_a_new_form_in_generation
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (material changes : Kind → Prop)
    (begottenFrom : Person → Person → Prop)
    (birth : begottenFrom son father)
    (one : nature son = nature father)
    (materialRule : ∀ n, material n → changes n)
    (immutable : ¬ changes (nature father))
    : (begottenFrom son father ∧ nature son = nature father) ∧ ¬ material (nature son) := by
  refine ⟨⟨birth,one⟩,?_⟩
  intro h
  exact immutable (one ▸ materialRule _ h)

/-- ST I. 41.3, ad 2 What Lombard’s paraphrase establishes. -/
theorem the_masters_personal_paraphrase_excludes_a_second_agent_but_alone_cannot_distinguish_creation_and_generation
    (Person Kind : Type)
    (father son creature : Person)
    (personalSource nature : Person → Kind)
    (origin : Person → Kind → Prop)
    (candidate : Kind)
    (born : origin son (personalSource father))
    (sourceUnique : ∀ a b, origin son a → origin son b → a = b)
    (extra : candidate ≠ personalSource father)
    (created : origin creature (personalSource father))
    (other : nature creature ≠ nature father)
    : ¬ origin son candidate ∧ ¬ (∀ p, origin p (personalSource father) → nature p = nature father) := by
  have h := Lombard.from_the_fathers_essence_can_be_expounded_personally_without_introducing_an_additional_source_beside_the_father father son personalSource origin candidate born sourceUnique extra
  exact ⟨h.1,fun all => other (all _ created)⟩

/-- ST I. 41.3, ad 2 The cases behind the preposition. -/
theorem the_house_the_knife_and_the_angel_distinguish_productive_material_and_subsisting_formal_uses_of_from
    (Kind : Type)
    (house builder knife iron angel intellectual son paternalNature : Kind)
    (madeBy materialOf subsistingFormOf ofWhat : Kind → Kind → Prop)
    (houseCase : madeBy house builder ∧ ¬ ofWhat house builder)
    (knifeCase : materialOf knife iron)
    (angelCase : subsistingFormOf angel intellectual)
    (sonCase : subsistingFormOf son paternalNature)
    (materialRule : ∀ x y, materialOf x y → ofWhat x y)
    (formalRule : ∀ x y, subsistingFormOf x y → ofWhat x y)
    : (ofWhat knife iron ∧ ofWhat angel intellectual ∧ ofWhat son paternalNature) ∧ ¬ (∀ x y, madeBy x y → ofWhat x y) := ⟨⟨materialRule _ _ knifeCase,formalRule _ _ angelCase,formalRule _ _ sonCase⟩,fun law => houseCase.2 (law _ _ houseCase.1)⟩

/-- ST I. 41.3, ad 3 Why the two propositions differ. -/
theorem the_personal_genitive_supplies_a_distinct_term_that_the_three_persons_collectively_cannot_each_supply_for_themselves
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (fromPerson : Person → Person → Prop)
    (one : nature son = nature father)
    (origin : fromPerson son father)
    (irreflexive : ∀ p, ¬ fromPerson p p)
    : (nature son = nature father ∧ fromPerson son father) ∧ ¬ (∀ p, nature p = nature father → fromPerson p father) := ⟨⟨one,origin⟩,fun all => irreflexive father (all father rfl)⟩

/-- ST I. 41.3, ad 4 The first reading of Wisdom’s speech. -/
theorem wisdom_participated_by_a_creature_can_be_created_without_transferring_its_creation_to_its_uncreated_exemplar
    (Kind : Type)
    (gift exemplar : Kind)
    (wisdom created : Kind → Prop)
    (participates : Kind → Kind → Prop)
    (caseData : wisdom gift ∧ wisdom exemplar ∧ participates gift exemplar)
    (status : created gift ∧ ¬ created exemplar)
    : gift ≠ exemplar ∧ ¬ (∀ x y, wisdom x → wisdom y → participates x y → created x → created y) := ⟨fun e => status.2 (e ▸ status.1),fun all => status.2 (all _ _ caseData.1 caseData.2.1 caseData.2.2 status.1)⟩

/-- ST I. 41.3, ad 4 The second reading of Wisdom’s speech. -/
theorem foreseeing_a_union_with_assumed_humanity_does_not_date_the_creation_of_the_divine_person
    (Kind : Type)
    (humanity divinity : Kind)
    (assumed foreseenForUnion created : Kind → Prop)
    (unionCase : assumed humanity ∧ foreseenForUnion humanity)
    (contrast : created humanity ∧ ¬ created divinity)
    : (∃ x, assumed x ∧ foreseenForUnion x ∧ created x) ∧ humanity ≠ divinity := ⟨⟨humanity,unionCase.1,unionCase.2,contrast.1⟩,fun e => contrast.2 (e ▸ contrast.1)⟩

/-- ST I. 41.3, ad 4 The third reading and Hilary’s biblical text. -/
theorem hilarys_two_words_for_wisdom_supply_unchanged_source_and_likeness_in_nature_from_different_comparisons
    (Kind : Type)
    (divineBirth creation bodilyBirth : Kind)
    (producerUnchanged sharesNature : Kind → Prop)
    (creationCase : producerUnchanged creation ∧ ¬ sharesNature creation)
    (birthCase : sharesNature bodilyBirth ∧ ¬ producerUnchanged bodilyBirth)
    (fromCreation : producerUnchanged creation → producerUnchanged divineBirth)
    (fromBirth : sharesNature bodilyBirth → sharesNature divineBirth)
    : (producerUnchanged divineBirth ∧ sharesNature divineBirth) ∧ divineBirth ≠ creation ∧ divineBirth ≠ bodilyBirth := by
  have u := fromCreation creationCase.1
  have s := fromBirth birthCase.1
  exact ⟨⟨u,s⟩,fun e => creationCase.2 (e ▸ s),fun e => birthCase.2 (e ▸ u)⟩

/-- ST I. 41.3, ad 4 The range of spirit in the prophets. -/
theorem a_created_spirit_in_the_prophets_provides_no_creation_predicate_for_the_spirit_who_proceeds
    (Person : Type)
    (humanSpirit holySpirit : Person)
    (namedSpirit created : Person → Prop)
    (names : namedSpirit humanSpirit ∧ namedSpirit holySpirit)
    (status : created humanSpirit ∧ ¬ created holySpirit)
    : humanSpirit ≠ holySpirit ∧ ¬ (∀ x, namedSpirit x → created x) := ⟨fun e => status.2 (e ▸ status.1),fun all => status.2 (all _ names.2)⟩

end Aquinas.Prima
