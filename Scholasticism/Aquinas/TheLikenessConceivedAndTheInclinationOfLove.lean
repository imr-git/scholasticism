import Scholasticism.Aquinas.TheWordAndTheOriginOfLove

namespace Aquinas.Prima

/-- ST I. 27.4, arg. 1 The common nature as a sufficient mark. -/
theorem the_communicated_nature_of_the_spirit_would_entail_sonship_if_every_living_origin_of_that_nature_were_generation
    (Kind : Type)
    (spirit : Kind)
    (proceeding outward sameNature born : Kind → Prop)
    (origin : proceeding spirit)
    (internal : ¬ outward spirit)
    (alternatives : ∀ x, proceeding x → sameNature x ∨ outward x)
    (transfer : ∀ x, proceeding x → sameNature x → born x)
    : sameNature spirit ∧ born spirit := by
  have s := (alternatives _ origin).resolve_right internal
  exact ⟨s,transfer _ origin s⟩

/-- ST I. 27.4, arg. 2 A living thing loves its like. -/
theorem the_proverb_about_loving_ones_like_supports_a_conclusion_about_the_act_only_if_likeness_is_transferred_to_it
    (Person Kind : Type)
    (lover beloved : Person)
    (affection : Kind)
    (similar : Person → Person → Prop)
    (image generated : Kind → Prop)
    (resemblance : similar lover beloved)
    (transfer : similar lover beloved → image affection)
    (classification : ∀ a, image a → generated a)
    : image affection ∧ generated affection := by
  have i := transfer resemblance
  exact ⟨i,classification _ i⟩

/-- ST I. 27.4, arg. 3 A species without its own word. -/
theorem exhausting_available_names_is_enough_to_identify_a_mode_only_if_every_mode_has_a_unique_existing_name
    (Person Kind : Type)
    (love generationName : Kind)
    (mode namedGeneration : Kind → Prop)
    (names : Person → Kind → Prop)
    (special : Person → Prop)
    (admitted : mode love)
    (coverage : ∀ x, mode x → (∃ n, special n ∧ names n x))
    (rigidity : ∀ n x, special n → names n x → x = generationName)
    (birthName : namedGeneration generationName)
    : namedGeneration love := by
  obtain ⟨n,s,h⟩ := coverage _ admitted
  exact (rigidity n love s h).symm ▸ birthName

/-- ST I. 27.4, s. c. The creed’s different predicates. -/
theorem the_latin_creeds_distinction_places_the_spirit_among_those_who_proceed_and_outside_those_begotten
    (Kind : Type)
    (son spirit : Kind)
    (born proceeds created : Kind → Prop)
    (sonship : born son)
    (broad : ∀ p, born p → proceeds p)
    (spiritOrigin : proceeds spirit)
    (distinction : ¬ born spirit)
    (uncreated : ¬ created spirit)
    : (proceeds son ∧ proceeds spirit ∧ ¬ created spirit) ∧ ¬ (∀ p, proceeds p → born p) ∧ son ≠ spirit := by
  have h := Lombard.divine_birth_is_a_proper_subclass_of_broad_procession spirit born proceeds broad spiritOrigin distinction
  exact ⟨⟨h.1 _ sonship,spiritOrigin,uncreated⟩,h.2,fun e => distinction (e ▸ sonship)⟩

/-- ST I. 27.4, co. How intellect and will attain their objects. -/
theorem forming_a_likeness_and_being_inclined_toward_a_good_are_distinguishable_modes_of_immanent_operation
    (Kind : Type)
    (love word : Kind)
    (asImage asInclination generated : Kind → Prop)
    (will : asInclination love)
    (accounts : ∀ p, asInclination p → ¬ asImage p)
    (filiation : ∀ p, generated p → asImage p)
    (intellect : asImage word)
    : (asInclination love ∧ ¬ generated love) ∧ love ≠ word := by
  have n := procession_of_love_is_not_generation Kind love asImage asInclination generated will accounts filiation
  exact ⟨⟨will,n⟩,fun e => accounts _ will (e.symm ▸ intellect)⟩

/-- ST I. 27.4, ad 1 Origin and the name proper to it. -/
theorem communicating_one_nature_leaves_the_titles_of_the_two_origins_distinct
    (Person Kind : Type)
    (son spirit : Person)
    (nature title : Person → Kind)
    (birthName spiritName : Kind)
    (oneNature : nature son = nature spirit)
    (names : title son = birthName ∧ title spirit = spiritName)
    (distinctions : birthName ≠ spiritName)
    : title son ≠ title spirit ∧ ¬ (∀ p q, nature p = nature q → title p = title q) := by
  have n : title son ≠ title spirit := fun e => distinctions (names.1.symm.trans (e.trans names.2))
  exact ⟨n,fun r => n (r _ _ oneNature)⟩

/-- ST I. 27.4, ad 2 Resemblance of the beloved and the act of loving. -/
theorem the_likeness_which_occasions_love_need_not_be_the_inclination_which_it_occasions
    (Kind : Type)
    (image love : Kind)
    (represents inclines : Kind → Prop)
    (grounds : Kind → Kind → Prop)
    (conceived : represents image)
    (motive : grounds image love)
    (affection : inclines love ∧ ¬ represents love)
    : (grounds image love ∧ inclines love) ∧ image ≠ love ∧ ¬ (∀ a b, grounds a b → represents a → represents b) := by
  exact ⟨⟨motive,affection.1⟩,fun e => affection.2 (e ▸ conceived),fun r => affection.2 (r _ _ motive conceived)⟩

/-- ST I. 27.4, ad 3 Why call the mode spiration. -/
theorem a_name_drawn_from_the_proceeding_spirit_can_designate_a_mode_unrepresented_in_the_creaturely_classification
    (Person Kind : Type)
    (spirit : Person)
    (spiration generation : Kind)
    (designates : Kind → Person → Prop)
    (born proceeds : Person → Prop)
    (origin : proceeds spirit ∧ ¬ born spirit)
    (derivative : designates spiration spirit)
    (ordinary : ∀ p, designates generation p → born p)
    : (proceeds spirit ∧ designates spiration spirit) ∧ spiration ≠ generation ∧ ¬ designates generation spirit := by
  have n : ¬ designates generation spirit := fun h => origin.2 (ordinary _ h)
  exact ⟨⟨origin.1,derivative⟩,fun e => n (e ▸ derivative),n⟩

end Aquinas.Prima
