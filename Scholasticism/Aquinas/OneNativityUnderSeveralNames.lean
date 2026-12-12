import Scholasticism.Aquinas.TheUtteredSignAndTheInteriorWord

namespace Aquinas.Prima

/-- ST I. 34.2, arg. 1 The human word as example. -/
theorem extending_the_accidental_mode_of_a_human_concept_to_every_word_would_exclude_a_subsisting_son
    (Kind : Type)
    (son human : Kind)
    (verbal subsists : Kind → Prop)
    (exampleHuman : verbal human ∧ ¬ subsists human)
    (extension : ∀ p, verbal p → ¬ subsists p)
    (filial : subsists son)
    : ¬ verbal son ∧ son ≠ human := ⟨fun w => extension _ w filial,fun e => exampleHuman.2 (e ▸ filial)⟩

/-- ST I. 34.2, arg. 2 Valentinus and the proposed inference. -/
theorem the_condemnation_of_one_mode_would_reach_every_utterance_only_under_a_universal_identification_with_it
    (Kind : Type)
    (utterance condemnedMode admissible : Kind → Prop)
    (conflation : ∀ m, utterance m → condemnedMode m)
    (exclusion : ∀ m, condemnedMode m → ¬ admissible m)
    : ¬ (∃ m, utterance m ∧ admissible m) := fun ⟨m,u,h⟩ => exclusion m (conflation m u) h

/-- ST I. 34.2, arg. 3 Counting names and properties. -/
theorem a_new_name_would_increase_the_number_of_properties_under_an_injective_assignment_from_names
    (Kind Person : Type)
    (word son : Kind)
    (property : Kind → Person)
    (different : word ≠ son)
    (inject : ∀ x y, property x = property y → x = y)
    : property word ≠ property son := fun e => different (inject _ _ e)

/-- ST I. 34.2, arg. 4 A word of the Son. -/
theorem the_universal_rule_that_every_knower_produces_a_distinct_word_would_give_a_second_word_from_the_son
    (Person : Type)
    (son : Person)
    (understands word : Person → Prop)
    (produces : Person → Person → Prop)
    (filial : understands son ∧ word son)
    (production : ∀ p, understands p → (∃ w, word w ∧ produces p w))
    (origin : ∀ p, ¬ produces p p)
    : ∃ x y, word x ∧ word y ∧ x ≠ y := by
  obtain ⟨w,h,p⟩ := production _ filial.1
  exact ⟨son,w,filial.2,h,fun e => origin _ (e ▸ p)⟩

/-- ST I. 34.2, arg. 5 The Spirit called the Son’s word. -/
theorem using_both_occurrences_as_one_proper_personal_title_would_give_the_title_two_distinct_bearers
    (Person : Type)
    (son spirit : Person)
    (word : Person → Prop)
    (both : word son ∧ word spirit)
    (distinct : spirit ≠ son)
    : ¬ (∀ p, word p → p = son) := fun h => distinct (h _ both.2)

/-- ST I. 34.2, arg. 5 The two Greek terms in the source. -/
theorem one_latin_word_for_two_greek_terms_does_not_establish_the_transfer_of_a_proper_title
    (Kind Person : Type)
    (logos rhema latinWord : Kind)
    (rendering : Kind → Kind)
    (bearer : Kind → Person)
    (son spirit : Person)
    (translation : rendering logos = latinWord ∧ rendering rhema = latinWord)
    (ascribed : bearer logos = son ∧ bearer rhema = spirit)
    (persons : son ≠ spirit)
    : (rendering logos = rendering rhema ∧ logos ≠ rhema) ∧ ¬ (∀ a c, rendering a = rendering c → bearer a = bearer c) := by
  have w := translation.1.trans translation.2.symm
  have d : bearer logos ≠ bearer rhema := fun e => persons (ascribed.1.symm.trans (e.trans ascribed.2))
  exact ⟨⟨w,fun e => d (congrArg bearer e)⟩,fun all => d (all _ _ w)⟩

/-- ST I. 34.2, s. c. Augustine on the Son alone. -/
theorem augustines_exclusive_word_titles_the_son_without_distributing_over_the_common_nature
    (Person Kind : Type)
    (father son : Person)
    (word : Person → Prop)
    (nature : Person → Kind)
    (wordOfFather : word son)
    (uniqueness : ∀ p, word p → p = son)
    (distinction : father ≠ son)
    (common : nature son = nature father)
    : ¬ word father ∧ ¬ (∀ p q, nature p = nature q → word p → word q) := by
  have f : ¬ word father := fun w => distinction (uniqueness _ w)
  exact ⟨f,Lombard.the_personal_term_word_is_not_distributed_with_the_essence father son word nature wordOfFather f common⟩

/-- ST I. 34.2, co. Why the Son alone is the Word. -/
theorem the_intellectual_mode_of_generation_identifies_a_unique_word_without_excluding_a_second_personal_procession
    (Person : Type)
    (son spirit : Person)
    (verbal intellectual generated : Person → Prop)
    (meaning : ∀ p, verbal p ↔ intellectual p)
    (generation : ∀ p, intellectual p → generated p)
    (uniqueness : ∀ p, generated p → p = son)
    (filial : intellectual son)
    (distinct : spirit ≠ son)
    : (∀ p, verbal p ↔ p = son) ∧ ¬ verbal spirit := by
  have h := the_word_uniquely_names_the_son Person son verbal intellectual generated meaning generation uniqueness filial
  exact ⟨h,fun w => distinct ((h spirit).mp w)⟩

/-- ST I. 34.2, ad 1 How subsistence enters the proof. -/
theorem the_identity_of_understanding_and_being_in_god_blocks_the_transfer_of_accidental_conception_from_the_human_case
    (Kind : Type)
    (word human divineAct divineBeing : Kind)
    (belongs : Kind → Kind → Prop)
    (subsists : Kind → Prop)
    (simplicity : divineAct = divineBeing)
    (conception : belongs word divineAct)
    (nature : ∀ x, belongs x divineBeing → subsists x)
    (difference : ¬ subsists human)
    : subsists word ∧ (word ≠ human ∧ ¬ (∀ x, belongs x divineAct → ¬ subsists x)) := by
  have h := nature word (simplicity ▸ conception)
  exact ⟨h,fun e => difference (e ▸ h),fun all => all _ conception h⟩

/-- ST I. 34.2, ad 2 Hilary and Augustine on prolation. -/
theorem sharing_a_general_term_for_emanation_does_not_extend_the_condemnation_to_every_mode_of_emanation
    (Kind : Type)
    (valentinian filial : Kind)
    (utterance aeonic repudiated : Kind → Prop)
    (common : utterance valentinian ∧ utterance filial)
    (modes : aeonic valentinian ∧ ¬ aeonic filial)
    (judgment : ∀ x, repudiated x ↔ aeonic x)
    : (repudiated valentinian ∧ ¬ repudiated filial) ∧ ¬ (∀ x, utterance x → repudiated x) := by
  have f : ¬ repudiated filial := fun h => modes.2 ((judgment _).mp h)
  exact ⟨⟨(judgment _).mpr modes.1,f⟩,fun all => f (all _ common.2)⟩

/-- ST I. 34.2, ad 3 Son, radiance, image and Word. -/
theorem the_four_titles_of_the_son_can_express_four_aspects_of_one_nativity
    (Kind Person : Type)
    (son radiance image word : Kind)
    (nativity : Person)
    (aspect : Kind → Kind)
    (property : Kind → Person)
    (facets : aspect son ≠ aspect word ∧ aspect radiance ≠ aspect image)
    (origin : property son = nativity ∧ property radiance = nativity ∧ property image = nativity ∧ property word = nativity)
    : (property son = property word ∧ property radiance = property image) ∧ ¬ (∀ a c, property a = property c → aspect a = aspect c) := by
  obtain ⟨s,r,i,w⟩ := origin
  have h := s.trans w.symm
  exact ⟨⟨h,r.trans i.symm⟩,fun all => facets.1 (all _ _ h)⟩

/-- ST I. 34.2, ad 4 The Son as knower and as Word. -/
theorem the_son_is_intelligent_by_the_common_nature_without_begetting_a_further_word
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (knows : Kind → Prop)
    (produces : Person → Prop)
    (unity : nature father = nature son)
    (knowledge : knows (nature father))
    (source : produces father)
    (filial : ¬ produces son)
    : knows (nature son) ∧ father ≠ son ∧ ¬ (∀ p, knows (nature p) → produces p) := Lombard.the_essential_reading_of_person_does_not_distinguish_the_father_from_the_son father son nature knows produces unity knowledge source filial

/-- ST I. 34.2, ad 5 The command which upholds creatures. -/
theorem creation_and_preservation_are_two_effects_under_the_command_in_the_gloss_on_hebrews
    (Kind : Type)
    (birth later : Kind)
    (firstProduced kept existsAt : Kind → Prop)
    (creation : firstProduced birth)
    (persistence : existsAt later)
    (support : ∀ t, existsAt t → kept t)
    : (firstProduced birth ∧ kept later) ∧ (∀ t, ¬ kept t → ¬ existsAt t) := ⟨⟨creation,support _ persistence⟩,fun t absent e => absent (support t e)⟩

/-- ST I. 34.2, ad 5 The Spirit makes the Son known. -/
theorem manifesting_the_son_can_ground_a_figurative_title_while_leaving_the_personal_word_unique
    (Person : Type)
    (spirit son : Person)
    (manifests : Person → Person → Prop)
    (figurative personalWord : Person → Prop)
    (manifestation : manifests spirit son)
    (sign : ∀ p, manifests p son → figurative p)
    (uniqueness : ∀ p, personalWord p ↔ p = son)
    (distinct : spirit ≠ son)
    : (figurative spirit ∧ ¬ personalWord spirit) ∧ personalWord son := ⟨⟨sign _ manifestation,fun h => distinct ((uniqueness _).mp h)⟩,(uniqueness _).mpr rfl⟩

end Aquinas.Prima
