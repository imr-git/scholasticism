import Scholasticism.Aquinas.ThreePersonsOfOneEssenceAndTheGrammarOfOrigin

namespace Aquinas.Prima

/-- ST I. 39.3, arg. 1 Having deity and the noun God. -/
theorem the_inference_from_three_having_deity_to_three_gods_needs_each_bearer_to_have_a_different_deity
    (Person Kind : Type)
    (father son : Person)
    (deity : Person → Kind)
    (different : father ≠ son)
    (individual : ∀ a b, a ≠ b → deity a ≠ deity b)
    : (∃ x y, deity x ≠ deity y) ∧ ¬ (∀ x, deity x = deity father) := by
  have d := individual _ _ different
  exact ⟨⟨father,son,d⟩,fun all => d (all son).symm⟩

/-- ST I. 39.3, arg. 2 The noun and verb in Genesis 1:1. -/
theorem the_plural_shape_of_elohim_does_not_force_its_creating_verb_to_be_plural_in_genesis
    (Kind : Type)
    (gen : Kind)
    (pluralNoun pluralVerb : Kind → Prop)
    (hebrew : pluralNoun gen ∧ ¬ pluralVerb gen)
    : (∃ v, pluralNoun v ∧ ¬ pluralVerb v) ∧ ¬ (∀ v, pluralNoun v → pluralVerb v) := ⟨⟨gen,hebrew⟩,fun agree => hebrew.2 (agree _ hebrew.1)⟩

/-- ST I. 39.3, arg. 3 The plural things which are to be enjoyed. -/
theorem extending_augustines_plural_things_to_all_essential_names_requires_a_uniform_rule_of_counting
    (Kind : Type)
    (thing god : Kind)
    (essential plural : Kind → Prop)
    (names : essential thing ∧ essential god)
    (use : plural thing)
    (uniform : ∀ x y, essential x → essential y → plural x → plural y)
    : plural god := uniform thing god names.1 names.2 use

/-- ST I. 39.3, arg. 4 Three persons and three gods. -/
theorem parallel_grammar_for_person_and_god_does_not_alone_identify_the_form_each_noun_signifies
    (Kind : Type)
    (person god : Kind)
    (count : Kind → Nat)
    (persons : count person = 3)
    (analogy : count god = count person)
    : count god = 3 ∧ count god ≠ 1 := by omega

/-- ST I. 39.3, s. c. The confession in Deuteronomy. -/
theorem the_shema_excludes_counting_another_divine_being_beside_the_one_confessed
    (Kind : Type)
    (lord : Kind)
    (divine : Kind → Prop)
    (confession : divine lord)
    (one : ∀ x, divine x → x = lord)
    : (∃ x, divine x) ∧ ¬ (∃ x y, divine x ∧ divine y ∧ x ≠ y) := by
  refine ⟨⟨lord,confession⟩,?_⟩
  rintro ⟨x,y,xd,yd,d⟩
  exact d ((one x xd).trans (one y yd).symm)

/-- ST I. 39.3, co. Many people constitute one assembly. -/
theorem the_same_order_in_many_can_give_a_singular_collective_name_to_a_plurality_of_ordered_members
    (Person Kind : Type)
    (first second : Person)
    (assembly : Kind)
    (organized : Person → Prop)
    (groupOf : Person → Kind)
    (members : organized first ∧ organized second)
    (order : groupOf first = assembly ∧ groupOf second = assembly)
    (persons : first ≠ second)
    : (∃ x y, organized x ∧ organized y ∧ x ≠ y ∧ groupOf x = groupOf y) ∧ ¬ (∀ x y, groupOf x = groupOf y → x = y) := by
  have h := order.1.trans order.2.symm
  exact ⟨⟨first,second,members.1,members.2,persons,h⟩,fun all => persons (all _ _ h)⟩

/-- ST I. 39.3, co. How substantives and adjectives take number. -/
theorem the_grammar_of_substantive_and_adjective_tracks_the_form_and_its_bearers_separately
    (Person Kind : Type)
    (father son : Person)
    (eternal : Person → Prop)
    (duration : Person → Kind)
    (predication : eternal father ∧ eternal son)
    (undivided : duration father = duration son)
    (persons : father ≠ son)
    : (∃ p q, eternal p ∧ eternal q ∧ p ≠ q) ∧ ¬ (∀ p q, eternal p → eternal q → p ≠ q → duration p ≠ duration q) := two_spirating_subjects_can_realize_one_spiration_while_an_adjective_counts_its_bearers Person Kind father son eternal duration predication undivided persons

/-- ST I. 39.3, co. Socrates, Plato and Cicero. -/
theorem three_distinct_humanities_in_socrates_plato_and_cicero_contrast_with_one_divinity_in_three_persons
    (Person Kind : Type)
    (socrates plato cicero father son spirit : Person)
    (humanity deity : Person → Kind)
    (human : humanity socrates ≠ humanity plato ∧ humanity plato ≠ humanity cicero ∧ humanity socrates ≠ humanity cicero)
    (divine : deity father = deity son ∧ deity son = deity spirit)
    : (humanity socrates ≠ humanity cicero ∧ humanity plato ≠ humanity cicero) ∧ (deity father = deity spirit ∧ deity son = deity spirit) := ⟨⟨human.2.2,human.2.1⟩,divine.1.trans divine.2,divine.2⟩

/-- ST I. 39.3, ad 1 A substantive and a participle. -/
theorem a_substantive_may_name_one_deity_although_more_than_one_person_has_it
    (Person Kind : Type)
    (father son : Person)
    (godhead : Kind)
    (nature : Person → Kind)
    (common : nature father = godhead ∧ nature son = godhead)
    (persons : father ≠ son)
    : nature father = nature son ∧ ¬ (∀ p q, nature p = nature q → p = q) := by
  have h := a_substantive_counting_its_signified_form_can_be_singular_for_two_personally_distinct_subjects Person Kind father son godhead godhead nature nature common common persons
  exact ⟨h.1.1,h.2⟩

/-- ST I. 39.3, ad 2 Translation and plurality of subjects. -/
theorem plural_grammatical_forms_do_not_require_a_plural_latin_essential_substantive_in_translation
    (Kind : Type)
    (hebrew latin : Kind)
    (referent : Kind → Kind)
    (pluralShape : Kind → Prop)
    (translation : referent hebrew = referent latin)
    (morphology : pluralShape hebrew ∧ ¬ pluralShape latin)
    : hebrew ≠ latin ∧ ¬ (∀ s t, referent s = referent t → pluralShape s → pluralShape t) := ⟨fun e => morphology.2 (e ▸ morphology.1),fun t => morphology.2 (t _ _ translation morphology.1)⟩

/-- ST I. 39.3, ad 3 Thing as a transcendental. -/
theorem augustines_singular_and_plural_uses_of_thing_are_compatible_under_different_respects
    (Kind : Type)
    (relational essential : Kind)
    (count : Kind → Nat)
    (many : count relational = 3)
    (one : count essential = 1)
    : relational ≠ essential ∧ ¬ (∀ x y, count x = count y) := by
  have ne : count relational ≠ count essential := by omega
  exact ⟨fun e => ne (congrArg count e),fun h => ne (h _ _)⟩

/-- ST I. 39.3, ad 4 What the substantive person signifies. -/
theorem counting_personal_properties_can_give_three_when_counting_deity_gives_one
    (Person Kind : Type)
    (father son spirit : Person)
    (property essence : Person → Kind)
    (personal : property father ≠ property son ∧ property son ≠ property spirit ∧ property father ≠ property spirit)
    (one : essence father = essence son ∧ essence son = essence spirit)
    : (property father ≠ property spirit ∧ essence father = essence spirit) ∧ ¬ (∀ p q, essence p = essence q → property p = property q) := by
  have e := one.1.trans one.2
  exact ⟨⟨personal.2.2,e⟩,fun same => personal.2.2 (same _ _ e)⟩

end Aquinas.Prima
