import Scholasticism.Lombard.Procession
namespace Lombard

/-- I.19.1–4, 10–12. The inference from more persons to greater greatness would require greater truth. -/
theorem divine_greatness_does_not_add_across_persons {Subject : Type}
    (together singly : Subject)
    (greater truer : Subject → Subject → Prop)
    (truthOf : Subject → Subject)
    (measuredByTruth : ∀ x y, greater x y → truer x y)
    (strictTruth : ∀ x y, truer x y → truthOf x ≠ truthOf y)
    (oneTruth : truthOf together = truthOf singly) :
    ¬ greater together singly := by
  exact fun h => strictTruth together singly (measuredByTruth together singly h) oneTruth

/-- I.19.5–9. A proper share would leave an intrinsic perfection of the whole missing in a person. -/
theorem no_person_possesses_only_a_part {Person Perfection : Type}
    (properShare : Person → Prop)
    (intrinsic : Perfection → Prop)
    (possesses : Person → Perfection → Prop)
    (whole : ∀ p a, intrinsic a → possesses p a)
    (properPart : ∀ p, properShare p → ∃ a, intrinsic a ∧ ¬ possesses p a) :
    ∀ p, ¬ properShare p := by
  intro p share
  obtain ⟨a, ha, missing⟩ := properPart p share
  exact missing (whole p a ha)

/-- I.20.1–3. John 16:15 is read as universal communication of the Father’s essential possessions. -/
theorem the_son_lacks_no_essential_power {Power : Type}
    (fatherHas sonHas essential : Power → Prop)
    (intrinsic : ∀ a, fatherHas a → essential a)
    (allThings : ∀ a, essential a → fatherHas a → sonHas a) :
    ¬ ∃ a, fatherHas a ∧ ¬ sonHas a := by
  rintro ⟨a, father, missing⟩
  exact missing (allThings a (intrinsic a father) father)

/-- I.20.3. Exclude in turn the two proposed explanations of a failure to give equal power. -/
theorem unequal_generation_would_imply_weakness_or_envy
    (couldGive refuses envious equal : Prop)
    (shortfall : ¬ equal → ¬ couldGive ∨ refuses)
    (almighty : couldGive)
    (motive : refuses → envious)
    (good : ¬ envious) :
    equal := by
  apply Classical.byContradiction
  intro h
  rcases shortfall h with unable | unwilling
  · exact unable almighty
  · exact good (motive unwilling)

/-- I.21.1–3. Scope of the exclusive is tested by the Son as a distinct divine person. -/
theorem alone_restricts_paternity_differently_from_divinity {Person : Type}
    (father son : Person)
    (paternal divine : Person → Prop)
    (proper : ∀ p, paternal p → p = father)
    (distinction : son ≠ father)
    (deity : divine son) :
    ¬ paternal son ∧ ¬ (∀ p, divine p → p = father) := by
  exact ⟨fun h => distinction (proper son h), fun h => distinction (h son deity)⟩

/-- I.22.1, 3–5. A predicate that picks out the Son cannot be transferred to every bearer of the same nature. -/
theorem personal_name_does_not_transfer_with_essence {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (proper : Person → Prop)
    (common : nature son = nature father)
    (named : proper son)
    (unique : ∀ p, proper p → p = son)
    (distinct : father ≠ son) :
    ¬ (∀ p q, nature p = nature q → proper p → proper q) := by
  exact fun transfer => distinct (unique father (transfer son father common named))

/-- I.22.2. Relative lordship gains a new temporal terminus in the creature. -/
theorem lordship_begins_with_a_subject {Time Creature : Type}
    (early late : Time)
    (subjectAt : Time → Creature → Prop)
    (lordAt : Time → Prop)
    (noSubjects : ∀ c, ¬ subjectAt early c)
    (created : ∃ c, subjectAt late c)
    (lordship : ∀ t, lordAt t ↔ ∃ c, subjectAt t c) :
    ¬ lordAt early ∧ lordAt late := by
  constructor
  · intro h
    obtain ⟨c, subject⟩ := (lordship early).mp h
    exact noSubjects c subject
  · exact (lordship late).mpr created

/-- I.23.1–6. Noninjectivity blocks transferring the count from hypostases to essences. -/
theorem distinct_hypostases_do_not_count_distinct_essences {Person Essence : Type}
    (father son : Person)
    (essence : Person → Essence)
    (distinct : father ≠ son)
    (one : essence father = essence son) :
    ¬ (∀ x y, essence x = essence y → x = y) := by
  exact fun count => distinct (count father son one)

/-- I.24, single chapter. The account of number as exclusion gives two independent denials. -/
theorem three_names_exclude_solitude_and_a_fourth {Person : Type}
    (father son spirit : Person)
    (named : ∀ p, p = father ∨ p = son ∨ p = spirit)
    (distinction : father ≠ son) :
    (¬ ∃ p, p = father ∧ p = son) ∧ ¬ (∃ p, p ≠ father ∧ p ≠ son ∧ p ≠ spirit) := by
  constructor
  · rintro ⟨p, hf, hs⟩
    exact distinction (hf.symm.trans hs)
  · rintro ⟨p, nf, ns, nh⟩
    rcases named p with hf | hs | hh
    · exact nf hf
    · exact ns hs
    · exact nh hh

/-- I.25.1–3. The three senses of person prevent extracting oppositions of property from sameness of essence. -/
theorem distinguishing_properties_cannot_be_read_off_essence {Person Essence Property : Type}
    (father son : Person)
    (essence : Person → Essence)
    (mark : Person → Property)
    (one : essence father = essence son)
    (personal : mark father ≠ mark son) :
    ¬ (∃ interpret : Essence → Property, ∀ p, mark p = interpret (essence p)) := by
  rintro ⟨interpret, reads⟩
  exact personal ((reads father).trans ((congrArg interpret one).trans (reads son).symm))

/-- I.26.3–6. Adoptive sonship has creatures as subjects, natural sonship has the unique Word. -/
theorem adopted_child_is_not_the_only_begotten {Person : Type}
    (creature word : Person)
    (adopted naturallyBorn : Person → Prop)
    (adoption : adopted creature)
    (distinct : creature ≠ word)
    (unique : ∀ p, naturallyBorn p → p = word) :
    ∃ p, adopted p ∧ ¬ naturallyBorn p := by
  exact ⟨creature, adoption, fun h => distinct (unique creature h)⟩

/-- I.26.6–8. The reciprocal can be expressed using giver even when a converse using father or son would be false. -/
theorem giver_is_the_converse_of_gift_not_of_sonship {Person : Type}
    (spirit father : Person)
    (giftOf giverOf sonOf : Person → Person → Prop)
    (gift : giftOf spirit father)
    (converse : ∀ x y, giftOf x y → giverOf y x)
    (unbegotten : ∀ p, ¬ sonOf father p) :
    giverOf father spirit ∧ ¬ sonOf father spirit := by
  exact ⟨converse spirit father gift, unbegotten spirit⟩

/-- I.27.1–5. The two names of substance can stand for the persons without converting the directed relation. -/
theorem god_from_god_has_directed_personal_reference {Person Nature : Type}
    (father son : Person)
    (nature : Person → Nature)
    (fromPerson : Person → Person → Prop)
    (common : nature son = nature father)
    (born : fromPerson son father)
    (unoriginate : ∀ p, ¬ fromPerson father p) :
    nature son = nature father ∧ fromPerson son father ∧ ¬ fromPerson father son := by
  exact ⟨common, born, unoriginate son⟩

end Lombard
