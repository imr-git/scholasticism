import Scholasticism.Lombard.PersonalNames
import Scholasticism.Aquinas.SubsistentRelationAndTheQuestionWhatThree

namespace Aquinas.Prima

/-- ST I. 30.1, arg. 1 The ambiguity of individual substance. -/
theorem plurality_of_persons_would_multiply_essences_if_each_persons_substance_were_a_private_nature
    (Person Kind : Type)
    (father son : Person)
    (essence : Person → Kind)
    (personal : Person → Prop)
    (persons : personal father ∧ personal son ∧ father ≠ son)
    (privateEssences : ∀ p q, personal p → personal q → essence p = essence q → p = q)
    : (∃ p q, personal p ∧ personal q ∧ essence p ≠ essence q) ∧ essence father ≠ essence son := by
  have n : essence father ≠ essence son := fun h => persons.2.2 (privateEssences _ _ persons.1 persons.2.1 h)
  exact ⟨⟨father,son,persons.1,persons.2.1,n⟩,n⟩

/-- ST I. 30.1, arg. 2 From absolute to relative properties. -/
theorem the_failure_of_absolute_properties_to_distinguish_persons_extends_to_relations_only_under_the_objectors_comparison
    (Kind : Type)
    (absolutePair relativePair : Kind)
    (several distinguishes : Kind → Prop)
    (cases : several absolutePair ∧ several relativePair)
    (absolutes : ¬ distinguishes absolutePair)
    (comparison : distinguishes relativePair → distinguishes absolutePair)
    : ¬ distinguishes relativePair ∧ ¬ (∀ p, several p → distinguishes p) := ⟨fun h => absolutes (comparison h),fun f => absolutes (f _ cases.1)⟩

/-- ST I. 30.1, arg. 3 Boethius on the truly one. -/
theorem a_ban_on_number_in_every_respect_would_exclude_a_distinct_pair_of_persons
    (Kind : Type)
    (personal : Kind → Prop)
    (numberPresent : Prop)
    (number : ∀ p q, personal p → personal q → p ≠ q → numberPresent)
    (absence : ¬ numberPresent)
    : ¬ (∃ p q, personal p ∧ personal q ∧ p ≠ q) := fun ⟨p,q,h,k,n⟩ => absence (number p q h k n)

/-- ST I. 30.1, arg. 4 Number as implying whole and part. -/
theorem if_every_personal_count_required_a_proper_part_of_the_divinity_simplicity_would_exclude_plurality
    (Kind : Type)
    (godhead : Kind)
    (personal : Kind → Prop)
    (properPart : Kind → Kind → Prop)
    (simple : ∀ x, ¬ properPart x godhead)
    (transfer : ∀ a b, personal a → personal b → a ≠ b → (∃ x, properPart x godhead))
    : ¬ (∃ a b, personal a ∧ personal b ∧ a ≠ b) := by
  rintro ⟨a,b,pa,pb,n⟩
  obtain ⟨x,p⟩ := transfer _ _ pa pb n
  exact simple x p

/-- ST I. 30.1, s. c. The three named in the symbol. -/
theorem the_distinct_persons_of_the_quicumque_exclude_any_supposed_single_person_exhausting_the_creed
    (Kind : Type)
    (father son spirit : Kind)
    (personal : Kind → Prop)
    (profession : personal father ∧ personal son ∧ personal spirit)
    (distinct : father ≠ son ∧ father ≠ spirit ∧ son ≠ spirit)
    : (∃ p q, personal p ∧ personal q ∧ p ≠ q) ∧ ¬ (∃ p, ∀ q, personal q → q = p) := by
  refine ⟨⟨father,son,profession.1,profession.2.1,distinct.1⟩,?_⟩
  rintro ⟨p,h⟩
  exact distinct.1 ((h _ profession.1).trans (h _ profession.2.1).symm)


/-- ST I. 30.1, co. Combining the prior determinations. -/
theorem the_opposition_of_two_subsistent_relations_supplies_distinct_personal_subjects_with_the_same_essence
    (Person Kind : Type)
    (father son : Person)
    (essence : Person → Kind)
    (opposed : Person → Person → Prop)
    (subsistentRelation personal : Person → Prop)
    (opposition : opposed father son)
    (irreflexive : ∀ p, ¬ opposed p p)
    (unity : essence father = essence son)
    (subsist : subsistentRelation father ∧ subsistentRelation son)
    (criterion : ∀ p, subsistentRelation p → personal p)
    : (∃ p q, personal p ∧ personal q ∧ p ≠ q) ∧ (∃ p q, personal p ∧ personal q ∧ p ≠ q ∧ essence p = essence q) := by
  have h := opposed_relations_distinguish_without_dividing_essence Person Kind father son essence opposed opposition irreflexive unity
  have pair := plurality_of_subsisting_relations Person father son opposed subsistentRelation personal opposition irreflexive subsist.1 subsist.2 criterion
  exact ⟨pair,⟨father,son,criterion _ subsist.1,criterion _ subsist.2,h⟩⟩

/-- ST I. 30.1, ad 1 The numerical subject of the translation. -/
theorem the_greek_hypostases_and_latin_persons_can_count_the_same_subjects_without_multiplying_the_essence
    (Person Kind : Type)
    (father son spirit : Person)
    (latin greek : Person → Kind)
    (refers : Kind → Person)
    (nature : Person → Kind)
    (latinUse : ∀ p, refers (latin p) = p)
    (greekUse : ∀ p, refers (greek p) = p)
    (different : father ≠ son)
    (one : nature father = nature son)
    (third : nature spirit = nature son)
    : (refers (latin father) = refers (greek father) ∧ refers (latin son) = refers (greek son) ∧ refers (latin spirit) = refers (greek spirit)) ∧ nature father = nature spirit ∧ ¬ (∀ a b, nature a = nature b → a = b) := Lombard.latin_person_and_greek_hypostasis_can_name_the_same_three_referents_under_one_essence father son spirit latin greek refers nature latinUse greekUse different one third

/-- ST I. 30.1, ad 2 The three-way comparison. -/
theorem neither_distinctness_without_subsistence_nor_subsistence_without_distinctness_yields_two_persons
    (Kind : Type)
    (wisdom sweet opposedPair : Kind)
    (subsists distinguished : Kind → Prop)
    (absoluteCase : subsists wisdom ∧ ¬ distinguished wisdom)
    (accidentCase : distinguished sweet ∧ ¬ subsists sweet)
    (relationCase : distinguished opposedPair ∧ subsists opposedPair)
    : (¬ (∀ p, subsists p → distinguished p) ∧ ¬ (∀ p, distinguished p → subsists p)) ∧ (∃ p, distinguished p ∧ subsists p) := ⟨⟨fun r => absoluteCase.2 (r _ absoluteCase.1),fun r => accidentCase.2 (r _ accidentCase.1)⟩,⟨opposedPair,relationCase⟩⟩

/-- ST I. 30.1, ad 3 What number divine simplicity excludes. -/
theorem a_distinct_correlative_does_not_impose_an_intrinsic_composition_on_the_subject_predicated
    (Kind : Type)
    (father son : Kind)
    (refersTo : Kind → Kind → Prop)
    (compounded : Kind → Prop)
    (relation : refersTo father son)
    (distinct : father ≠ son)
    (simple : ¬ compounded father)
    : (∃ p q, refersTo p q ∧ p ≠ q) ∧ ¬ (∀ p q, refersTo p q → p ≠ q → compounded p) := ⟨⟨father,son,relation,distinct⟩,fun h => simple (h _ _ relation distinct)⟩

/-- ST I. 30.1, ad 4 A number and what is numbered. -/
theorem counting_three_bearers_does_not_establish_greater_divine_magnitude_for_the_three_together
    (Kind : Type)
    (three one : Kind)
    (count : Kind → Nat)
    (greater truer : Kind → Kind → Prop)
    (truthOf : Kind → Kind)
    (counts : count one < count three)
    (measure : ∀ x y, greater x y → truer x y)
    (difference : ∀ x y, truer x y → truthOf x ≠ truthOf y)
    (unity : truthOf three = truthOf one)
    : ¬ greater three one ∧ ¬ (∀ p q, count q < count p → greater p q) := by
  have n := Lombard.divine_greatness_does_not_add_across_persons three one greater truer truthOf measure difference unity
  exact ⟨n,fun r => n (r _ _ counts)⟩

end Aquinas.Prima
