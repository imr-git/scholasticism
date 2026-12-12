import Scholasticism.Lombard.DecalogueAndVeracityArguments
import Scholasticism.Aquinas.MoralGoodness

namespace Aquinas.ThePlaceOfATakingAndItsAmount

/-- I–II.18.10 s.c. and co., with Lombard III.37 c.4. In the class of unauthorized takings of others’ goods, distinguish the sanctity of the thing from that of its place. The instance with a non-sacred object in a sacred place realizes one of Lombard’s three cases. The special obligation owed to the place explains the added moral species in Aquinas. -/
theorem the_place_of_an_ordinary_possession_can_be_what_makes_its_taking_sacrilegious {Place Taking : Type}
    (a : Taking)
    (sacredObject theft sacrilege : Taking → Prop)
    (whereTaken : Taking → Place)
    (sacred : Place → Prop)
    (violates : Taking → Place → Prop)
    (theftCase : theft a)
    (ordinaryObject : ¬ sacredObject a)
    (holyPlace : sacred (whereTaken a))
    (orderOfPlace : ∀ x q, theft x → q = whereTaken x → sacred q → violates x q)
    (profanation : ∀ x q, sacred q → violates x q → sacrilege x)
    (lombard : ∀ x, sacrilege x ↔ (sacredObject x ∨ sacred (whereTaken x))) :
    (theft a ∧ sacrilege a) ∧ (¬ sacredObject a ∧ sacred (whereTaken a)) ∧ ¬ (∀ x, sacrilege x → sacredObject x) := by
  have taking := Aquinas.MoralGoodness.sacred_place_can_specify_theft theft sacrilege whereTaken sacred violates a theftCase holyPlace orderOfPlace profanation
  have cases := (Lombard.three_cases_of_sacrilege_exhaust_takings_involving_a_sacred_object_or_a_sacred_place sacredObject (fun x => sacred (whereTaken x)) sacrilege lombard a).mp taking.2
  have middle : ¬ sacredObject a ∧ sacred (whereTaken a) := by
    rcases cases with both | second | third
    · exact (ordinaryObject both.1).elim
    · exact second
    · exact (ordinaryObject third.1).elim
  exact ⟨taking,middle,fun rule => ordinaryObject (rule _ taking.2)⟩

/-- I–II.18.10 arg. 1–2 and ad 1–2. The unqualified account of theft classifies takings by ownership. Introducing an additional rule specific to the place can refine the class. Both cases retain the original classification. -/
theorem what_is_incidental_to_one_description_can_enter_a_more_specific_rational_object {Act Kind : Type}
    (holy ordinary : Act)
    (kindOfTaking : Act → Kind)
    (violatesPlace : Act → Prop)
    (oneTheftKind : kindOfTaking holy = kindOfTaking ordinary)
    (special : violatesPlace holy)
    (otherwise : ¬ violatesPlace ordinary) :
    kindOfTaking holy = kindOfTaking ordinary ∧ ¬ (∀ x y, kindOfTaking x = kindOfTaking y → (violatesPlace x ↔ violatesPlace y)) := by
  exact ⟨oneTheftKind,fun rule => otherwise ((rule _ _ oneTheftKind).mp special)⟩

/-- I–II.18.10 arg. 3 and ad 3. Another circumstance of an act can carry no special conformity or opposition to reason. Counting its accompanying conditions cannot establish that each supplies a new species. -/
theorem the_number_of_circumstances_is_not_the_number_of_distinct_rational_obligations {Condition : Type}
    (place incidental : Condition)
    (accompanies specialOrder : Condition → Prop)
    (whereabouts : accompanies place ∧ specialOrder place)
    (extra : accompanies incidental ∧ ¬ specialOrder incidental) :
    place ≠ incidental ∧ ¬ (∀ c, accompanies c → specialOrder c) := by
  exact ⟨fun eq => extra.2 (eq ▸ whereabouts.2),fun all => extra.2 (all _ extra.1)⟩

/-- I–II.18.11 s.c., co. and ad 1. A larger taking, other features fixed, may be graver because the goods belong to another. The moral species is still theft. This is a counterexample to making every increase in gravity a new species. -/
theorem larger_and_smaller_thefts_can_be_unequal_in_gravity_and_equal_in_kind {Act Kind : Type}
    (large small : Act)
    (theftKind : Kind)
    (takingAnothers : Act → Prop)
    (moralKind : Act → Kind)
    (exceeds graver : Act → Act → Prop)
    (kindRule : ∀ x, takingAnothers x → moralKind x = theftKind)
    (largerTheft : takingAnothers large)
    (smallerTheft : takingAnothers small)
    (amount : exceeds large small)
    (severity : ∀ x y, takingAnothers x → takingAnothers y → exceeds x y → graver x y) :
    (moralKind large = moralKind small ∧ graver large small) ∧ ¬ (∀ x y, graver x y → moralKind x ≠ moralKind y) := by
  have h := Aquinas.MoralGoodness.degree_can_vary_without_change_of_species takingAnothers moralKind theftKind exceeds graver large small kindRule largerTheft smallerTheft amount severity
  exact ⟨h,fun rule => rule _ _ h.2 h.1⟩

/-- I–II.18.11 arg. 2–3 and ad 2–3. A greater quantity can intensify an existing wrong without itself being a distinct wrongful object. A comparison of an authorized and an unauthorized taking at the same quantity exhibits the required dependence. -/
theorem an_aggravation_by_quantity_depends_on_the_prior_wrong_in_the_taking {Act : Type}
    (own other : Act)
    (amount : Act → Nat)
    (wrongful : Act → Prop)
    (equalAmount : amount own = amount other)
    (permitted : ¬ wrongful own)
    (unjust : wrongful other) :
    ¬ (∀ a b, amount a = amount b → (wrongful a ↔ wrongful b)) := by
  exact fun standard => permitted ((standard _ _ equalAmount).mpr unjust)

/-- I–II.18.11 arg. 3 and ad 1, 3. A numerical increase changes the number itself. The degree of white, by contrast, can vary inside a single color class. Neither comparison supplies a rule making every increase a new moral species. -/
theorem successive_degrees_can_have_different_numbers_and_one_class :
    ∃ classOf : Nat → Unit, ∀ n, n ≠ n+1 ∧ classOf n = classOf (n+1) :=
  ⟨fun _ => (), fun n => ⟨Nat.ne_of_lt (Nat.lt_succ_self n),rfl⟩⟩

end Aquinas.ThePlaceOfATakingAndItsAmount
