import Scholasticism.Aquinas.PersonalUnion

namespace Aquinas.WhatMakesAUnionGreater

/-- III.2.9 arg.1 and ad 1. The arithmetic unit is a constituent of number and is participated by counted things. The divine unity is complete and subsists in its own right. Aquinas distinguishes being united to this last unity from being that unity. -/
theorem the_unit_that_enters_a_number_cannot_supply_the_measure_of_subsistent_unity {Thing : Type}
    (unit divine human : Thing)
    (partOfNumber selfSubsistent receivedIn : Thing → Prop)
    (joinedTo : Thing → Thing → Prop)
    (arithmetic : partOfNumber unit ∧ receivedIn unit)
    (selfStanding : selfSubsistent divine)
    (whole : ∀ x, selfSubsistent x → ¬ partOfNumber x ∧ ¬ receivedIn x)
    (assumption : joinedTo human divine)
    (nature : human ≠ divine) :
    unit ≠ divine ∧ ¬ receivedIn divine ∧ ¬ (∀ x y, joinedTo x y → x = y) := by
  have wholeUnity := whole divine selfStanding
  exact ⟨fun eq => wholeUnity.1 (eq ▸ arithmetic.1),wholeUnity.2,fun all => nature (all _ _ assumption)⟩

/-- III.2.9 arg.2, co., ad 2. A comparison by likeness and a comparison by the unity of the term run in different directions. The ordinal labels encode only the two comparisons under discussion. -/
theorem greatest_distance_of_the_natures_cannot_reverse_the_order_of_personal_termini {Union : Type}
    (inc other : Union)
    (strength likeness : Union → Nat)
    (highest : ∀ u, strength u ≤ strength inc)
    (nearer : likeness inc < likeness other) :
    (strength other ≤ strength inc ∧ likeness inc < likeness other) ∧ ¬ (∀ u, likeness u ≤ likeness inc) := by
  have order := Aquinas.PersonalUnion.two_measures_of_union inc other strength likeness highest nearer
  exact ⟨⟨order.1,nearer⟩,order.2⟩

/-- III.2.9 arg.3 and ad 3. Body and soul constitute one human person in one nature. The Incarnation terminates in one divine person while preserving two natures. Counting these respects would privilege the human composite despite the greater unity of the divine term. -/
theorem counting_unity_of_species_and_person_together_does_not_rank_the_two_unions {Union : Type}
    (inc composite : Union)
    (onePerson oneSpecies : Union → Prop)
    (strength : Union → Nat)
    (human : onePerson composite ∧ oneSpecies composite)
    (incarnate : onePerson inc ∧ ¬ oneSpecies inc)
    (supremacy : strength composite < strength inc) :
    (onePerson composite ∧ onePerson inc) ∧ ¬ (∀ x y, oneSpecies x → ¬ oneSpecies y → strength y ≤ strength x) := by
  exact ⟨⟨human.1,incarnate.1⟩,fun count => Nat.not_le_of_lt supremacy (count _ _ human.2 incarnate.2)⟩

/-- III.2.9 s.c., ad 4. As a claim about an unrestricted order, the inference in the sed contra requires an impossible strict inequality. Aquinas expressly answers the contrary argument here. -/
theorem the_contrary_argument_would_place_another_unity_strictly_above_an_already_greatest_one {Unity : Type}
    (inc essence : Unity)
    (rank : Unity → Nat)
    (highest : ∀ x, rank x ≤ rank essence) :
    ¬ (rank essence < rank inc) := by
  exact Nat.not_lt_of_ge (highest inc)

/-- III.2.9 ad 4. Augustine’s concrete man and Son of God designate one person. Father and Son are distinct persons sharing the undivided divine nature. This difference in what a title designates supplies no degree of division within the essence. -/
theorem two_titles_can_name_the_same_person_while_two_distinct_persons_have_one_essence {Essence Person : Type}
    (man son father : Person)
    (essence : Person → Essence)
    (oneSubject : man = son)
    (distinct : son ≠ father)
    (oneSpecies : essence son = essence father) :
    (man = son ∧ man ≠ father) ∧ essence man = essence father ∧ ¬ (∀ x y, essence x = essence y → x = y) := by
  exact ⟨⟨oneSubject,fun eq => distinct (oneSubject.symm.trans eq)⟩,oneSubject ▸ oneSpecies,fun all => distinct (all _ _ oneSpecies)⟩

end Aquinas.WhatMakesAUnionGreater
