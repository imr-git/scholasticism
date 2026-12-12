import Scholasticism.Aquinas.AssumingPerson

namespace Aquinas.TwoHumanNaturesInOneSupposit

/-- III.3.7 s.c. and co. The argument takes as premises the Father’s undiminished capacity after the Son assumes, and the equality of Father’s and Son’s power. These transfer admissibility of adding another humanity while the first remains. The conclusion is modal. -/
theorem equal_power_after_the_actual_incarnation_preserves_the_possibility_of_a_second_assumption {Nature : Type}
    (first other : Nature)
    (fatherCanAdd sonCanAdd actualInSon : Nature → Prop)
    (already : actualInSon first)
    (onlyFirst : ∀ n, actualInSon n → n = first)
    (newOne : other ≠ first)
    (undiminished : fatherCanAdd other)
    (parity : ∀ n, fatherCanAdd n → sonCanAdd n) :
    actualInSon first ∧ (∃ n, n ≠ first ∧ sonCanAdd n ∧ ¬ actualInSon n) := by
  exact ⟨already,⟨other,newOne,parity _ undiminished,fun h => newOne (onlyFirst _ h)⟩⟩

/-- III.3.7 co. Exhaustion of the active power by the first humanity would exclude every extension. On the side of the terminus, the further claim that one creature circumscribes the uncreated person would likewise confine all possible receptions to this first nature. -/
theorem unlimited_power_and_the_uncreated_personal_terminus_exclude_two_distinct_limits {Nature Order : Type}
    (actualOrder : Order)
    (first : Nature)
    (allows : Order → Prop)
    (held : Order → Nature → Prop)
    (circumscribes : Nature → Prop)
    (actual : allows actualOrder ∧ held actualOrder first)
    (power : ∀ w n, allows w → held w n → ∃ v m, allows v ∧ held v n ∧ held v m ∧ m ≠ n)
    (bounds : ∀ n, circumscribes n → ∀ w, allows w → held w n → ∀ m, held w m → m = n) :
    (¬ (∀ w, allows w → held w first → ∀ n, held w n → n = first)) ∧ ¬ circumscribes first := by
  have openCapacity := Aquinas.AssumingPerson.one_assumed_nature_does_not_exhaust_power first held allows actualOrder actual power
  exact ⟨openCapacity,fun encloses => openCapacity (bounds _ encloses)⟩

/-- III.3.7 arg. 1 and ad 1. The ordinary inference from distinct individual forms-in-matter to distinct supposits presupposes that each composition constitutes a new supposit. Under the supposition the two matter-compositions remain distinct while the receiving subject is one. -/
theorem individuation_of_composites_by_their_matter_can_leave_one_preexisting_person {Matter Nature Person : Type}
    (first other : Nature)
    (word : Person)
    (matter : Nature → Matter)
    (subject : Nature → Person)
    (sameSpecies : Nature → Nature → Prop)
    (species : sameSpecies first other)
    (division : matter first ≠ matter other)
    (one : subject first = word ∧ subject other = word) :
    (sameSpecies first other ∧ first ≠ other ∧ subject first = subject other) ∧ ¬ (∀ x y, sameSpecies x y → subject x = subject y → x = y) := by
  have distinct : first ≠ other := fun eq => division (congrArg matter eq)
  have shared := one.1.trans one.2.symm
  exact ⟨⟨species,distinct,shared⟩,fun rule => distinct (rule _ _ species shared)⟩

/-- III.3.7 arg. 2 and ad 2. The linguistic analogy tests how a plural name is imposed. One person can be clothed in a pair of different garments. Counting bearers of the concrete name then gives one, while counting garments gives at least two. The analogy concerns naming and does not reduce human nature to a garment. -/
theorem two_garments_can_ground_one_concrete_name_without_two_clothed_subjects {Garment Person : Type}
    (wearer : Person)
    (first other : Garment)
    (wears : Person → Garment → Prop)
    (clothed : Person → Prop)
    (two : first ≠ other)
    (both : wears wearer first ∧ wears wearer other)
    (oneBearer : ∀ p g, wears p g → p = wearer)
    (name : ∀ p, clothed p ↔ ∃ g, wears p g) :
    (∃ x y, x ≠ y ∧ wears wearer x ∧ wears wearer y) ∧ (clothed wearer ∧ ∀ p, clothed p → p = wearer) := by
  refine ⟨⟨first,other,two,both⟩,(name wearer).2 ⟨first,both.1⟩,?_⟩
  intro p g
  obtain ⟨v,h⟩ := (name p).1 g
  exact oneBearer _ _ h

/-- III.3.7 arg. 3 and ad 3. Distinguish relation to the person from constituent union within each humanity. Keep each soul united to its own body alone and every constituent personally united in the same divine subject. The objection’s proposed interchange of parts then fails. -/
theorem a_common_personal_union_to_every_part_does_not_unite_the_soul_of_one_nature_to_the_other_body {Part Person : Type}
    (soulA soulB bodyA bodyB : Part)
    (word : Person)
    (union : Part → Person → Prop)
    (forms : Part → Part → Prop)
    (distinct : bodyA ≠ bodyB)
    (allParts : union soulA word ∧ union bodyA word ∧ union soulB word ∧ union bodyB word)
    (pairs : forms soulA bodyA ∧ forms soulB bodyB)
    (ownBody : ∀ s a b, forms s a → forms s b → a = b) :
    (forms soulA bodyA ∧ forms soulB bodyB ∧ ¬ forms soulA bodyB) ∧ ¬ (∀ s b, union s word → union b word → forms s b) := by
  have separate : ¬ forms soulA bodyB := fun h => distinct (ownBody _ _ _ pairs.1 h)
  exact ⟨⟨pairs.1,pairs.2,separate⟩,fun all => separate (all _ _ allParts.1 allParts.2.2.2)⟩

/-- III.3.7 ad 3. The divine nature is one with the person eternally. Each humanity has its relation to that same person by temporal assumption. The common terminus gives no causal or personal priority to one assumed humanity over its fellow. -/
theorem subsistence_in_two_assumed_natures_need_not_be_a_relation_of_either_assuming_the_other {Nature Person : Type}
    (deity first other : Nature)
    (word : Person)
    (eternal subsists takes : Person → Nature → Prop)
    (acceptsNature : Nature → Nature → Prop)
    (prior : eternal word deity)
    (later : takes word first ∧ takes word other)
    (reception : ∀ p n, takes p n → subsists p n ∧ ¬ eternal p n)
    (principle : ∀ a b, acceptsNature a b → eternal word a) :
    (subsists word first ∧ subsists word other ∧ deity ≠ first) ∧ (¬ acceptsNature first other ∧ ¬ acceptsNature other first) := by
  have f := reception _ _ later.1
  have s := reception _ _ later.2
  exact ⟨⟨f.1,s.1,fun eq => f.2 (eq ▸ prior)⟩,⟨fun h => f.2 (principle _ _ h),fun h => s.2 (principle _ _ h)⟩⟩

end Aquinas.TwoHumanNaturesInOneSupposit
