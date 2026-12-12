import Scholasticism.Aquinas.OneRulerAndSeveralModesOfReceivingAnOrder

namespace Aquinas.Prima

/-- ST I. 108.2, arg. 1 Two senses of order. -/
theorem the_number_of_subordinate_ranks_does_not_determine_the_number_of_the_arrangements_that_contain_them
    (Rank Whole : Type)
    (first second : Rank)
    (society : Rank → Whole)
    (distinct : first ≠ second)
    (contained : society first = society second)
    : (∃ a b, a ≠ b ∧ society a = society b) ∧ ¬ (∀ a b, society a = society b → a = b) := by
  exact ⟨⟨first,second,distinct,contained⟩,fun all => distinct (all _ _ contained)⟩

/-- ST I. 108.2, arg. 2 An objection from common gifts. -/
theorem sharing_every_kind_of_gift_does_not_prevent_two_recipients_from_communicating_one_of_those_gifts_in_unequal_measure
    (Angel Gift : Type)
    (first second : Angel)
    (light : Gift)
    (has : Angel → Gift → Prop)
    (teaches : Angel → Gift → Nat)
    (common : ∀ a g, has a g)
    (measure : teaches first light < teaches second light)
    : (has first light ∧ has second light) ∧ ¬ (∀ a b g, has a g → has b g → teaches a g = teaches b g) := by
  exact ⟨⟨common _ _,common _ _⟩,fun all => Nat.ne_of_lt measure (all _ _ _ (common _ _) (common _ _))⟩

/-- ST I. 108.2, arg. 3 The three ecclesiastical ministries. -/
theorem dionysiuss_priest_and_hierarch_share_lower_functions_while_higher_functions_distinguish_their_offices
    (Minister : Type)
    (priest hierarch : Minister)
    (purges teaches consecrates : Minister → Prop)
    (common : purges priest ∧ purges hierarch ∧ teaches priest ∧ teaches hierarch)
    (completion : consecrates hierarch ∧ ¬ consecrates priest)
    : priest ≠ hierarch ∧ ¬ (∀ a b, purges a → purges b → teaches a → teaches b → (consecrates a ↔ consecrates b)) := by
  exact ⟨fun e => completion.2 (e ▸ completion.1),fun all => completion.2 ((all _ _ common.1 common.2.1 common.2.2.1 common.2.2.2).mpr completion.1)⟩

/-- ST I. 108.2, s. c. Four names in Ephesians. -/
theorem christs_exaltation_above_every_power_in_ephesians_is_compatible_with_different_orders_in_one_angelic_hierarchy
    (Order Hierarchy : Type)
    (first second : Order)
    (group : Order → Hierarchy)
    (underChrist : Order → Prop)
    (exalted : ∀ o, underChrist o)
    (ranks : first ≠ second)
    (assignment : group first = group second)
    : (∃ a b, a ≠ b ∧ group a = group b ∧ underChrist a ∧ underChrist b) ∧ ¬ (∀ a b, group a = group b → a = b) := by
  exact ⟨⟨first,second,ranks,assignment,exalted _,exalted _⟩,fun all => ranks (all _ _ assignment)⟩

/-- ST I. 108.2, co. Different tasks of a single city. -/
theorem the_distinct_acts_of_judge_and_fighter_can_mark_two_orders_of_office_in_a_single_city
    (Member Task : Type)
    (judge fighter : Member)
    (civic : Member → Prop)
    (work officeKind : Member → Task)
    (orderOf : Member → Member)
    (membership : civic judge ∧ civic fighter)
    (duties : work judge ≠ work fighter)
    (characteristic : ∀ x, work x = officeKind (orderOf x))
    : (civic judge ∧ civic fighter) ∧ orderOf judge ≠ orderOf fighter := by
  exact ⟨membership,the_orders_of_a_hierarchy_are_distinguished_by_office Member Task judge fighter work orderOf officeKind duties characteristic⟩

/-- ST I. 108.2, co. Beginning, middle and end. -/
theorem reducing_many_offices_to_three_grades_also_requires_a_middle_grade_and_exhaustion_by_the_three
    (Office Grade : Type)
    (upper intermediate lower : Grade)
    (a b c : Office)
    (degree : Office → Grade)
    (distinct : upper ≠ intermediate ∧ upper ≠ lower ∧ intermediate ≠ lower)
    (present : degree a = upper ∧ degree b = intermediate ∧ degree c = lower)
    (exhaustive : ∀ o, degree o = upper ∨ degree o = intermediate ∨ degree o = lower)
    : (a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧ (∀ g, (∃ o, degree o = g) ↔ (g = upper ∨ g = intermediate ∨ g = lower)) := by
  refine ⟨⟨fun e => distinct.1 (present.1.symm.trans ((congrArg degree e).trans present.2.1)),fun e => distinct.2.1 (present.1.symm.trans ((congrArg degree e).trans present.2.2)),fun e => distinct.2.2 (present.2.1.symm.trans ((congrArg degree e).trans present.2.2))⟩,?_⟩
  intro g
  constructor
  · rintro ⟨o,rfl⟩
    exact exhaustive o
  · rintro (rfl | rfl | rfl)
    · exact ⟨a,present.1⟩
    · exact ⟨b,present.2.1⟩
    · exact ⟨c,present.2.2⟩

/-- ST I. 108.2, ad 1 Order as arrangement and order as grade. -/
theorem the_order_that_comprehends_several_grades_can_be_one_although_two_of_its_grades_are_distinct
    (Grade Hierarchy : Type)
    (senior junior : Grade)
    (contains : Hierarchy → Grade → Prop)
    (whole : Hierarchy)
    (degrees : senior ≠ junior)
    (held : contains whole senior ∧ contains whole junior)
    : (∃ h, contains h senior ∧ contains h junior) ∧ ¬ (∀ h a b, contains h a → contains h b → a = b) := by
  exact ⟨⟨whole,held⟩,fun all => degrees (all _ _ _ held.1 held.2)⟩

/-- ST I. 108.2, ad 2 What the master can teach. -/
theorem two_knowers_can_possess_the_same_gift_while_only_one_can_communicate_what_is_known
    (Person : Type)
    (master pupil : Person)
    (knows teaches : Person → Prop)
    (knowledge : knows master ∧ knows pupil)
    (power : teaches master ∧ ¬ teaches pupil)
    : (knows pupil ∧ ¬ teaches pupil) ∧ master ≠ pupil ∧ ¬ (∀ a, knows a → teaches a) := by
  exact ⟨⟨knowledge.2,power.2⟩,fun e => power.2 (e ▸ power.1),fun all => power.2 (all _ knowledge.2)⟩

/-- ST I. 108.2, ad 3 The least in the kingdom. -/
theorem taking_the_least_in_the_kingdom_as_an_angel_requires_an_identification_beyond_the_comparison_of_john_with_one_greater
    (Person : Type)
    (angel christ : Person)
    (compared : Person → Prop)
    (isAngelicCreature : Person → Prop)
    (witnesses : compared angel ∧ compared christ)
    (classes : isAngelicCreature angel ∧ ¬ isAngelicCreature christ)
    : (∃ p, compared p ∧ isAngelicCreature p) ∧ (∃ p, compared p ∧ ¬ isAngelicCreature p) ∧ ¬ (∀ p, compared p → isAngelicCreature p) := by
  exact ⟨⟨angel,witnesses.1,classes.1⟩,⟨christ,witnesses.2,classes.2⟩,fun all => classes.2 (all _ witnesses.2)⟩

/-- ST I. 108.2, ad 3 What follows on the angelic reading. -/
theorem if_even_the_least_angel_can_perform_the_three_acts_their_bare_possession_cannot_distinguish_two_heavenly_orders
    (Minister Office : Type)
    (bishop low high : Minister)
    (angel purges illuminates perfects : Minister → Prop)
    (office : Minister → Office)
    (episcopal : purges bishop ∧ illuminates bishop ∧ perfects bishop)
    (elevation : ∀ x, angel x → (purges bishop → purges x) ∧ (illuminates bishop → illuminates x) ∧ (perfects bishop → perfects x))
    (heavenly : angel low ∧ angel high)
    (ranks : office low ≠ office high)
    : (∀ x, angel x → purges x ∧ illuminates x ∧ perfects x) ∧ (purges low ∧ illuminates high) ∧ office low ≠ office high := by
  have acts : ∀ x, angel x → purges x ∧ illuminates x ∧ perfects x := by
    intro x hx
    have e := elevation x hx
    exact ⟨e.1 episcopal.1,e.2.1 episcopal.2.1,e.2.2 episcopal.2.2⟩
  exact ⟨acts,⟨(acts _ heavenly.1).1,(acts _ heavenly.2).2.1⟩,ranks⟩

end Aquinas.Prima
