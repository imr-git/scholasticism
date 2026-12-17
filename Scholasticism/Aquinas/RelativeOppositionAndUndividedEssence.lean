import Scholasticism.Aquinas.ExistenceAndTheSignificationOfRelation

namespace Aquinas.Prima

/-- ST I. 28.3, arg. 1 The valid transitivity principle. -/
theorem ordinary_identity_with_a_common_third_is_transitive_and_excludes_a_distinct_pair
    (Kind : Type)
    (paternity filiation essence : Kind)
    (paternal : paternity = essence)
    (filial : filiation = essence)
    : paternity = filiation ∧ ¬ (paternity ≠ filiation) := by
  have h := paternal.trans filial.symm
  exact ⟨h,fun n => n h⟩

/-- ST I. 28.3, arg. 2 Comparing fatherhood and sonship to goodness and power. -/
theorem the_argument_from_goodness_and_power_requires_a_general_transfer_between_pairs_of_different_concepts
    (Kind : Type)
    (goodness power paternity filiation : Kind)
    (account nature : Kind → Kind)
    (opposed : Kind → Kind → Prop)
    (attributes : account goodness ≠ account power ∧ nature goodness = nature power)
    (attributePair : ¬ opposed goodness power)
    (personal : account paternity ≠ account filiation ∧ nature paternity = nature filiation)
    (parity : ∀ a b c d, account a ≠ account b → nature a = nature b → ¬ opposed a b → account c ≠ account d → nature c = nature d → ¬ opposed c d)
    : ¬ opposed paternity filiation := parity _ _ _ _ attributes.1 attributes.2 attributePair personal.1 personal.2

/-- ST I. 28.3, arg. 3 Which things undergo procession. -/
theorem requiring_one_relation_to_produce_the_other_would_remove_every_distinction_between_them
    (Kind : Type)
    (paternity filiation : Kind)
    (arises distinguished : Kind → Kind → Prop)
    (noBirth : ¬ arises paternity filiation ∧ ¬ arises filiation paternity)
    (strict : ∀ a b, distinguished a b → arises a b ∨ arises b a)
    : ¬ distinguished paternity filiation := fun h => (strict _ _ h).elim noBirth.1 noBirth.2

/-- ST I. 28.3, s. c. What accounts for the plurality confessed. -/
theorem boethiuss_relational_account_of_three_persons_requires_a_real_ground_distinguishing_some_personal_pair
    (Person Kind : Type)
    (father son : Person)
    (person : Person → Prop)
    (ground : Kind → Person → Person → Prop)
    (realRelation : Kind → Prop)
    (profession : person father ∧ person son ∧ father ≠ son)
    (boethius : ∀ p q, person p → person q → p ≠ q → (∃ r, realRelation r ∧ ground r p q))
    : (∃ r, realRelation r ∧ ground r father son) ∧ ¬ (∀ r, ¬ realRelation r) := by
  have h := boethius _ _ profession.1 profession.2.1 profession.2.2
  obtain ⟨r,g,t⟩ := h
  exact ⟨⟨r,g,t⟩,fun n => n r g⟩

/-- ST I. 28.3, co. Real opposition and its ground. -/
theorem the_formal_opposition_of_a_real_relation_yields_distinct_ends_without_a_second_divine_essence
    (Kind : Type)
    (paternal filial : Kind)
    (essence : Kind → Kind)
    (actualOrigin opposed : Kind → Kind → Prop)
    (occurrence : actualOrigin paternal filial)
    (inclusion : ∀ a b, actualOrigin a b → opposed a b)
    (opposition : ∀ a, ¬ opposed a a)
    (simplicity : essence paternal = essence filial)
    : (paternal ≠ filial ∧ essence paternal = essence filial) ∧ ¬ (∀ a b, essence a = essence b → ¬ opposed a b) := by
  have o1 := inclusion _ _ occurrence
  have h := opposed_relations_distinguish_without_dividing_essence Kind Kind paternal filial essence opposed o1 opposition simplicity
  exact ⟨h,fun r => r _ _ h.2 o1⟩

/-- ST I. 28.3, ad 1 Aristotle on acting and undergoing. -/
theorem the_one_motion_in_teaching_and_learning_can_be_considered_from_two_opposed_directions
    (Kind : Type)
    (action passion teacher learner motion : Kind)
    (actuality startsAt : Kind → Kind)
    (single : actuality action = motion ∧ actuality passion = motion)
    (directions : startsAt action = teacher ∧ startsAt passion = learner)
    (persons : teacher ≠ learner)
    : actuality action = actuality passion ∧ action ≠ passion ∧ ¬ (∀ a b, actuality a = actuality b → a = b) := by
  have h := single.1.trans single.2.symm
  have n : action ≠ passion := fun e => persons (directions.1.symm.trans ((congrArg startsAt e).trans directions.2))
  exact ⟨h,n,fun f => n (f _ _ h)⟩

/-- ST I. 28.3, ad 1 The application to divine origin. -/
theorem sharing_an_essential_projection_does_not_identify_the_subject_named_as_begetter_and_the_subject_named_as_begotten
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (begets : Person → Person → Prop)
    (generation : begets father son)
    (irreflexive : ∀ p, ¬ begets p p)
    (common : nature son = nature father)
    : (∃ n, nature father = n ∧ nature son = n) ∧ (son ≠ father ∧ ¬ (∀ p q, nature p = nature q → p = q)) := by
  have h := Lombard.to_be_what_the_father_is_and_to_be_who_the_father_is_have_different_truth_conditions_for_the_son father son nature begets generation irreflexive common
  exact ⟨⟨nature father,rfl,h.1⟩,h.2⟩

/-- ST I. 28.3, ad 2 The missing common feature. -/
theorem the_absence_of_relative_opposition_in_power_and_goodness_blocks_the_transfer_to_fatherhood
    (Kind : Type)
    (power goodness fatherhood sonship : Kind)
    (essence : Kind → Kind)
    (opposed : Kind → Kind → Prop)
    (attributes : essence power = essence goodness ∧ ¬ opposed power goodness)
    (relations : essence fatherhood = essence sonship ∧ opposed fatherhood sonship)
    : (∃ a b, essence a = essence b ∧ ¬ opposed a b) ∧ ¬ (∀ a b, essence a = essence b → ¬ opposed a b) := ⟨⟨power,goodness,attributes⟩,fun h => h _ _ relations.1 relations.2⟩

/-- ST I. 28.3, ad 3 The bearers of the origin and its two directions. -/
theorem two_opposite_roles_can_derive_from_one_personal_origin_without_either_role_producing_the_other
    (Person Kind : Type)
    (father son : Person)
    (paternity filiation : Kind)
    (sourceOf : Kind → Person)
    (begets : Person → Person → Prop)
    (originates : Kind → Kind → Prop)
    (origin : begets father son)
    (noSelf : ∀ p, ¬ begets p p)
    (assignment : sourceOf paternity = father ∧ sourceOf filiation = son)
    (noProcessionOfRelations : ¬ originates paternity filiation ∧ ¬ originates filiation paternity)
    : paternity ≠ filiation ∧ ¬ (∀ a b, a ≠ b → originates a b ∨ originates b a) := by
  have n : paternity ≠ filiation := by
    intro e
    have same := assignment.1.symm.trans ((congrArg sourceOf e).trans assignment.2)
    exact noSelf son (same ▸ origin)
  exact ⟨n,fun r => (r _ _ n).elim noProcessionOfRelations.1 noProcessionOfRelations.2⟩

end Aquinas.Prima
