import Scholasticism.Aquinas.MoralCommand

namespace Aquinas.OneHumanDeedAndItsDistinctActs

/-- I-II.17.3 co., ad 1, applying I-II.16.4. The will uses reason to deliberate before choice, reason commands after choice, and the person addressed carries out the deed. The ordering of the acts persists when someone issues the command to another. -/
theorem deliberative_use_precedes_command_while_executive_use_can_fall_to_another_agent {Act Person : Type}
    (deliberate selection direct execute : Act)
    (issuer hearer : Person)
    (agent : Act → Person)
    (prior : Act → Act → Prop)
    (counsel : prior deliberate selection)
    (decision : prior selection direct)
    (effect : prior direct execute)
    (strict : ∀ x y, prior x y → ¬ prior y x)
    (transitive : ∀ x y z, prior x y → prior y z → prior x z)
    (personal : agent direct = issuer ∧ agent execute = hearer)
    (interpersonal : issuer ≠ hearer) :
    (prior deliberate direct ∧ prior direct execute ∧ deliberate ≠ execute) ∧ agent direct ≠ agent execute := by
  have later := transitive _ _ _ decision effect
  have sides := Aquinas.MoralUse.executive_use_follows_choice prior deliberate selection execute counsel later strict
  exact ⟨⟨transitive _ _ _ sides.1 decision,effect,sides.2.2⟩,fun same => interpersonal (personal.1.symm.trans (same.trans personal.2))⟩

/-- I-II.17.4 arg.1, s.c., co. and ad 1. The superior power gives the form and the subordinate power executes. Their operations are distinct as components but belong to the one directed deed. Aristotle’s acting and being acted on illustrate the dependence. -/
theorem distinguishing_the_directive_power_from_the_executor_does_not_split_the_complete_human_deed {Part Whole : Type}
    (order performance : Part)
    (deed : Whole)
    (belongs : Part → Whole)
    (formal material : Part → Prop)
    (directive : formal order)
    (acted : material performance)
    (roles : ∀ p, formal p → ¬ material p)
    (form : belongs order = deed)
    (matter : belongs performance = deed) :
    (belongs order = belongs performance ∧ order ≠ performance) ∧ ¬ (∀ p q, belongs p = belongs q → p = q) := by
  have whole := Aquinas.MoralCommand.command_and_execution_one_human_deed belongs formal material order performance deed directive acted roles form matter
  exact ⟨whole,fun rule => whole.2 (rule _ _ whole.1)⟩

/-- I-II.17.4 arg.2, ad 2. A failed command shows the components are separable in occurrence. Consider another occasion with both directive and execution. Separation on the first occasion does not establish two wholes on the second. -/
theorem a_command_can_be_issued_without_execution_although_both_belong_to_one_completed_deed {Occasion : Type}
    (failed completed : Occasion)
    (issues executes oneWhole : Occasion → Prop)
    (failure : issues failed ∧ ¬ executes failed)
    (performance : issues completed ∧ executes completed)
    (directed : ∀ occasion, issues occasion → executes occasion → oneWhole occasion) :
    (failed ≠ completed ∧ oneWhole completed) ∧ ¬ (∀ occasion, issues occasion → executes occasion) := by
  exact ⟨⟨fun same => failure.2 (same ▸ performance.2),directed _ performance.1 performance.2⟩,fun all => failure.2 (all _ failure.1)⟩

/-- I-II.17.4 arg.3, ad 3. One part may be prior while both belong to the same whole. Aquinas illustrates the qualified priority by soul and body and by the heart and the other members. -/
theorem priority_within_an_ordered_whole_need_not_be_priority_between_two_wholes {Part Whole : Type}
    (director executor : Part)
    (wholeOf : Part → Whole)
    (prior : Part → Part → Prop)
    (earlier : prior director executor)
    (directed : wholeOf director = wholeOf executor)
    (strict : ∀ x, ¬ prior x x) :
    (director ≠ executor ∧ wholeOf director = wholeOf executor) ∧ ¬ (∀ p q, prior p q → wholeOf p ≠ wholeOf q) := by
  exact ⟨⟨fun same => strict executor (same ▸ earlier),directed⟩,fun separate => separate _ _ earlier directed⟩

/-- I-II.17.4 co. The examples of a people and a heap give unity by order or composition. A species gives unity in concept. Neither the collective nor the specific predicate erases numerical distinction of the members. -/
theorem one_species_or_one_collection_can_include_numerically_distinct_beings {Group Member Species : Type}
    (a b : Member)
    (groupOf : Member → Group)
    (speciesOf : Member → Species)
    (two : a ≠ b)
    (gathered : groupOf a = groupOf b)
    (kind : speciesOf a = speciesOf b) :
    ¬ (∀ x y, groupOf x = groupOf y → x = y) ∧ ¬ (∀ x y, speciesOf x = speciesOf y → x = y) := by
  exact ⟨fun rule => two (rule _ _ gathered),fun rule => two (rule _ _ kind)⟩

end Aquinas.OneHumanDeedAndItsDistinctActs
