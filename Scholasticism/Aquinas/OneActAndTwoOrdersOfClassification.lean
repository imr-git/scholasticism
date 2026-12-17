import Scholasticism.Aquinas.MoralGoodness

namespace Aquinas.OneActAndTwoOrdersOfClassification

/-- I–II.18.7 arg. 1, co. and ad 1. Theft with an adulterous aim realizes both faults. An independently motivated theft and pursuit of adultery without theft show why the contingent conjunction does not subordinate either entire kind to the other. -/
theorem an_act_can_belong_to_two_moral_kinds_neither_of_which_contains_the_other {Act : Type}
    (combined otherTheft otherPursuit : Act)
    (theft adulterousAim : Act → Prop)
    (both : theft combined ∧ adulterousAim combined)
    (onlyTheft : theft otherTheft ∧ ¬ adulterousAim otherTheft)
    (onlyPursuit : adulterousAim otherPursuit ∧ ¬ theft otherPursuit) :
    (∃ a, theft a ∧ adulterousAim a) ∧ ¬ (∀ a, theft a → adulterousAim a) ∧ ¬ (∀ a, adulterousAim a → theft a) := by
  obtain ⟨witness,no⟩ := Aquinas.MoralGoodness.accidentally_conjoined_species_can_diverge theft adulterousAim combined otherTheft both onlyTheft
  exact ⟨witness,no,fun all => onlyPursuit.2 (all _ onlyPursuit.1)⟩

/-- I–II.18.7 s.c. A model of the objection from indefinitely many ends. Every indexed further purpose is compatible with the fixed exterior kind. No proposed bound exhausts the compatible purposes. This is a countermodel to a bounded enumeration, not an identification of the purposes with intrinsically different species of theft. -/
theorem a_fixed_exterior_description_need_not_bound_the_further_purposes :
    ∃ (exterior : Nat → Unit) (purpose : Nat → Nat),
      (∀ i, exterior i = ()) ∧ (∀ bound, ∃ i, exterior i = () ∧ bound < purpose i) :=
  ⟨fun _ => (), id, fun _ => rfl, fun b => ⟨b+1, rfl, Nat.lt_succ_self b⟩⟩

/-- I–II.18.7 co. In the per se case, a particular act that orders a subordinate undertaking to the common goal falls within the fuller range of means ordered to that end. Another means to the end shows which inclusion is proper. -/
theorem the_determination_by_a_particular_means_falls_under_its_per_se_end {Act : Type}
    (specificWork directedToCommonGoal : Act → Prop)
    (another : Act)
    (perSe : ∀ a, specificWork a → directedToCommonGoal a)
    (differentMeans : directedToCommonGoal another ∧ ¬ specificWork another) :
    (∀ a, specificWork a → directedToCommonGoal a) ∧ ¬ (∀ a, directedToCommonGoal a → specificWork a) := by
  exact ⟨perSe,fun all => differentMeans.2 (all another differentMeans.1)⟩

/-- I–II.18.7 co. Aquinas contrasts further specification of being footed by number of feet with introducing wings after a division by rationality. The former entails the previous difference on its own. A counterinstance defeats a proposed entailment for an unrelated criterion. -/
theorem a_valid_subdivision_determines_the_difference_already_introduced {Subject : Type}
    (twoFooted footed secondDivision priorDifference : Subject → Prop)
    (counterexample : Subject)
    (determines : ∀ x, twoFooted x → footed x)
    (unrelated : secondDivision counterexample ∧ ¬ priorDifference counterexample) :
    (∀ x, twoFooted x → footed x) ∧ ¬ (∀ x, secondDivision x → priorDifference x) := by
  exact ⟨determines,fun rule => unrelated.2 (rule _ unrelated.1)⟩

/-- I–II.18.7 arg. 2 and ad 2. The objector uses the place of the end in execution to infer its status as the last specific difference. A means is chosen for the end and performed before that end is realized, so the two orderings may reverse. -/
theorem what_is_last_in_execution_can_be_prior_in_the_order_of_intention {Term : Type}
    (goal means : Term)
    (earlierInExecution earlierInIntention : Term → Term → Prop)
    (performance : earlierInExecution means goal)
    (deliberation : earlierInIntention goal means)
    (strict : ∀ x y, earlierInIntention x y → ¬ earlierInIntention y x) :
    ¬ (∀ x y, earlierInExecution x y → earlierInIntention x y) := by
  exact fun transfer => strict _ _ deliberation (transfer _ _ performance)

/-- I–II.18.7 arg. 3 and ad 3. A difference actualizes a genus, but the genus also contributes formally to the definition insofar as it is less contracted. For a proper species, being that genus is necessary while the genus alone does not determine this species. -/
theorem a_more_general_part_of_a_definition_can_be_formal_without_being_more_specific {Subject : Type}
    (genus species : Subject → Prop)
    (member outside : Subject)
    (inSpecies : species member)
    (essential : ∀ x, species x → genus x)
    (lessRestricted : genus outside ∧ ¬ species outside) :
    (species member ∧ genus member) ∧ ¬ (∀ x, genus x → species x) := by
  exact ⟨⟨inSpecies,essential _ inSpecies⟩,fun rule => lessRestricted.2 (rule _ lessRestricted.1)⟩

end Aquinas.OneActAndTwoOrdersOfClassification
