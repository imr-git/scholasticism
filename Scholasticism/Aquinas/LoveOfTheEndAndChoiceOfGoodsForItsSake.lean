import Scholasticism.Aquinas.NaturalLoveAnIntellectualNatureAndThePriorityOfKnowledge

namespace Aquinas.Prima

/-- ST I. 60.2, arg. 1 The two authorities in the objection. -/
theorem distinguishing_intellectual_from_discursive_love_excludes_angelic_election_only_under_a_universal_requirement_of_inquiry
    (Kind : Type)
    (angelic elective inquired : Kind → Prop)
    (angelicMode : ∀ x, angelic x → ¬ inquired x)
    (humanRuleGeneralized : ∀ x, elective x → inquired x)
    : ∀ x, angelic x → ¬ elective x := by
  intro x angel choice
  exact angelicMode _ angel (humanRuleGeneralized _ choice)

/-- ST I. 60.2, arg. 2 The proposed parallel of knowledge and love. -/
theorem the_natural_mode_of_knowing_an_option_determines_its_mode_of_love_only_if_every_corresponding_mode_is_transferred
    (Kind : Type)
    (option : Kind)
    (knownNaturally lovedByChoice : Kind → Prop)
    (insight : knownNaturally option)
    (derivation : lovedByChoice option)
    : ¬ (∀ x, knownNaturally x → ¬ lovedByChoice x) ∧ ¬ (∀ x, lovedByChoice x → ¬ knownNaturally x) := by
  exact ⟨fun all => all _ insight derivation,fun all => all _ derivation insight⟩

/-- ST I. 60.2, s. c. Imputability supplies an elective instance. -/
theorem an_angelic_love_that_merits_or_demerits_cannot_be_merely_natural_under_the_given_rule_of_imputability
    (Kind : Type)
    (act : Kind)
    (merelyNatural elective merits demerits : Kind → Prop)
    (imputation : merits act ∨ demerits act)
    (natural : ∀ x, merelyNatural x → ¬ merits x ∧ ¬ demerits x)
    (modes : merelyNatural act ∨ elective act)
    : elective act ∧ ¬ merelyNatural act := by
  have n : ¬ merelyNatural act := fun m => imputation.elim (natural _ m).1 (natural _ m).2
  exact ⟨modes.resolve_left n,n⟩

/-- ST I. 60.2, co. Aristotle’s order of the end and the means. -/
theorem the_end_can_be_first_in_practical_reasoning_and_later_in_the_performance_that_obtains_it
    (Kind : Type)
    (endGood means : Kind)
    (orderInReason orderInAction : Kind → Nat)
    (intention : orderInReason endGood < orderInReason means)
    (execution : orderInAction means < orderInAction endGood)
    : endGood ≠ means ∧ ¬ (∀ x y, orderInReason x < orderInReason y → orderInAction x < orderInAction y) := by
  constructor
  · intro e
    subst means
    omega
  · intro transfer
    have reverse := transfer _ _ intention
    omega

/-- ST I. 60.2, co. The end common to more than one route. -/
theorem a_naturally_loved_end_can_ground_the_choice_of_a_means_even_when_the_end_does_not_require_that_one_means
    (Person Kind : Type)
    (angel : Person)
    (final first second : Kind)
    (naturalEnd chosen : Person → Kind → Prop)
    (toward : Kind → Kind → Prop)
    (choice : chosen angel first)
    (order : ∀ a m, chosen a m → (∃ e, naturalEnd a e ∧ toward m e))
    (fixed : ∀ e, naturalEnd angel e → e = final)
    (otherMeans : toward second final ∧ ¬ chosen angel second)
    : (naturalEnd angel final ∧ toward first final) ∧ ¬ (∀ m, toward m final → chosen angel m) := by
  have any := natural_love_of_the_end_grounds_elective_love Person Kind angel chosen naturalEnd toward ⟨first,choice⟩ order
  obtain ⟨e,_,ne,_,_⟩ := any
  obtain ⟨t,nt,r⟩ := order angel first choice
  exact ⟨⟨(fixed _ ne) ▸ ne,(fixed _ nt) ▸ r⟩,fun all => otherMeans.2 (all _ otherMeans.1)⟩

/-- ST I. 60.2, co. The limit stated at the end of the determination. -/
theorem perfection_of_natural_knowledge_and_the_choice_of_a_subordinate_good_can_coexist_without_making_nature_sufficient_for_supernatural_goods
    (Kind : Type)
    (chosenMeans mystery : Kind)
    (naturallyAccessible known chosen needsGrace : Kind → Prop)
    (perfect : ∀ x, naturallyAccessible x → known x)
    (means : naturallyAccessible chosenMeans ∧ chosen chosenMeans)
    (supernatural : needsGrace mystery)
    (limit : ∀ x, needsGrace x → ¬ naturallyAccessible x)
    : (known chosenMeans ∧ chosen chosenMeans) ∧ ¬ naturallyAccessible mystery ∧ chosenMeans ≠ mystery := by
  have n := limit _ supernatural
  exact ⟨⟨perfect _ means.1,means.2⟩,n,fun e => n (e ▸ means.1)⟩

/-- ST I. 60.2, ad 1 Application of the answer on free choice. -/
theorem immediate_practical_judgment_supplies_the_elective_case_excluded_by_the_objectors_definition_of_rational_love
    (Kind : Type)
    (human angel : Kind)
    (chosen judged uncertain examined : Kind → Prop)
    (practical : ∀ x, chosen x → judged x)
    (inquiry : ∀ x, judged x → uncertain x → examined x)
    (humanChoice : chosen human ∧ uncertain human)
    (angelChoice : chosen angel ∧ ¬ examined angel)
    : (chosen angel ∧ judged angel) ∧ ¬ (∀ x, chosen x → examined x) := by
  have k := the_need_for_inquiry_in_an_uncertain_human_choice_leaves_open_choice_on_an_immediate_practical_judgment Kind human angel chosen judged uncertain examined practical inquiry humanChoice angelChoice
  exact ⟨⟨angelChoice.1,k.2.1⟩,k.2.2⟩

/-- ST I. 60.2, ad 2 The reply to the second objection. -/
theorem the_cross_reference_to_the_answer_allows_one_option_both_to_be_known_naturally_and_to_be_chosen_for_the_end
    (Kind : Type)
    (option beyond : Kind)
    (accessible known chosen graceRequired : Kind → Prop)
    (complete : ∀ x, accessible x → known x)
    (means : accessible option ∧ chosen option)
    (mystery : graceRequired beyond)
    (limit : ∀ x, graceRequired x → ¬ accessible x)
    : (∃ x, accessible x ∧ known x ∧ chosen x) ∧ ¬ accessible beyond := by
  have k := perfection_of_natural_knowledge_and_the_choice_of_a_subordinate_good_can_coexist_without_making_nature_sufficient_for_supernatural_goods Kind option beyond accessible known chosen graceRequired complete means mystery limit
  exact ⟨⟨option,means.1,k.1⟩,k.2.1⟩

end Aquinas.Prima
