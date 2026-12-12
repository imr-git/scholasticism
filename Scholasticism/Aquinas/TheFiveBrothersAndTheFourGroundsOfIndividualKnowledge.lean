import Scholasticism.Aquinas.IsidoresForeknowledgeAndTheTwoGradesOfKnowledgeOfNaturalThings

namespace Aquinas.Prima

/-- ST I. 89.4, arg. 1 What the earlier denial of direct singular knowledge covers. -/
theorem the_loss_of_direct_singular_apprehension_by_abstraction_does_not_remove_every_intellectual_route
    (Object : Type)
    (person : Object)
    (directByAbstraction byImpression knownIntellectually : Object → Prop)
    (abstractLimit : ¬ directByAbstraction person)
    (communication : byImpression person)
    (reception : ∀ x, byImpression x → knownIntellectually x)
    : (knownIntellectually person ∧ ¬ directByAbstraction person) ∧ ¬ (∀ x, knownIntellectually x → directByAbstraction x) := by
  have known := reception _ communication
  exact ⟨⟨known,abstractLimit⟩,fun all => abstractLimit (all _ known)⟩

/-- ST I. 89.4, arg. 2 A determinate individual and a determinate science. -/
theorem lack_of_a_complete_account_of_a_species_can_coexist_with_recognition_of_a_particular_relative
    (Person Kind : Type)
    (brother : Person)
    (kindOf : Person → Kind)
    (relative recognized : Person → Prop)
    (givesFullAccount : Kind → Prop)
    (kin : relative brother)
    (discrimination : ∀ p, relative p → recognized p)
    (limitCase : ¬ givesFullAccount (kindOf brother))
    : recognized brother ∧ ¬ (∀ p, recognized p → givesFullAccount (kindOf p)) := by
  have h := discrimination _ kin
  exact ⟨h,fun all => limitCase (all _ h)⟩

/-- ST I. 89.4, arg. 3 The equal-reason premise. -/
theorem the_inference_from_one_known_individual_to_all_requires_equal_reasons_for_each_individual
    (Person : Type)
    (familiar stranger : Person)
    (related known : Person → Prop)
    (one : related familiar)
    (other : ¬ related stranger)
    (access : ∀ p, known p ↔ related p)
    : (∃ p, known p) ∧ ¬ (∀ p, known p) ∧ ¬ (∀ p, ¬ known p) := by
  have r := some_singulars_are_known_without_a_universal_range_over_them Person familiar stranger related known one other access
  exact ⟨r.1,r.2,fun none => r.1.elim (fun p h => none p h)⟩

/-- ST I. 89.4, s. c. The rich man’s five brothers. -/
theorem the_rich_mans_five_brothers_provide_individual_witnesses_without_identifying_everyone_on_earth
    (Person : Type)
    (brother : Nat → Person)
    (known : Person → Prop)
    (stranger : Person)
    (family : ∀ i, i < 5 → known (brother i))
    (individuality : ∀ i j, i < 5 → j < 5 → brother i = brother j → i = j)
    (outside : ¬ known stranger)
    : (∃ x y, x ≠ y ∧ known x ∧ known y) ∧ ¬ (∀ x, known x) := by
  have first := family 0 (by decide)
  have fifth := family 4 (by decide)
  have diff : brother 0 ≠ brother 4 := fun eq => (by decide : (0 : Nat) ≠ 4) (individuality 0 4 (by decide) (by decide) eq)
  exact ⟨⟨_,_,diff,first,fifth⟩,fun all => outside (all _)⟩

/-- ST I. 89.4, co. Knowing a universal cause and receiving an individual likeness. -/
theorem participated_likenesses_of_individuating_principles_explain_why_the_other_route_can_reach_an_individual
    (Individual Kind Mark : Type)
    (first second : Individual)
    (species : Individual → Kind)
    (impression : Individual → Mark)
    (alike : species first = species second)
    (distinct : impression first ≠ impression second)
    : first ≠ second ∧ ¬ (∃ makeMark : Kind → Mark, ∀ x, makeMark (species x) = impression x) := by
  refine ⟨fun eq => distinct (congrArg impression eq),?_⟩
  rintro ⟨f,h⟩
  exact distinct ((h _).symm.trans ((congrArg f alike).trans (h _)))

/-- ST I. 89.4, co. Four ways an individual can be determinate for the soul. -/
theorem each_of_four_determinate_relations_supplies_a_route_to_this_singular_without_extending_the_route_to_all_singulars
    (Person : Type)
    (relative stranger : Person)
    (prior affection kin ordained known : Person → Prop)
    (contact : kin relative)
    (apart : ¬ prior stranger ∧ ¬ affection stranger ∧ ¬ kin stranger ∧ ¬ ordained stranger)
    (scope : ∀ x, known x ↔ prior x ∨ affection x ∨ kin x ∨ ordained x)
    : known relative ∧ ¬ known stranger ∧ ¬ (∀ x, known x) := by
  have hx := (scope _).mpr (Or.inr (Or.inr (Or.inl contact)))
  have no : ¬ known stranger := by
    intro h
    rcases (scope _).mp h with a|b|c|d
    · exact apart.1 a
    · exact apart.2.1 b
    · exact apart.2.2.1 c
    · exact apart.2.2.2 d
  exact ⟨hx,no,fun law => no (law _)⟩

/-- ST I. 89.4, ad 1 The restriction on the former mode. -/
theorem a_prohibition_indexed_to_abstraction_applies_to_a_received_form_only_if_that_form_is_abstracted
    (Form : Type)
    (infused : Form)
    (abstracted identifies : Form → Prop)
    (restriction : ∀ f, abstracted f → ¬ identifies f)
    (received : identifies infused)
    : ¬ abstracted infused ∧ ¬ (∀ f, ¬ identifies f) := by
  exact ⟨fun h => restriction _ h received,fun all => all _ received⟩

/-- ST I. 89.4, ad 2 How a species or an individual becomes determinate. -/
theorem a_determinate_link_can_select_one_person_without_selecting_every_other_instance_of_the_same_species
    (Person Kind : Type)
    (relative stranger : Person)
    (species : Person → Kind)
    (linked : Person → Prop)
    (same : species relative = species stranger)
    (present : linked relative)
    (missing : ¬ linked stranger)
    : relative ≠ stranger ∧ ¬ (∃ rule : Kind → Prop, ∀ p, linked p ↔ rule (species p)) := by
  refine ⟨fun eq => missing (eq ▸ present),?_⟩
  rintro ⟨f,h⟩
  exact missing ((h _).mpr (same ▸ (h _).mp present))

/-- ST I. 89.4, ad 3 Unequal reasons for the two individuals. -/
theorem the_objection_fails_when_one_individual_has_a_relation_the_other_lacks
    (Person : Type)
    (knownOne unknownOne : Person)
    (determined known : Person → Prop)
    (one : determined knownOne)
    (other : ¬ determined unknownOne)
    (access : ∀ x, known x ↔ determined x)
    : ¬ ((∃ x, known x) → (∀ x, known x)) ∧ ¬ ((∃ x, ¬ known x) → (∀ x, ¬ known x)) := by
  have yes := (access _).mpr one
  have no := fun h => other ((access _).mp h)
  exact ⟨fun law => no (law ⟨_,yes⟩ _),fun law => law ⟨_,no⟩ _ yes⟩

end Aquinas.Prima
