import Scholasticism.Aquinas.TheSiteOfFormationAndTheDwellingReceivedAsAGift

namespace Aquinas.Prima

/-- ST I. 103.1, arg. 1 Who needs to know the end?. -/
theorem lack_of_knowledge_in_a_natural_agent_excludes_its_conscious_selection_of_the_end_without_excluding_direction_toward_it
    (Being : Type)
    (agent instrument : Being)
    (knows selects directed : Being → Prop)
    (knowledge : knows agent ∧ ¬ knows instrument)
    (purpose : directed instrument)
    (selfRule : ∀ p, selects p → knows p)
    : (directed instrument ∧ ¬ selects instrument) ∧ ¬ (∀ p, directed p → knows p) := by
  exact ⟨⟨purpose,fun h => knowledge.2 (selfRule _ h)⟩,fun all => knowledge.2 (all _ purpose)⟩

/-- ST I. 103.1, arg. 2 Which movement does stability exclude?. -/
theorem stability_of_a_whole_with_respect_to_place_need_not_imply_that_its_members_have_no_operation
    (Thing : Type)
    (world member : Thing)
    (partOf : Thing → Thing → Prop)
    (changesPlace operates : Thing → Prop)
    (fixed : ¬ changesPlace world)
    (part : partOf member world)
    (activity : operates member)
    : (¬ changesPlace world ∧ (∃ p, partOf p world ∧ operates p)) ∧ ¬ (∀ w, ¬ changesPlace w → (∀ p, partOf p w → ¬ operates p)) := by
  exact ⟨⟨fixed,⟨member,part,activity⟩⟩,fun all => all _ fixed _ part activity⟩

/-- ST I. 103.1, arg. 3 Necessity and dependence. -/
theorem being_determined_to_one_operation_does_not_exclude_dependence_on_the_source_of_that_determination
    (Subject : Type)
    (body : Subject)
    (hasDisposition determined dependent : Subject → Prop)
    (received : hasDisposition body)
    (law : ∀ x, hasDisposition x → determined x)
    (source : ∀ x, hasDisposition x → dependent x)
    : (determined body ∧ dependent body) ∧ ¬ (∀ x, determined x → ¬ dependent x) := by
  have h := law _ received
  have d := source _ received
  exact ⟨⟨h,d⟩,fun all => all _ h d⟩

/-- ST I. 103.1, s. c. Wisdom’s vessel and Boethius’s world. -/
theorem the_boats_governance_in_wisdom_and_boethiuss_world_order_differ_in_scope_until_a_universal_premise_is_supplied
    (Thing : Type)
    (vessel world : Thing)
    (member : Thing → Thing → Prop)
    (guided : Thing → Prop)
    (voyage : guided vessel)
    (cosmic : guided world)
    (application : ∀ p, member p world → guided world → guided p)
    : (∃ p, guided p) ∧ (∀ p, member p world → guided p) ∧ guided vessel := by
  exact ⟨⟨vessel,voyage⟩,fun p h => application p h cosmic,voyage⟩

/-- ST I. 103.1, co. Cleanthes and the house. -/
theorem the_ordered_house_analogy_reaches_regular_nature_only_through_a_further_premise_about_what_chance_can_explain
    (System : Type)
    (house nature : System)
    (ordered fortuitous directed : System → Prop)
    (witness : ordered house ∧ directed house)
    (regular : ordered nature)
    (alternatives : ∀ s, ordered s → (fortuitous s ∨ directed s))
    (excludesChance : ¬ fortuitous nature)
    : (directed house ∧ directed nature) ∧ ¬ (∀ s, ordered s → fortuitous s) := by
  have h := (alternatives _ regular).resolve_left excludesChance
  exact ⟨⟨witness.2,h⟩,fun all => excludesChance (all _ regular)⟩

/-- ST I. 103.1, co. The separate passage on Aristotle. -/
theorem aristotles_subterranean_observers_supply_a_different_comparison_from_cleanthess_house_although_each_reaches_a_governing_intelligence
    (Account : Type)
    (stoic peripatetic : Account)
    (institutionalExample firstView concludes : Account → Prop)
    (firstCase : institutionalExample stoic ∧ concludes stoic)
    (secondCase : firstView peripatetic ∧ ¬ institutionalExample peripatetic ∧ concludes peripatetic)
    : (concludes stoic ∧ concludes peripatetic) ∧ stoic ≠ peripatetic ∧ ¬ (∀ r, concludes r → institutionalExample r) := by
  exact ⟨⟨firstCase.2,secondCase.2.2⟩,fun e => secondCase.2.1 (e ▸ firstCase.1),fun all => secondCase.2.1 (all _ secondCase.2.2)⟩

/-- ST I. 103.1, co. From divine goodness to governance. -/
theorem a_good_cause_of_existence_directs_its_effect_to_completion_given_the_additional_principle_that_the_best_agent_leads_its_creation_to_its_end
    (Thing : Type)
    (created byGood broughtToEnd governed : Thing → Prop)
    (authorship : ∀ x, created x → byGood x)
    (goodness : ∀ x, byGood x → broughtToEnd x)
    (definitionOfGovernance : ∀ x, broughtToEnd x → governed x)
    : (∀ x, created x → governed x) ∧ ¬ (∃ x, created x ∧ ¬ broughtToEnd x) := by
  refine ⟨fun x hx => creation_by_the_highest_good_entails_direction_to_completion Thing x byGood broughtToEnd governed (authorship _ hx) goodness definitionOfGovernance,?_⟩
  exact fun ⟨x,h,n⟩ => n (goodness _ (authorship _ h))

/-- ST I. 103.1, ad 1 The reach of the fifth way. -/
theorem the_direction_of_a_noncognitive_natural_order_by_one_intelligence_depends_on_the_union_of_its_members_in_one_order
    (Being : Type)
    (nature : Being → Prop)
    (order : Being)
    (knows regular purposive : Being → Prop)
    (directs member : Being → Being → Prop)
    (noncognitive : ¬ knows order)
    (course : regular order)
    (principle : ∀ p, regular p → purposive p)
    (aim : ∀ p, ¬ knows p → purposive p → (∃ d, knows d ∧ directs d p))
    (membership : ∀ p, nature p → member p order)
    (reach : ∀ d p, directs d order → member p order → directs d p)
    : (∃ d, knows d ∧ (∀ p, nature p → directs d p)) ∧ (∀ p, nature p → (∃ d, knows d ∧ directs d p)) := by
  obtain ⟨d,k,h⟩ := fifth_way nature order knows regular purposive directs member noncognitive course principle aim membership reach
  exact ⟨⟨d,k,h⟩,fun p n => ⟨d,k,h _ n⟩⟩

/-- ST I. 103.1, ad 2 The stable part of a creature. -/
theorem stability_in_existence_can_require_present_conservation_even_when_no_change_of_place_or_form_is_in_question
    (Thing : Type)
    (thing : Thing)
    (participated existsNow dependent sourceActive stable : Thing → Prop)
    (being : participated thing)
    (present : existsNow thing)
    (dependence : ∀ x, participated x → existsNow x → dependent x)
    (cause : ∀ x, dependent x → sourceActive x)
    (persistence : stable thing)
    : (stable thing ∧ sourceActive thing) ∧ ¬ (∀ x, stable x → ¬ dependent x) := by
  have d := participated_existence_requires_continued_causation Thing thing participated existsNow dependent sourceActive being present dependence cause
  exact ⟨⟨persistence,d⟩,fun all => all _ persistence (dependence _ being present)⟩

/-- ST I. 103.1, ad 2 A qualification in the Leonine apparatus. -/
theorem an_origin_without_preexisting_matter_alone_does_not_yield_the_claim_that_withdrawal_of_conservation_would_end_present_existence
    (Course : Type)
    (preservedCourse withdrawn : Course)
    (fromNothing persists receives : Course → Prop)
    (origin : fromNothing preservedCourse ∧ fromNothing withdrawn)
    (present : persists preservedCourse)
    (absence : ¬ receives withdrawn)
    (continuing : ∀ h, persists h → receives h)
    : (fromNothing preservedCourse ∧ fromNothing withdrawn) ∧ (persists preservedCourse ∧ ¬ persists withdrawn) ∧ ¬ (∀ h, fromNothing h → persists h) := by
  have n := fun h => absence (continuing _ h)
  exact ⟨origin,⟨present,n⟩,fun all => n (all _ origin.2)⟩

/-- ST I. 103.1, ad 3 Where the comparison ceases to hold. -/
theorem an_impressed_determination_can_be_intrinsic_to_a_natural_creature_even_though_the_artificial_direction_in_the_comparison_is_extrinsic
    (Thing : Type)
    (natural instrument : Thing)
    (received intrinsic imposed : Thing → Prop)
    (common : received natural ∧ received instrument)
    (modes : intrinsic natural ∧ ¬ intrinsic instrument)
    (art : imposed instrument)
    (distinctKinds : ∀ x, intrinsic x → ¬ imposed x)
    : (received natural ∧ ¬ imposed natural) ∧ (received instrument ∧ imposed instrument) ∧ ¬ (∀ x, received x → imposed x) := by
  have n := distinctKinds _ modes.1
  exact ⟨⟨common.1,n⟩,⟨common.2,art⟩,fun all => n (all _ common.1)⟩

end Aquinas.Prima
