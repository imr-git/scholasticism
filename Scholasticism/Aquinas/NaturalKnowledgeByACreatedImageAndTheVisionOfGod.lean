import Scholasticism.Aquinas.KnowingAnotherSpiritThroughALikeness

namespace Aquinas.Prima

/-- ST I. 56.3, arg. 1 Transcendence and the scope of knowledge. -/
theorem taking_all_knowledge_as_comprehension_would_turn_dionysiuss_denial_of_comprehension_into_a_denial_of_every_created_knowledge
    (Person : Type)
    (creature knows comprehends : Person → Prop)
    (transcendence : ∀ x, creature x → ¬ comprehends x)
    (identification : ∀ x, knows x → comprehends x)
    : (∀ x, creature x → ¬ knows x) ∧ ¬ (∃ x, creature x ∧ knows x) := by
  have n := fun x c k => transcendence x c (identification x k)
  exact ⟨n,fun h => by obtain ⟨x,c,k⟩ := h; exact n x c k⟩

/-- ST I. 56.3, arg. 2 The inference from distance. -/
theorem an_unbounded_difference_excludes_knowing_only_if_every_cognitive_contact_must_span_that_difference
    (Person : Type)
    (angel : Person)
    (reaches knows distant : Person → Prop)
    (gap : distant angel)
    (unattainable : ∀ x, distant x → ¬ reaches x)
    (bridge : ∀ x, knows x → reaches x)
    : ¬ reaches angel ∧ ¬ knows angel := by
  have n := unattainable _ gap
  exact ⟨n,fun h => n (bridge _ h)⟩

/-- ST I. 56.3, arg. 3 Face to face and through a mirror. -/
theorem the_two_modes_in_corinthians_exclude_natural_angelic_knowledge_only_if_every_mirror_requires_sensory_acquisition
    (Kind : Type)
    (naturalAct face mirror sensibleSource : Kind → Prop)
    (division : ∀ x, naturalAct x → face x ∨ mirror x)
    (essence : ∀ x, naturalAct x → ¬ face x)
    (sensoryMirror : ∀ x, mirror x → sensibleSource x)
    (angel : ∀ x, naturalAct x → ¬ sensibleSource x)
    : ¬ (∃ x, naturalAct x) := by
  rintro ⟨x,k⟩
  exact (division x k).elim (essence x k) (fun m => angel x k (sensoryMirror x m))

/-- ST I. 56.3, s. c. Paul’s human case and the comparison with angels. -/
theorem the_human_knowledge_affirmed_in_romans_transfers_to_a_greater_natural_capacity_only_for_the_same_attainable_object
    (Person : Type)
    (god effect : Person)
    (perceived inadequate : Person → Prop)
    (causeOf : Person → Person → Prop)
    (humanExists humanEssence angelAttainable : Person → Prop)
    (seen : perceived effect)
    (origin : causeOf god effect)
    (inference : ∀ c e, perceived e → causeOf c e → humanExists c)
    (limited : inadequate effect)
    (medium : humanEssence god → ¬ inadequate effect)
    (orderOfPower : ∀ x, humanExists x → angelAttainable x)
    : (humanExists god ∧ angelAttainable god) ∧ ¬ humanEssence god := by
  have h := natural_knowledge_from_sensible_effects Person god effect perceived inadequate causeOf humanExists humanEssence seen origin inference limited medium
  exact ⟨⟨h.1,orderOfPower _ h.1⟩,h.2⟩

/-- ST I. 56.3, co. Three ways in which an object can be present. -/
theorem light_the_stones_likeness_and_the_man_in_the_mirror_exhibit_three_different_relations_to_a_medium
    (Kind : Type)
    (light stone man : Kind)
    (essencePresent furtherReflector : Kind → Prop)
    (immediate : essencePresent light)
    (likeness : ¬ essencePresent stone ∧ ¬ furtherReflector stone)
    (reflection : ¬ essencePresent man ∧ furtherReflector man)
    : light ≠ stone ∧ light ≠ man ∧ stone ≠ man := by
  exact ⟨fun e => likeness.1 (e ▸ immediate),fun e => reflection.1 (e ▸ immediate),fun e => likeness.2 (e.symm ▸ reflection.2)⟩

/-- ST I. 56.3, co. The angel as the mirror it knows. -/
theorem the_angels_own_essence_gives_a_created_image_of_its_source_and_so_supports_a_natural_knowledge_distinct_from_essential_vision
    (Person Kind : Type)
    (angel god : Person)
    (formOf : Person → Kind)
    (actual present selfThrough : Kind → Person → Prop)
    (images : Kind → Person → Prop)
    (knowsByImage : Person → Person → Prop)
    (created finite adequate vision : Kind → Prop)
    (immaterial : actual (formOf angel) angel)
    (subsistent : present (formOf angel) angel)
    (exercise : ∀ f x, actual f x → present f x → selfThrough f x)
    (likeness : images (formOf angel) god)
    (analogy : ∀ x f y, selfThrough f x → images f y → knowsByImage x y)
    (creature : created (formOf angel))
    (limited : ∀ f, created f → finite f)
    (disproportion : ∀ f, finite f → ¬ adequate f)
    (medium : ∀ f, vision f → adequate f)
    : knowsByImage angel god ∧ ¬ vision (formOf angel) := by
  have self := an_immaterial_subsistent_form_knows_itself Person Kind angel formOf actual present selfThrough immaterial subsistent exercise
  have k := natural_knowledge_of_god_by_created_likeness Person Kind angel god (formOf angel) (fun x f => selfThrough f x) images knowsByImage self likeness analogy
  exact ⟨k,no_created_species_suffices_for_vision Kind created adequate finite vision limited disproportion medium _ creature⟩

/-- ST I. 56.3, ad 1 The restriction to comprehension. -/
theorem the_exclusion_of_comprehension_for_every_created_intellect_can_be_applied_without_excluding_its_knowledge_of_a_revealed_or_naturally_available_truth
    (Person : Type)
    (angel : Person)
    (created comprehends unlimited knows : Person → Prop)
    (finite : ∀ x, created x → ¬ unlimited x)
    (measure : ∀ x, comprehends x → unlimited x)
    (witness : created angel ∧ knows angel)
    : (∀ x, created x → ¬ comprehends x) ∧ (knows angel ∧ ¬ comprehends angel) := by
  have n := vision_falls_short_of_comprehension Person created comprehends unlimited finite measure
  exact ⟨n,witness.2,n angel witness.1⟩

/-- ST I. 56.3, ad 2 A limited range can contain a genuine truth. -/
theorem a_nonempty_bounded_range_can_fall_short_of_an_unbounded_range_at_arbitrarily_high_levels
    (Kind : Type)
    (witness : Kind)
    (bound : Nat)
    (level : Kind → Nat)
    (angelic divine : Kind → Prop)
    (attains : angelic witness)
    (finiteRange : ∀ x, angelic x → level x ≤ bound)
    (beyond : ∀ n, (∃ x, divine x ∧ n < level x))
    : (∃ x, angelic x) ∧ (∀ n, (∃ x, divine x ∧ n < level x ∧ ¬ angelic x)) := by
  refine ⟨⟨witness,attains⟩,?_⟩
  intro n
  obtain ⟨x,d,h⟩ := beyond (n + bound)
  refine ⟨x,d,by omega,?_⟩
  intro there
  have cut := finiteRange x there
  omega

/-- ST I. 56.3, ad 3 How the intermediate case is classified. -/
theorem the_angelic_mode_shares_intrinsic_presence_with_immediate_knowledge_and_created_representation_with_mirror_knowledge
    (Kind : Type)
    (immediate angelic exterior : Kind)
    (intrinsic createdMedium : Kind → Prop)
    (first : intrinsic immediate ∧ ¬ createdMedium immediate)
    (middle : intrinsic angelic ∧ createdMedium angelic)
    (last : ¬ intrinsic exterior ∧ createdMedium exterior)
    : (intrinsic immediate ∧ intrinsic angelic) ∧ (createdMedium angelic ∧ createdMedium exterior) ∧ immediate ≠ angelic ∧ angelic ≠ exterior := by
  exact ⟨⟨first.1,middle.1⟩,⟨middle.2,last.2⟩,fun e => first.2 (e.symm ▸ middle.2),fun e => last.1 (e ▸ middle.1)⟩

end Aquinas.Prima
