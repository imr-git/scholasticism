import Scholasticism.Aquinas.TheGoodOfAWholeAndTheInequalityOfItsMembers

namespace Aquinas.Prima

/-- ST I. 47.3, arg. 1 From a sufficient reason to another actual world. -/
theorem augustines_account_of_intelligible_reasons_does_not_identify_a_possible_order_with_the_order_actually_chosen
    (Kind : Type)
    (alternative : Kind)
    (willed performed possible : Kind → Prop)
    (efficacy : ∀ w, willed w → performed w)
    (actuality : ∀ w, performed w → possible w)
    (capacity : possible alternative)
    (unchosen : ¬ willed alternative)
    (production : ∀ w, performed w → willed w)
    : (∃ w, possible w ∧ ¬ willed w) ∧ ¬ performed alternative := by
  have distinctions := an_unperformed_possible_work_separates_absolute_power_from_the_execution_of_an_actual_command Kind alternative willed performed possible efficacy actuality capacity unchosen
  exact ⟨distinctions.2.2,fun h => unchosen (production _ h)⟩

/-- ST I. 47.3, arg. 2 Do more worlds necessarily make a better work. -/
theorem a_ranking_of_worlds_by_number_alone_makes_multiple_worlds_preferable_if_the_larger_number_must_be_chosen
    (available chosen : Nat → Prop)
    (better : Nat → Nat → Prop)
    (plural : available 2)
    (advantage : better 2 1)
    (selection : ∀ n k, available k → better k n → ¬ chosen n)
    : ¬ chosen 1 ∧ (∃ k, available k ∧ better k 1) := ⟨selection _ _ plural advantage,2,plural,advantage⟩

/-- ST I. 47.3, arg. 3 This instance and its form. -/
theorem the_form_of_this_world_would_admit_a_second_instance_if_the_required_extra_matter_were_available
    (Person Kind : Type)
    (here there : Kind)
    (instanceIn : Kind → Person)
    (basis : Person → Kind)
    (suitable : Kind → Prop)
    (materials : suitable here ∧ suitable there)
    (separate : here ≠ there)
    (realizes : ∀ m, suitable m → basis (instanceIn m) = m)
    : instanceIn here ≠ instanceIn there ∧ (∃ a b, a ≠ b ∧ basis a = here ∧ basis b = there) := by
  have h := realizes _ materials.1
  have t := realizes _ materials.2
  have d := fun e => separate (h.symm.trans ((congrArg basis e).trans t))
  exact ⟨d,instanceIn here,instanceIn there,d,h,t⟩

/-- ST I. 47.3, s. c. What world denotes in John 1:10. -/
theorem johns_singular_world_names_what_was_made_through_the_word_while_its_lovers_supply_the_subject_of_nonrecognition
    (Person : Type)
    (star lover : Person)
    (belongsToCreation lovesWorld refusesWord : Person → Prop)
    (heaven : belongsToCreation star ∧ ¬ refusesWord star)
    (human : belongsToCreation lover ∧ lovesWorld lover)
    (scope : ∀ p, lovesWorld p → refusesWord p)
    : (belongsToCreation star ∧ refusesWord lover) ∧ ¬ (∀ x, belongsToCreation x → refusesWord x) := ⟨⟨heaven.1,scope _ human.2⟩,fun all => heaven.2 (all _ heaven.1)⟩

/-- ST I. 47.3, co. Unity by order. -/
theorem the_common_order_to_one_end_places_each_creature_in_the_same_world_as_a_chosen_member
    (Person Kind : Type)
    (chosen : Person)
    (creature : Person → Prop)
    (worldOf : Person → Kind)
    (ordered : Person → Person → Prop)
    (member : creature chosen)
    (coordination : ∀ x y, creature x → creature y → ordered x y)
    (count : ∀ x y, ordered x y → worldOf x = worldOf y)
    : (∃ w, ∀ x, creature x → worldOf x = w) ∧ ¬ (∃ a b, creature a ∧ creature b ∧ worldOf a ≠ worldOf b) := by
  have one := an_ordered_totality_is_one_world Person Kind creature worldOf ordered coordination count
  exact ⟨⟨worldOf chosen,fun x h => one x chosen h member⟩,fun ⟨x,y,p,q,d⟩ => d (one x y p q)⟩

/-- ST I. 47.3, co. What chance denies in the comparison with Democritus. -/
theorem mechanical_necessity_in_the_atomists_account_can_coexist_with_the_absence_of_an_intended_order
    (Person Kind : Type)
    (vortex : Kind)
    (followsNecessarily : Kind → Prop)
    (intends : Person → Kind → Prop)
    (necessity : followsNecessarily vortex)
    (impersonal : ¬ (∃ a, intends a vortex))
    : (followsNecessarily vortex ∧ (∀ a, ¬ intends a vortex)) ∧ ¬ (∀ x, followsNecessarily x → (∃ a, intends a x)) := ⟨⟨necessity,fun a h => impersonal ⟨a,h⟩⟩,fun rule => impersonal (rule _ necessity)⟩

/-- ST I. 47.3, ad 1 Aristotle’s order and its governing principle. -/
theorem one_complete_system_cannot_decompose_into_mutually_unrelated_domains_if_its_parts_are_coordinated_across_them
    (Person Kind : Type)
    (first second : Person)
    (governorOf : Person → Kind)
    (linked : Person → Person → Prop)
    (joint : linked first second)
    (isolation : ∀ x y, governorOf x ≠ governorOf y → ¬ linked x y)
    : governorOf first = governorOf second ∧ ¬ (linked first second ∧ governorOf first ≠ governorOf second) := by
  have e : governorOf first = governorOf second := Classical.byContradiction (fun h => isolation _ _ h joint)
  exact ⟨e,fun h => h.2 e⟩

/-- ST I. 47.3, ad 1 Plato’s argument from the living exemplar. -/
theorem platos_all_inclusive_exemplar_leaves_no_companion_outside_the_copy_of_the_whole
    (Kind : Type)
    (total : Kind)
    (visible : Kind → Prop)
    (contained : Kind → Kind → Prop)
    (inclusive : ∀ x, visible x → contained total x)
    (existing : visible total)
    : contained total total ∧ ¬ (∃ other, visible other ∧ ¬ contained total other) := ⟨inclusive _ existing,fun ⟨other,v,no⟩ => no (inclusive other v)⟩

/-- ST I. 47.3, ad 2 The impossibility of a maximum by repeated addition. -/
theorem merely_preferring_each_larger_number_of_worlds_supplies_no_greatest_finite_number_as_an_end
    (better : Nat → Nat → Prop)
    (successor : ∀ n, better (n + 1) n)
    : (∀ n, ∃ m, n < m ∧ better m n) ∧ ¬ (∃ n, ∀ m, ¬ better m n) := by
  exact ⟨fun n => ⟨n+1,Nat.lt_succ_self n,successor n⟩,fun ⟨n,stop⟩ => stop (n+1) (successor n)⟩

/-- ST I. 47.3, ad 3 Aristotle’s total matter argument. -/
theorem if_every_piece_of_matter_belongs_to_this_world_no_disjoint_material_world_has_a_constituent
    (Person Kind : Type)
    (thisWorld : Kind)
    (material : Person → Prop)
    (inWorld : Person → Kind → Prop)
    (separateWorld : Kind → Prop)
    (total : ∀ p, material p → inWorld p thisWorld)
    (exterior : ∀ w, separateWorld w → (∃ p, material p ∧ inWorld p w ∧ ¬ inWorld p thisWorld))
    : ¬ (∃ w, separateWorld w) := by
  rintro ⟨w,h⟩
  obtain ⟨p,m,_,outside⟩ := exterior _ h
  exact outside (total _ m)

/-- ST I. 47.3, ad 3 A later test of the physical premise. -/
theorem newtons_distinct_planetary_attractors_can_belong_to_one_system_under_a_shared_law
    (Kind : Type)
    (sample earth other : Kind)
    (attracts : Kind → Kind → Prop)
    (systemOf : Kind → Kind)
    (observed : attracts earth sample ∧ attracts other sample)
    (separate : earth ≠ other)
    (system : systemOf earth = systemOf other)
    : (systemOf earth = systemOf other ∧ (∃ a b, a ≠ b ∧ attracts a sample ∧ attracts b sample)) ∧ ¬ (∀ a, attracts a sample → a = earth) := by
  exact ⟨⟨system,⟨earth,other,separate,observed⟩⟩,fun rule => separate (rule _ observed.2).symm⟩

end Aquinas.Prima
