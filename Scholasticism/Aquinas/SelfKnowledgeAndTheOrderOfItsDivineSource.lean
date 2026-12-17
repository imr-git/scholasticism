import Scholasticism.Aquinas.UniversalityOfTheObjectAndOfTheMeansOfKnowing

namespace Aquinas.Prima

/-- ST I. 56.1, arg. 1 The negative premise from the older Latin. -/
theorem ignorance_of_one_own_power_would_exclude_knowledge_of_essence_if_that_knowledge_disclosed_every_power
    (Kind : Type)
    (witness : Kind)
    (own known : Kind → Prop)
    (knowsEssence : Prop)
    (power : own witness)
    (ignorance : ¬ known witness)
    (principle : knowsEssence → (∀ f, own f → known f))
    : ¬ knowsEssence ∧ ¬ (∀ f, own f → known f) := by
  have n := fun every : ∀ f, own f → known f => ignorance (every _ power)
  exact ⟨fun h => n (principle h),n⟩

/-- ST I. 56.1, arg. 2 From individual agency to exclusion from knowledge. -/
theorem excluding_all_singulars_from_intellection_would_make_an_acting_pure_intellect_unable_to_know_itself
    (Person : Type)
    (angel : Person)
    (acts singular intelligible knownByAngel : Person → Prop)
    (operation : acts angel)
    (agent : ∀ x, acts x → singular x)
    (exclusion : ∀ x, singular x → ¬ intelligible x)
    (solePower : ∀ x, knownByAngel x → intelligible x)
    : singular angel ∧ ¬ knownByAngel angel := by
  have s := agent _ operation
  exact ⟨s,fun k => exclusion _ s (solePower _ k)⟩

/-- ST I. 56.1, arg. 3 The transfer from bodily reception. -/
theorem a_general_prohibition_on_being_moved_by_oneself_excludes_self_knowledge_only_if_knowing_requires_such_movement
    (Person : Type)
    (knows movedBy : Person → Person → Prop)
    (passivity : ∀ x y, knows x y → movedBy x y)
    (ban : ∀ x, ¬ movedBy x x)
    : (∀ x, ¬ knows x x) ∧ ¬ (∃ x, knows x x) := by
  have n := fun x h => ban x (passivity x x h)
  exact ⟨n,fun h => by obtain ⟨x,k⟩ := h; exact n x k⟩

/-- ST I. 56.1, s. c. Knowing in the very act of conformation. -/
theorem the_heavenly_lights_knowledge_at_its_formation_does_not_require_an_earlier_created_self_to_inform_it
    (Kind : Type)
    (light firmament : Kind)
    (knowledgeOrder naturalOrder : Kind → Nat)
    (formation : knowledgeOrder light = naturalOrder light)
    (work : knowledgeOrder firmament < naturalOrder firmament)
    : (light ≠ firmament ∧ ¬ (naturalOrder light < knowledgeOrder light)) ∧ ¬ (∀ x, knowledgeOrder x < naturalOrder x) := by
  have a := augustines_intellectual_light_knows_its_own_formation_in_being_formed_while_receiving_knowledge_of_lower_works_in_a_prior_order Kind light firmament knowledgeOrder naturalOrder formation work
  exact ⟨⟨a.1,by omega⟩,a.2.1⟩

/-- ST I. 56.1, co. The builder, the fire and the eye. -/
theorem the_separation_of_builder_and_building_does_not_require_the_separation_of_sensory_power_and_the_form_of_what_it_sees
    (Kind : Type)
    (building vision : Kind)
    (transitive immanent operation : Kind → Prop)
    (externalTerm internalForm : Kind → Prop)
    (work : transitive building ∧ externalTerm building)
    (eye : operation vision ∧ internalForm vision ∧ immanent vision)
    (distinction : ∀ k, immanent k → ¬ externalTerm k)
    : (externalTerm building ∧ ¬ externalTerm vision) ∧ building ≠ vision ∧ ¬ (∀ k, operation k → externalTerm k) := by
  have n := distinction _ eye.2.2
  exact ⟨⟨work.2,n⟩,fun e => n (e ▸ work.2),fun all => n (all _ eye.1)⟩

/-- ST I. 56.1, co. Prior reception and standing possession. -/
theorem constant_possession_of_a_form_excludes_an_acquisition_of_it_from_a_state_of_privation
    (Kind : Type)
    (now : Kind)
    (prior : Kind → Kind → Prop)
    (hasForm knows : Kind → Prop)
    (standing : ∀ t, hasForm t)
    (exercise : ∀ t, hasForm t → knows t)
    : knows now ∧ ¬ (∃ t, prior t now ∧ ¬ hasForm t) := by
  exact ⟨exercise _ (standing _),fun h => by obtain ⟨t,_,lack⟩ := h; exact lack (standing t)⟩

/-- ST I. 56.1, co. Supposing heat subsisted. -/
theorem the_hypothesis_of_subsistent_heat_tests_whether_inherence_is_necessary_for_formal_efficacy
    (Kind : Type)
    (fire imagined : Kind)
    (hot inheres heats : Kind → Prop)
    (flame : hot fire ∧ inheres fire)
    (formalCause : ∀ x, hot x → heats x)
    : (hot imagined ∧ ¬ inheres imagined) → (heats fire ∧ heats imagined) ∧ ¬ (∀ x, heats x → inheres x) := by
  intro hypothesis
  exact ⟨⟨formalCause _ flame.1,formalCause _ hypothesis.1⟩,fun all => hypothesis.2 (all _ (formalCause _ hypothesis.1))⟩

/-- ST I. 56.1, co. Self-presence of an immaterial form. -/
theorem an_angels_intelligible_and_present_substantial_form_can_be_the_principle_of_its_self_knowledge_without_a_prior_impression
    (Person Kind : Type)
    (angel : Person)
    (ownForm : Person → Kind)
    (intelligible present knowsThrough : Kind → Person → Prop)
    (lackedBefore : Kind → Prop)
    (immaterial : intelligible (ownForm angel) angel)
    (substance : present (ownForm angel) angel)
    (operation : ∀ f x, intelligible f x → present f x → knowsThrough f x)
    (innate : ¬ lackedBefore (ownForm angel))
    : knowsThrough (ownForm angel) angel ∧ ¬ (∀ f, knowsThrough f angel → lackedBefore f) := by
  have k := an_immaterial_subsistent_form_knows_itself Person Kind angel ownForm intelligible present knowsThrough immaterial substance operation
  exact ⟨k,fun all => innate (all _ k)⟩

/-- ST I. 56.1, ad 1 The contrary readings of the angels’ own powers. -/
theorem the_affirmative_reading_of_the_angels_knowledge_removes_the_premise_of_ignorance_without_transferring_exhaustive_knowledge_of_the_orders
    (Person Kind : Type)
    (angel god : Person)
    (power hierarchy : Kind)
    (knows exactlyKnows : Person → Kind → Prop)
    (newReading : knows angel power)
    (whole : exactlyKnows god hierarchy)
    (reserved : ∀ x, exactlyKnows x hierarchy → x = god)
    (finite : angel ≠ god)
    : (knows angel power ∧ ¬ exactlyKnows angel hierarchy) ∧ ¬ (¬ knows angel power) ∧ exactlyKnows god hierarchy := by
  exact ⟨⟨newReading,fun full => finite (reserved _ full)⟩,fun neg => neg newReading,whole⟩

/-- ST I. 56.1, ad 1 How the older Latin can be sustained. -/
theorem knowing_ones_power_can_coexist_with_not_comprehending_its_entire_order_of_procession_from_divine_wisdom
    (Kind : Type)
    (angelicPower : Kind)
    (understands completelyExplains : Kind → Prop)
    (comprehendsWisdom : Prop)
    (known : understands angelicPower)
    (dependence : ∀ f, completelyExplains f → comprehendsWisdom)
    (beyond : ¬ comprehendsWisdom)
    : (understands angelicPower ∧ ¬ completelyExplains angelicPower) ∧ ¬ (∀ f, understands f → completelyExplains f) := by
  have n := fun h : completelyExplains angelicPower => beyond (dependence angelicPower h)
  exact ⟨⟨known,n⟩,fun all => n (all _ known)⟩

/-- ST I. 56.1, ad 2 The reason a material singular escapes abstraction. -/
theorem a_singular_without_individuating_matter_is_a_counterexample_to_excluding_all_singulars_from_actual_intelligibility
    (Person : Type)
    (angel : Person)
    (singular individuatedByMatter subsistingForm intelligible : Person → Prop)
    (individual : singular angel)
    (separate : subsistingForm angel ∧ ¬ individuatedByMatter angel)
    (actuality : ∀ x, subsistingForm x → ¬ individuatedByMatter x → intelligible x)
    : (singular angel ∧ intelligible angel) ∧ ¬ (∀ x, singular x → ¬ intelligible x) := by
  have k := actuality _ separate.1 separate.2
  exact ⟨⟨individual,k⟩,fun all => all _ individual k⟩

/-- ST I. 56.1, ad 3 Restriction to potency. -/
theorem the_rule_for_receiving_an_absent_form_does_not_make_antecedent_motion_necessary_for_self_intellection
    (Kind : Type)
    (now : Kind)
    (prior : Kind → Kind → Prop)
    (hasForm knows transitive : Kind → Prop)
    (standing : ∀ t, hasForm t)
    (exercise : ∀ t, hasForm t → knows t)
    (immanent : ¬ transitive now)
    : (knows now ∧ ¬ transitive now) ∧ ¬ (∃ t, prior t now ∧ ¬ hasForm t) := by
  have k := constant_possession_of_a_form_excludes_an_acquisition_of_it_from_a_state_of_privation Kind now prior hasForm knows standing exercise
  exact ⟨⟨k.1,immanent⟩,k.2⟩

end Aquinas.Prima
