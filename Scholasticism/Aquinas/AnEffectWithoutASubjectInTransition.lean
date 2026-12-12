import Scholasticism.Aquinas.WhatFromNothingExcludes

namespace Aquinas.Prima

/-- ST I. 45.2, arg. 1 Nothing comes from nothing. -/
theorem classing_creation_with_a_contradiction_would_exclude_it_from_omnipotence_but_requires_a_further_premise
    (Kind : Type)
    (creation contradiction : Kind)
    (withinPower violatesFirstPrinciple : Kind → Prop)
    (limit : ∀ x, violatesFirstPrinciple x → ¬ withinPower x)
    (logic : violatesFirstPrinciple contradiction)
    : ¬ withinPower contradiction ∧ (violatesFirstPrinciple creation → ¬ withinPower creation) := ⟨limit _ logic,limit _⟩

/-- ST I. 45.2, arg. 2 The actuality of what is in potency. -/
theorem identifying_every_production_with_motion_requires_a_preexisting_potential_subject_for_every_product
    (Kind : Type)
    (creation : Kind)
    (made motion preexisting : Kind → Prop)
    (identification : ∀ x, made x → motion x)
    (physics : ∀ x, motion x → preexisting x)
    (absence : ¬ preexisting creation)
    : (¬ motion creation ∧ ¬ made creation) ∧ (∀ x, made x → preexisting x) := by
  have no := fun h => absence (physics _ h)
  exact ⟨⟨no,fun h => no (identification _ h)⟩,fun x h => physics x (identification x h)⟩

/-- ST I. 45.2, arg. 3 The proposed interval of becoming. -/
theorem the_prior_stage_of_becoming_requires_a_subject_if_becoming_excludes_being_finished_at_that_stage
    (Person Kind : Type)
    (thing : Person)
    (finish : Kind)
    (becoming finished sustained : Person → Kind → Prop)
    (earlier : Kind → Kind → Prop)
    (result : finished thing finish)
    (process : ∀ p t, finished p t → (∃ s, earlier s t ∧ becoming p s))
    (incomplete : ∀ p s, becoming p s → ¬ finished p s)
    (support : ∀ p s, becoming p s → sustained p s)
    : ∃ s, earlier s finish ∧ sustained thing s ∧ ¬ finished thing s := by
  obtain ⟨s,before,activity⟩ := process _ _ result
  exact ⟨s,before,support _ _ activity,incomplete _ _ activity⟩

/-- ST I. 45.2, arg. 4 The imagined interval. -/
theorem an_infinite_intermediate_distance_blocks_creation_only_if_creation_traverses_such_a_distance
    (Kind : Type)
    (creation : Kind)
    (possible mustTraverse infiniteInterval : Kind → Prop)
    (picture : mustTraverse creation ∧ infiniteInterval creation)
    (barrier : ∀ x, possible x → mustTraverse x → ¬ infiniteInterval x)
    : ¬ possible creation ∧ ¬ (∀ x, mustTraverse x → possible x) := by
  have no := fun h => barrier _ h picture.1 picture.2
  exact ⟨no,fun all => no (all _ picture.1)⟩

/-- ST I. 45.2, s. c. In the beginning. -/
theorem the_genesis_witness_to_creation_entails_its_possibility_under_the_specified_sense_of_creating
    (Kind : Type)
    (heaven earth : Kind)
    (createdByGod possible : Kind → Prop)
    (genesis : createdByGod heaven ∧ createdByGod earth)
    (actuality : ∀ w, createdByGod w → possible w)
    : (possible heaven ∧ possible earth) ∧ ¬ (∀ w, ¬ createdByGod w) := ⟨⟨actuality _ genesis.1,actuality _ genesis.2⟩,fun denier => denier _ genesis.1⟩

/-- ST I. 45.2, co. Wood, bronze and the universal cause. -/
theorem the_artisan_and_nature_can_each_presuppose_a_material_which_the_universal_cause_cannot_presuppose
    (Kind : Type)
    (product wood : Kind)
    (createdThing fromIndependent : Kind → Prop)
    (materialFor : Kind → Kind → Prop)
    (usedByArt madeByArt : Kind → Prop)
    (work : createdThing product)
    (artisan : usedByArt wood ∧ ¬ madeByArt wood)
    (presupposition : ∀ x, fromIndependent x → (∃ m, materialFor m x))
    (universal : ∀ m x, createdThing x → ¬ materialFor m x)
    : (usedByArt wood ∧ ¬ madeByArt wood) ∧ (createdThing product ∧ ¬ fromIndependent product) := by
  have limit := making_from_matter_cannot_exhaust_universal_production Kind createdThing fromIndependent materialFor presupposition universal
  exact ⟨artisan,work,limit _ work⟩

/-- ST I. 45.2, ad 1 The scope of the physicists’ maxim. -/
theorem the_rule_for_particular_natural_causes_leaves_open_a_different_scope_for_universal_origination
    (Kind : Type)
    (making matter : Kind)
    (usesSubject particular producesEntire : Kind → Prop)
    (produced : Kind → Kind → Prop)
    (limited : ∀ x, particular x → usesSubject x)
    (creation : producesEntire making ∧ produced making matter)
    (consequence : ∀ x, producesEntire x → ¬ usesSubject x)
    : (¬ particular making ∧ produced making matter) ∧ ¬ (∀ x, producesEntire x → usesSubject x) := by
  have no := consequence _ creation.1
  exact ⟨⟨fun p => no (limited _ p),creation.2⟩,fun all => no (all _ creation.1)⟩

/-- ST I. 45.2, ad 2 Two ways the subject of a change persists. -/
theorem without_a_subject_continuing_in_act_or_in_potency_there_is_no_change_in_the_physical_sense
    (Kind : Type)
    (creation : Kind)
    (physicallyChanges persistsInAct persistsInPotency compared : Kind → Prop)
    (types : ∀ x, physicallyChanges x → persistsInAct x ∨ persistsInPotency x)
    (entire : ¬ persistsInAct creation ∧ ¬ persistsInPotency creation)
    (thought : compared creation)
    : (compared creation ∧ ¬ physicallyChanges creation) ∧ ¬ (∀ x, compared x → physicallyChanges x) := by
  have no := fun ch => (types _ ch).elim entire.1 entire.2
  exact ⟨⟨thought,no⟩,fun law => no (law _ thought)⟩

/-- ST I. 45.2, ad 2 To make and to be made. -/
theorem the_two_directions_of_causal_reference_can_remain_after_motion_is_removed
    (Person Kind : Type)
    (god creature : Person)
    (production : Kind)
    (source effect : Kind → Person)
    (describesMotion : Kind → Prop)
    (giving : source production = god)
    (receiving : effect production = creature)
    (distinction : god ≠ creature)
    (absence : ¬ describesMotion production)
    : (source production ≠ effect production ∧ ¬ describesMotion production) ∧ (source production = god ∧ effect production = creature) := ⟨⟨fun eq => distinction (giving.symm.trans (eq.trans receiving)),absence⟩,giving,receiving⟩

/-- ST I. 45.2, ad 3 Illumination and the word conceived in the heart. -/
theorem being_formed_and_having_been_formed_can_coincide_when_the_effect_is_not_a_progressive_motion
    (Kind Person : Type)
    (light word : Kind)
    (beingFormed completed precededByMotion : Kind → Prop)
    (causeOf : Person → Kind → Prop)
    (agent : Person)
    (examples : beingFormed light ∧ beingFormed word)
    (instant : ∀ x, beingFormed x → completed x)
    (histories : precededByMotion light ∧ ¬ precededByMotion word)
    (source : causeOf agent word)
    : (completed light ∧ completed word ∧ causeOf agent word) ∧ ¬ (∀ x, beingFormed x → ¬ completed x) ∧ light ≠ word := by
  have done := instant _ examples.2
  exact ⟨⟨instant _ examples.1,done,source⟩,fun rule => rule _ examples.2 done,fun eq => histories.2 (eq ▸ histories.1)⟩

/-- ST I. 45.2, ad 4 Why nothing is not a remote place. -/
theorem the_impossibility_of_traversing_an_infinite_interval_excludes_no_effect_produced_without_traversal
    (Kind : Type)
    (creation : Kind)
    (impededByDistance traverses between : Kind → Prop)
    (barrier : ∀ x, impededByDistance x → traverses x ∧ between x)
    (noMedium : ¬ between creation)
    : ¬ impededByDistance creation ∧ ¬ (∃ x, x = creation ∧ impededByDistance x) := by
  have no := fun h => noMedium (barrier _ h).2
  exact ⟨no,fun ⟨_,eq,h⟩ => no (eq ▸ h)⟩

end Aquinas.Prima
