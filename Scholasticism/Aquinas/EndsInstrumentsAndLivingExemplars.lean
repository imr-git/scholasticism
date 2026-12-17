import Scholasticism.Aquinas.NaturalMotionAndTheMeaningOfLife

namespace Aquinas.Prima

/-- ST I. 18.3, arg. 1 Does living mean undergoing change?. -/
theorem the_unmoved_first_principle_would_not_live_if_life_required_change_from_potency
    (Kind : Type)
    (god : Kind)
    (lives changesFromPotential : Kind → Prop)
    (unmoved : ¬ changesFromPotential god)
    (restriction : ∀ x, lives x → changesFromPotential x)
    : ¬ lives god := fun h => unmoved (restriction _ h)

/-- ST I. 18.3, arg. 2 The soul as principle of a living body. -/
theorem the_argument_from_a_principle_of_life_presupposes_a_distinct_source_in_every_living_being
    (Kind : Type)
    (god : Kind)
    (receivesLifeFrom : Kind → Kind → Prop)
    (living : Kind → Prop)
    (unoriginated : ∀ y, ¬ receivesLifeFrom god y)
    (extension : ∀ x, living x → (∃ y, receivesLifeFrom x y))
    : ¬ living god := fun h => let ⟨y,r⟩ := extension _ h; unoriginated _ r

/-- ST I. 18.3, arg. 3 Does every living thing need nutritive powers?. -/
theorem the_vegetative_requirement_excludes_incorporeal_life_only_when_generalized_beyond_corruptible_organisms
    (Kind : Type)
    (spirit : Kind)
    (living vegetative embodied : Kind → Prop)
    (incorporeal : ¬ embodied spirit)
    (extension : ∀ x, living x → vegetative x)
    (organs : ∀ x, vegetative x → embodied x)
    : ¬ living spirit := fun h => incorporeal (organs _ (extension _ h))

/-- ST I. 18.3, s. c. The living God of the psalm. -/
theorem the_psalmists_heart_and_flesh_are_directed_to_one_called_the_living_god
    (Kind : Type)
    (worshiper god : Kind)
    (hasHeartAndFlesh living : Kind → Prop)
    (rejoicesToward : Kind → Kind → Prop)
    (witness : hasHeartAndFlesh worshiper ∧ rejoicesToward worshiper god ∧ living god)
    : living god ∧ (∃ w, hasHeartAndFlesh w ∧ rejoicesToward w god) := ⟨witness.2.2,⟨worshiper,witness.1,witness.2.1⟩⟩

/-- ST I. 18.3, co. Doing, apprehending and choosing an end. -/
theorem the_grade_of_self_direction_depends_on_who_executes_receives_the_form_and_sets_the_end
    (Kind : Type)
    (plant animal reasoner : Kind)
    (executes acquiresForm setsEnd : Kind → Prop)
    (plantCase : executes plant ∧ ¬ acquiresForm plant)
    (animalCase : executes animal ∧ acquiresForm animal ∧ ¬ setsEnd animal)
    (deliberation : acquiresForm reasoner ∧ setsEnd reasoner)
    : ¬ (∀ x, executes x → acquiresForm x) ∧ ¬ (∀ x, acquiresForm x → setsEnd x) ∧ (∃ x, acquiresForm x ∧ setsEnd x) := ⟨fun h => plantCase.2 (h _ plantCase.1),fun h => animalCase.2.2 (h _ animalCase.2.1),⟨reasoner,deliberation⟩⟩

/-- ST I. 18.3, co. The pilot, the shipbuilder and the workman. -/
theorem the_art_of_navigation_orders_construction_and_construction_orders_the_work_on_the_material
    (Kind : Type)
    (pilot builder workman : Kind)
    (directs : Kind → Kind → Prop)
    (shapesTimber : Kind → Prop)
    (crafts : directs pilot builder ∧ directs builder workman)
    (mediation : ∀ x y z, directs x y → directs y z → directs x z)
    (labor : shapesTimber workman ∧ ¬ shapesTimber pilot)
    : directs pilot workman ∧ shapesTimber workman ∧ ¬ shapesTimber pilot := ⟨mediation _ _ _ crafts.1 crafts.2,labor⟩

/-- ST I. 18.3, co. Human first principles and the highest life. -/
theorem a_rational_creature_can_choose_ends_without_achieving_the_complete_independence_of_divine_life
    (Kind : Type)
    (god human : Kind)
    (acts receivesForm receivesEnd independent : Kind → Prop)
    (activity : acts god)
    (form : ¬ receivesForm god)
    (endRule : ¬ receivesEnd god)
    (criterion : ∀ x, acts x → ¬ receivesForm x → ¬ receivesEnd x → independent x)
    (humanEnd : receivesEnd human)
    : independent god ∧ ¬ receivesEnd god ∧ human ≠ god := by
  have h := highest_life_through_independent_operation Kind god acts receivesForm receivesEnd independent activity form endRule criterion
  exact ⟨h.1,h.2,fun e => h.2 (e ▸ humanEnd)⟩

/-- ST I. 18.3, ad 1 Heating, cutting, sensing and understanding. -/
theorem an_immanent_act_can_perfect_its_agent_without_a_transition_from_incomplete_to_complete
    (Kind : Type)
    (cutting understanding : Kind)
    (terminatesInPatient perfectsAgent transitionFromPotency : Kind → Prop)
    (external : terminatesInPatient cutting ∧ ¬ perfectsAgent cutting)
    (immanent : perfectsAgent understanding ∧ ¬ transitionFromPotency understanding)
    : (∃ x, terminatesInPatient x ∧ ¬ perfectsAgent x) ∧ ¬ (∀ x, perfectsAgent x → transitionFromPotency x) := ⟨⟨cutting,external⟩,fun h => immanent.2 (h _ immanent.1)⟩

/-- ST I. 18.3, ad 2 What it means to be one’s own life. -/
theorem identity_of_divine_life_with_divine_being_obviates_a_distinct_received_principle_of_life
    (Kind : Type)
    (god being understanding life : Kind)
    (derivesFrom : Kind → Kind → Prop)
    (identity : god = being ∧ being = understanding ∧ understanding = life)
    (unoriginated : ∀ x, ¬ derivesFrom god x)
    : god = life ∧ (∀ x, ¬ derivesFrom life x) := by
  have h := identity.1.trans (identity.2.1.trans identity.2.2)
  exact ⟨h,fun x => h ▸ unoriginated x⟩

/-- ST I. 18.3, ad 3 Preserving the individual and preserving the species. -/
theorem nutrition_and_generation_follow_from_the_two_needs_of_corruptible_life
    (Kind : Type)
    (organism spirit : Kind)
    (corruptible needsNutrition needsGeneration : Kind → Prop)
    (earthly : corruptible organism)
    (explanation : ∀ x, corruptible x → needsNutrition x ∧ needsGeneration x)
    (spiritual : ¬ corruptible spirit)
    : needsNutrition organism ∧ needsGeneration organism ∧ ¬ corruptible spirit := ⟨(explanation _ earthly).1,(explanation _ earthly).2,spiritual⟩

/-- ST I. 18.4, arg. 1 Living, moving and being in Acts. -/
theorem the_parallel_terms_in_acts_would_have_identical_scope_only_on_a_uniform_reading_of_in_god
    (Kind : Type)
    (item : Kind)
    (lifeInGod motionInGod : Kind → Prop)
    (static : ¬ motionInGod item)
    (transfer : ∀ x, lifeInGod x → motionInGod x)
    : ¬ lifeInGod item := fun h => static (transfer _ h)

/-- ST I. 18.4, arg. 2 What must an exemplar and its effect share?. -/
theorem requiring_an_exemplars_mode_of_being_in_its_product_would_make_a_nonliving_product_a_counterexample
    (Kind : Type)
    (stone : Kind)
    (livingInItself lifeInExemplar : Kind → Prop)
    (lifeless : ¬ livingInItself stone)
    (transfer : ∀ x, lifeInExemplar x → livingInItself x)
    : ¬ lifeInExemplar stone := fun h => lifeless (transfer _ h)

/-- ST I. 18.4, arg. 3 The more noble mode and the actual house. -/
theorem the_objection_compares_the_ontological_rank_of_a_design_with_the_actuality_of_a_finished_thing
    (Kind : Type)
    (design finishedHouse : Kind)
    (higherInLife moreActualAsHouse : Kind → Kind → Prop)
    (rank : higherInLife design finishedHouse)
    (actuality : ¬ moreActualAsHouse design finishedHouse)
    : ¬ (∀ x y, higherInLife x y → moreActualAsHouse x y) := fun h => actuality (h _ _ rank)

/-- ST I. 18.4, arg. 4 The limits of the argument from knowledge. -/
theorem knowledge_of_a_fault_or_an_unmade_possibility_tests_an_unrestricted_appeal_to_being_known
    (Kind : Type)
    (fault possibleWork : Kind)
    (known productiveLife : Kind → Prop)
    (awareness : known fault ∧ known possibleWork)
    (transfer : ∀ x, known x → productiveLife x)
    : productiveLife fault ∧ productiveLife possibleWork := ⟨transfer _ awareness.1,transfer _ awareness.2⟩

/-- ST I. 18.4, s. c. Where to pause in John’s prologue. -/
theorem the_johannine_inference_extends_to_every_created_thing_on_the_reading_that_joins_what_was_made_to_life_in_the_word
    (Kind : Type)
    (god : Kind)
    (made exemplarIsLife : Kind → Prop)
    (creation : ∀ x, x ≠ god → made x)
    (receivedReading : ∀ x, made x → exemplarIsLife x)
    : ∀ x, x ≠ god → exemplarIsLife x := fun x other => receivedReading _ (creation _ other)

/-- ST I. 18.4, s. c. Augustine’s box and Lombard’s ninth chapter. -/
theorem lombards_distinction_of_precreation_knowledge_from_natural_existence_applies_to_the_box_in_the_artisans_plan
    (Kind : Type)
    (work : Kind)
    (planned known natural presentToWisdom : Kind → Prop)
    (intention : planned work)
    (art : ∀ w, planned w → known w)
    (before : ∀ w, planned w → ¬ natural w)
    (presence : ∀ w, known w ↔ presentToWisdom w)
    : presentToWisdom work ∧ ¬ natural work := (Lombard.both_sides_of_the_precreation_question_are_answered_when_the_mode_of_being_is_qualified work planned known natural presentToWisdom intention art before presence).1

/-- ST I. 18.4, co. The middle term is divine understanding. -/
theorem the_exemplar_of_a_created_thing_in_the_divine_intellect_is_divine_life_by_the_identity_of_living_and_understanding
    (Person Kind : Type)
    (work : Person)
    (made : Person → Prop)
    (idea : Person → Kind)
    (understanding life : Kind)
    (presence : ∀ x, made x → idea x = understanding)
    (identity : understanding = life)
    (createdWork : made work)
    : idea work = life := effects_in_the_divine_intellect_are_life Person Kind made idea understanding life presence identity work createdWork

/-- ST I. 18.4, ad 1 Two senses of being in God. -/
theorem the_causal_conservation_of_motion_and_its_intellectual_presence_in_god_belong_to_different_respects
    (Person Kind : Type)
    (movingBody : Person)
    (exemplarOf : Person → Kind)
    (divineLife : Kind)
    (moves sustained : Person → Prop)
    (changes : Kind → Prop)
    (creature : moves movingBody ∧ sustained movingBody)
    (intellectual : exemplarOf movingBody = divineLife)
    (immutable : ¬ changes divineLife)
    : (moves movingBody ∧ sustained movingBody) ∧ ¬ changes (exemplarOf movingBody) := ⟨creature,intellectual ▸ immutable⟩

/-- ST I. 18.4, ad 2 What a plan transfers to a work. -/
theorem the_builder_and_the_house_share_a_formal_account_without_sharing_a_material_mode
    (Kind : Type)
    (plan house : Kind)
    (formalAccount : Kind → Kind)
    (material : Kind → Prop)
    (same : formalAccount plan = formalAccount house)
    (modes : ¬ material plan ∧ material house)
    : ¬ (∀ x y, formalAccount x = formalAccount y → (material x ↔ material y)) := fun h => modes.1 ((h _ _ same).2 modes.2)

/-- ST I. 18.4, ad 3 Absolute and specific comparison in natural things. -/
theorem a_house_can_have_a_higher_mode_in_intelligence_yet_be_more_truly_a_material_house_in_the_finished_work
    (Kind : Type)
    (plan work : Kind)
    (ranksHigher : Kind → Kind → Prop)
    (actualMaterialHouse : Kind → Prop)
    (order : ranksHigher plan work)
    (instantiation : ¬ actualMaterialHouse plan ∧ actualMaterialHouse work)
    : ranksHigher plan work ∧ actualMaterialHouse work ∧ ¬ (∀ x y, ranksHigher x y → actualMaterialHouse y → actualMaterialHouse x) := ⟨order,instantiation.2,fun h => instantiation.1 (h _ _ order instantiation.2)⟩

/-- ST I. 18.4, ad 4 Why evil is not called life in God. -/
theorem knowledge_of_a_defect_does_not_place_the_defect_among_goods_authored_and_kept_in_being_by_god
    (Kind : Type)
    (defect : Kind)
    (inGod fromGod throughGod authored good known : Kind → Prop)
    (causal : ∀ x, inGod x → fromGod x ∧ throughGod x)
    (fromSource : ∀ x, fromGod x → authored x)
    (throughSource : ∀ x, throughGod x → authored x)
    (goodness : ∀ x, authored x → good x)
    (privation : ¬ good defect)
    (knowledge : known defect)
    : known defect ∧ ¬ authored defect ∧ ¬ inGod defect := by
  have h := Lombard.divine_authorship_restricts_all_three_causal_expressions_without_restricting_knowledge defect inGod fromGod throughGod authored good known causal fromSource throughSource goodness privation knowledge
  exact ⟨h.1,h.2.1,h.2.2.2.2⟩

/-- ST I. 18.4, ad 4 The unmade possible. -/
theorem a_never_executed_work_is_life_under_intellection_without_having_life_as_an_actual_principle_of_its_production
    (Kind : Type)
    (possibleWork : Kind)
    (producible produced actuallyPractical purelySpeculative hasAccount : Kind → Prop)
    (endRule : ∀ x, actuallyPractical x ↔ produced x)
    (beyond : ∀ x, ¬ producible x → purelySpeculative x)
    (feasible : ∀ x, produced x → producible x)
    (unmade : producible possibleWork ∧ ¬ produced possibleWork)
    (account : ∀ x, producible x → hasAccount x)
    : hasAccount possibleWork ∧ ¬ actuallyPractical possibleWork := an_unmade_possibility_is_known_under_its_own_account_while_remaining_only_virtually_practical Kind possibleWork producible produced actuallyPractical purelySpeculative hasAccount endRule beyond feasible unmade account

end Aquinas.Prima
