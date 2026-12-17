import Scholasticism.Aquinas.ContraryJudgmentsAndTheirSubjects

namespace Aquinas.Prima

/-- ST I. 18.1, arg. 1 Motion as a kind of life. -/
theorem aristotles_comparison_of_motion_to_life_would_make_every_natural_movable_alive_only_if_taken_literally
    (Kind : Type)
    (natural participatesInMotion alive : Kind → Prop)
    (physics : ∀ x, natural x → participatesInMotion x)
    (literal : ∀ x, participatesInMotion x → alive x)
    : ∀ x, natural x → alive x := fun x h => literal _ (physics _ h)

/-- ST I. 18.1, arg. 2 Plant growth and local motion. -/
theorem the_priority_of_locomotion_does_not_itself_transfer_the_life_of_a_growing_plant_to_a_falling_body
    (Kind : Type)
    (stone plant : Kind)
    (localPrinciple growthPrinciple lifeSource : Kind → Prop)
    (bodies : localPrinciple stone ∧ growthPrinciple plant)
    (plantRule : ∀ x, growthPrinciple x → lifeSource x)
    (transfer : ∀ x y, localPrinciple x → lifeSource y → lifeSource x)
    : lifeSource stone := transfer _ _ bodies.1 (plantRule _ bodies.2)

/-- ST I. 18.1, arg. 3 Why water is called living. -/
theorem the_argument_from_living_water_requires_a_literal_attribution_to_the_element
    (Kind : Type)
    (water higher : Kind)
    (calledLiving alive : Kind → Prop)
    (above : Kind → Kind → Prop)
    (usage : calledLiving water)
    (rank : above higher water)
    (literal : ∀ x, calledLiving x → alive x)
    (transfer : ∀ x y, above x y → alive y → alive x)
    : alive higher := transfer _ _ rank (literal _ usage)

/-- ST I. 18.1, s. c. Dionysius on the remote echo of life. -/
theorem the_lowest_grade_of_living_participation_excludes_a_body_ranked_below_it
    (Kind : Type)
    (plant stone : Kind)
    (rank : Kind → Nat)
    (alive : Kind → Prop)
    (boundary : ∀ x, alive x → rank plant ≤ rank x)
    (below : rank stone < rank plant)
    : ¬ alive stone := fun h => Nat.not_le_of_gt below (boundary _ h)

/-- ST I. 18.1, co. Beginning to act from within. -/
theorem life_is_detected_in_an_animals_capacity_for_an_operation_whose_source_is_in_the_animal
    (Person Kind : Type)
    (animal corpse : Person)
    (operationOf intrinsic : Kind → Person → Prop)
    (alive : Person → Prop)
    (animalAct : ∃ k, operationOf k animal ∧ intrinsic k animal)
    (criterion : ∀ x, alive x ↔ (∃ k, operationOf k x ∧ intrinsic k x))
    (passive : ∀ op, operationOf op corpse → ¬ intrinsic op corpse)
    : alive animal ∧ ¬ alive corpse := by
  have r := life_and_an_intrinsic_source_of_operation Person Kind animal operationOf intrinsic alive animalAct criterion
  exact ⟨r.1,r.2 _ passive⟩

/-- ST I. 18.1, ad 1 The heavens and an animal’s heart. -/
theorem the_heart_analogy_threatens_to_make_the_world_an_animal_only_after_an_intrinsic_mover_is_added
    (Kind : Type)
    (heavens heart world : Kind)
    (sustainsMovement : Kind → Prop)
    (singleLivingWhole internallyMoved alive : Kind → Prop)
    (analogy : sustainsMovement heavens ∧ sustainsMovement heart)
    (animation : ∀ w, singleLivingWhole w → internallyMoved w)
    (internalLife : ∀ w, internallyMoved w → alive w)
    : (sustainsMovement heavens ∧ sustainsMovement heart) ∧ (singleLivingWhole world → alive world) := ⟨analogy,fun h => internalLife _ (animation _ h)⟩

/-- ST I. 18.1, ad 2 Motion in the proper condition and motion toward it. -/
theorem a_plant_exercising_its_natural_powers_differs_from_a_heavy_body_returning_to_its_natural_place
    (Kind : Type)
    (plant heavy : Kind)
    (inProperState moves intrinsicVitalAction : Kind → Prop)
    (growth : inProperState plant ∧ moves plant ∧ intrinsicVitalAction plant)
    (displacement : moves heavy ∧ ¬ inProperState heavy ∧ ¬ intrinsicVitalAction heavy)
    : (∃ x, inProperState x ∧ moves x ∧ intrinsicVitalAction x) ∧ ¬ (∀ x, moves x → intrinsicVitalAction x) := ⟨⟨plant,growth⟩,fun h => displacement.2.2 (h _ displacement.1)⟩

/-- ST I. 18.1, ad 3 The spring and the cistern. -/
theorem the_flow_of_spring_water_distinguishes_a_metaphorical_name_from_an_intrinsic_principle_of_life
    (Kind : Type)
    (spring pool : Kind)
    (connected flows initiatesVitalAction : Kind → Prop)
    (supply : connected spring ∧ ¬ connected pool)
    (contrast : ∀ x, flows x ↔ connected x)
    (dependence : ¬ initiatesVitalAction spring)
    : flows spring ∧ ¬ flows pool ∧ ¬ (∀ x, flows x → initiatesVitalAction x) := by
  have h := (contrast _).2 supply.1
  exact ⟨h,fun f => supply.2 ((contrast _).1 f),fun g => dependence (g _ h)⟩

/-- ST I. 18.2, arg. 1 How Aristotle divides living. -/
theorem a_division_by_feeding_sensing_moving_and_understanding_suggests_an_operational_genus
    (Kind : Type)
    (feeding : Kind)
    (differentiatesLiving operation livingHasOperationalGenus : Kind → Prop)
    (division : differentiatesLiving feeding)
    (use : operation feeding)
    (rule : ∀ x, differentiatesLiving x → operation x → livingHasOperationalGenus x)
    : livingHasOperationalGenus feeding := rule _ division use

/-- ST I. 18.2, arg. 2 Two ways to spend a life. -/
theorem different_characteristic_activities_explain_the_distinction_of_active_and_contemplative_lives
    (Person Kind : Type)
    (active contemplative : Person)
    (primaryWork : Person → Kind)
    (namesDiffer : Person → Person → Prop)
    (distinctWorks : primaryWork active ≠ primaryWork contemplative)
    (naming : ∀ p q, primaryWork p ≠ primaryWork q → namesDiffer p q)
    : namesDiffer active contemplative := naming _ _ distinctWorks

/-- ST I. 18.2, arg. 3 Knowing the Father and the one sent. -/
theorem johns_description_of_eternal_life_supplies_an_operational_use_of_the_word_life
    (Kind : Type)
    (learner : Kind)
    (knowsFather knowsChrist namedEternalLife : Kind → Prop)
    (knowledge : knowsFather learner ∧ knowsChrist learner)
    (witness : ∀ p, knowsFather p → knowsChrist p → namedEternalLife p)
    : namedEternalLife learner := witness _ knowledge.1 knowledge.2

/-- ST I. 18.2, s. c. Living as the being of a living thing. -/
theorem to_be_for_a_living_thing_is_to_live_under_the_description_of_its_substantial_nature
    (Kind : Type)
    (animal : Kind)
    (existsAsLivingNature lives currentlyWalks : Kind → Prop)
    (substance : existsAsLivingNature animal ∧ ¬ currentlyWalks animal)
    (account : ∀ x, existsAsLivingNature x → lives x)
    : lives animal ∧ ¬ currentlyWalks animal := ⟨account _ substance.1,substance.2⟩

/-- ST I. 18.2, co. From visible operations to the nature named. -/
theorem an_animal_at_rest_retains_the_nature_from_which_its_living_operations_arise
    (Kind : Type)
    (animal : Kind)
    (intrinsic capable active living : Kind → Prop)
    (rooted : intrinsic animal)
    (rest : ¬ active animal)
    (nature : ∀ x, intrinsic x → capable x)
    (naming : ∀ x, living x ↔ capable x)
    : living animal ∧ ¬ active animal := life_denotes_the_subject_of_living_operations Kind animal intrinsic capable active living rooted rest nature naming

/-- ST I. 18.2, ad 1 Powers underlying the division. -/
theorem organizing_the_four_grades_by_powers_places_an_oyster_between_a_plant_and_a_moving_animal
    (Kind : Type)
    (plant oyster bird human : Kind)
    (nourished senses travels understands : Kind → Prop)
    (levels : nourished plant ∧ senses oyster ∧ ¬ travels oyster ∧ travels bird ∧ understands human)
    : (∃ x, senses x ∧ ¬ travels x) ∧ nourished plant ∧ travels bird ∧ understands human := ⟨⟨oyster,levels.2.1,levels.2.2.1⟩,levels.1,levels.2.2.2⟩

/-- ST I. 18.2, ad 2 A habit becomes a settled way of life. -/
theorem a_habit_can_incline_someone_to_the_activity_by_which_their_life_is_described
    (Person Kind : Type)
    (p : Person)
    (contemplation : Kind)
    (hasHabit inclined ordersLife namedFor : Person → Kind → Prop)
    (formation : hasHabit p contemplation ∧ ordersLife p contemplation)
    (disposition : ∀ x a, hasHabit x a → inclined x a)
    (designation : ∀ x a, inclined x a → ordersLife x a → namedFor x a)
    : inclined p contemplation ∧ namedFor p contemplation := ⟨disposition _ _ formation.1,designation _ _ (disposition _ _ formation.1) formation.2⟩

end Aquinas.Prima
