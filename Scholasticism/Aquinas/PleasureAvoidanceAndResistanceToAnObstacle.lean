import Scholasticism.Aquinas.SensualityAsInclinationAndTheSensesOnWhichItDepends

namespace Aquinas.Prima

/-- ST I. 81.2, arg. 1 One power and a pair of contraries. -/
theorem white_and_black_within_sight_illustrate_one_formal_scale_but_do_not_exhaust_the_respects_under_which_harm_can_be_met
    (Person Kind : Type)
    (approach avoid resist : Person)
    (pleasant painful : Kind)
    (object : Person → Kind)
    (opposesObstacle : Person → Prop)
    (pair : object approach = pleasant ∧ object avoid = painful)
    (common : object resist = painful)
    (difference : opposesObstacle resist ∧ ¬ opposesObstacle avoid)
    : (object avoid = object resist ∧ avoid ≠ resist) ∧ ¬ (∀ p q, object p = object q → (opposesObstacle p ↔ opposesObstacle q)) := by
  have h := pair.2.trans common.symm
  exact ⟨⟨h,fun e => difference.2 (e ▸ difference.1)⟩,fun all => difference.2 ((all _ _ h).2 difference.1)⟩

/-- ST I. 81.2, arg. 2 What counts as suitable to sense. -/
theorem a_painful_defense_can_be_useful_to_an_animal_without_pleasing_its_senses
    (Kind : Type)
    (defense : Kind)
    (useful pleasant pursued : Kind → Prop)
    (engagement : pursued defense)
    (protection : useful defense ∧ ¬ pleasant defense)
    : (∃ k, pursued k ∧ useful k ∧ ¬ pleasant k) ∧ ¬ (∀ k, pursued k → pleasant k) := by
  exact ⟨⟨_,engagement,protection⟩,fun all => protection.2 (all _ engagement)⟩

/-- ST I. 81.2, arg. 3 Jerome on the leaven in the three measures. -/
theorem jeromes_application_of_the_three_measures_to_prudence_hatred_of_vice_and_desire_for_virtue_requires_distinct_offices_to_be_harmonized
    (Person Kind : Type)
    (reason anger desire : Person)
    (prudence hatred longing : Kind)
    (office : Person → Kind)
    (harmonized : Person → Prop)
    (reading : office reason = prudence ∧ office anger = hatred ∧ office desire = longing)
    (harmony : harmonized reason ∧ harmonized anger ∧ harmonized desire)
    (distinct : hatred ≠ longing)
    : (harmonized anger ∧ harmonized desire ∧ anger ≠ desire) ∧ ¬ (∀ x y, harmonized x → harmonized y → office x = office y) := by
  have d : office anger ≠ office desire := fun h => distinct (reading.2.1.symm.trans (h.trans reading.2.2))
  exact ⟨⟨harmony.2.1,harmony.2.2,fun e => d (congrArg office e)⟩,fun all => d (all _ _ harmony.2.1 harmony.2.2)⟩

/-- ST I. 81.2, s. c. The two branches in Nemesius and John of Damascus. -/
theorem the_two_responsive_kinds_of_nonrational_appetite_do_not_exhaust_every_operation_outside_deliberate_reason
    (Person : Type)
    (anger desire nutrition : Person)
    (nonrational responsive : Person → Prop)
    (domain : nonrational anger ∧ nonrational desire ∧ nonrational nutrition)
    (obedient : responsive anger ∧ responsive desire)
    (vegetative : ¬ responsive nutrition)
    : (responsive anger ∧ responsive desire ∧ ¬ responsive nutrition) ∧ ¬ (∀ p, nonrational p → responsive p) := by
  exact ⟨⟨obedient.1,obedient.2,vegetative⟩,fun all => vegetative (all _ domain.2.2)⟩

/-- ST I. 81.2, co. The arduous good. -/
theorem resistance_can_require_entering_a_difficulty_which_the_concupiscible_inclination_would_avoid
    (Person Kind : Type)
    (immediate defensive : Person)
    (encounter : Kind)
    (favors : Person → Kind → Prop)
    (aversion : ¬ favors immediate encounter)
    (resolution : favors defensive encounter)
    : (¬ favors immediate encounter ∧ favors defensive encounter) ∧ immediate ≠ defensive := by
  exact ⟨⟨aversion,resolution⟩,fun e => aversion (e ▸ resolution)⟩

/-- ST I. 81.2, co. Beginning in sorrow and ending in joy. -/
theorem a_passage_from_pain_through_anger_to_satisfaction_gives_different_starting_and_finishing_states_to_one_episode
    (Kind : Type)
    (start middle finish : Kind)
    (suffering angry joy : Kind → Prop)
    (nextStage : Kind → Kind → Prop)
    (history : suffering start ∧ angry middle ∧ joy finish)
    (steps : nextStage start middle ∧ nextStage middle finish)
    (contrast : ∀ t, suffering t → ¬ joy t)
    : (∃ t, nextStage start t ∧ angry t ∧ nextStage t finish) ∧ start ≠ finish ∧ ¬ joy start := by
  have n := contrast _ history.1
  exact ⟨⟨_,steps.1,history.2.1,steps.2⟩,fun e => n (e ▸ history.2.2),n⟩

/-- ST I. 81.2, co. The defender and the good defended. -/
theorem competition_for_food_can_put_a_defensive_action_in_the_service_of_the_underlying_appetite
    (Person Kind : Type)
    (obstacle food : Person)
    (anger desire : Kind)
    (blocks : Person → Person → Prop)
    (seeks removes : Kind → Person → Prop)
    (defends : Kind → Kind → Prop)
    (hindrance : blocks obstacle food)
    (ultimate : seeks desire food)
    (defense : removes anger obstacle)
    (service : ∀ x y p q, blocks x y → seeks p y → removes q x → defends q p)
    (asymmetric : ∀ x, ¬ blocks x x)
    : defends anger desire ∧ obstacle ≠ food := by
  exact ⟨removing_an_obstacle_serves_the_concupiscible_end Person Kind obstacle food anger desire blocks seeks removes defends hindrance ultimate defense service,fun e => asymmetric _ (e ▸ hindrance)⟩

/-- ST I. 81.2, ad 1 Avoiding harm and resisting attack. -/
theorem a_harmful_thing_can_be_both_avoided_as_bad_and_resisted_as_an_attacking_obstacle
    (Kind : Type)
    (danger unopposedHarm : Kind)
    (harmful attacking avoided fought : Kind → Prop)
    (threats : harmful danger ∧ attacking danger)
    (avoidedCase : harmful unopposedHarm ∧ ¬ attacking unopposedHarm)
    (flight : ∀ x, harmful x → avoided x)
    (defense : ∀ x, fought x → attacking x)
    : (avoided danger ∧ avoided unopposedHarm ∧ ¬ fought unopposedHarm) ∧ ¬ (∀ x, avoided x → fought x) := by
  have n : ¬ fought unopposedHarm := fun h => avoidedCase.2 (defense _ h)
  exact ⟨⟨flight _ threats.1,flight _ avoidedCase.1,n⟩,fun all => n (all _ (flight _ avoidedCase.1))⟩

/-- ST I. 81.2, ad 2 From unsensed significance to the useful object of defense. -/
theorem the_internal_estimate_of_utility_supplies_an_analogy_for_defensive_appetite_beyond_immediate_pleasure
    (Kind : Type)
    (wolf straw response : Kind)
    (avoids pursues harmful useful disagreeable pleasant : Kind → Prop)
    (sheep : avoids wolf ∧ harmful wolf ∧ ¬ disagreeable wolf)
    (bird : pursues straw ∧ useful straw ∧ ¬ pleasant straw)
    (defensive : useful response ∧ ¬ pleasant response)
    (practical : ∀ x, x = response → useful x → pursues x)
    : (harmful wolf ∧ useful straw) ∧ (pursues response ∧ ¬ pleasant response) ∧ ¬ (∀ x, avoids x → disagreeable x) := by
  have h := the_sheep_fleeing_a_wolf_and_the_bird_collecting_straw_require_different_practical_significances_beyond_sensory_pleasantness Kind wolf straw avoids pursues disagreeable pleasant harmful useful sheep bird
  exact ⟨h.1,⟨practical _ rfl defensive.1,defensive.2⟩,h.2.1⟩

/-- ST I. 81.2, ad 3 Hatred considered in itself and through its effect. -/
theorem a_choice_to_combat_what_is_hated_can_spring_from_hatred_without_identifying_the_passion_with_its_effect
    (Person Kind : Type)
    (hatred struggle : Person)
    (concupiscible irascible : Kind)
    (office : Person → Kind)
    (prompts : Person → Person → Prop)
    (source : office hatred = concupiscible)
    (effect : office struggle = irascible)
    (spring : prompts hatred struggle)
    (different : concupiscible ≠ irascible)
    : (∃ a, prompts hatred a ∧ office a = irascible) ∧ office hatred ≠ irascible ∧ hatred ≠ struggle := by
  have n : office hatred ≠ irascible := fun eq => different (source.symm.trans eq)
  exact ⟨⟨_,spring,effect⟩,n,fun e => n ((congrArg office e).trans effect)⟩

end Aquinas.Prima
