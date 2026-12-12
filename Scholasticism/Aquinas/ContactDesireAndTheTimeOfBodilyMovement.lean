import Scholasticism.Aquinas.TheFormInMatterAndThePowerToDetermineIt

namespace Aquinas.Prima

/-- ST I. 105.2, arg. 1 Togetherness and touch. -/
theorem the_exclusion_of_touch_from_the_divine_names_excludes_immediate_motion_only_under_a_geometrical_contact_rule
    (Being : Type)
    (god : Being)
    (directlyMoves geometricallyTouches : Being → Prop)
    (apophatic : ¬ geometricallyTouches god)
    (extension : ∀ x, directlyMoves x → geometricallyTouches x)
    : ¬ directlyMoves god := by
  exact fun h => apophatic (extension _ h)

/-- ST I. 105.2, arg. 2 Who understands the end?. -/
theorem the_body_requires_intellectual_apprehension_only_if_it_must_itself_know_each_end_for_which_it_is_moved
    (Being : Type)
    (mover body : Being)
    (knowsEnd bringsAbout : Being → Prop)
    (directed : Being → Being → Prop)
    (knowledge : knowsEnd mover ∧ ¬ knowsEnd body)
    (rule : ∀ a b, directed a b → knowsEnd a → bringsAbout b)
    (order : directed mover body)
    : (bringsAbout body ∧ ¬ knowsEnd body) ∧ mover ≠ body := by
  exact ⟨⟨rule _ _ order knowledge.1,knowledge.2⟩,fun e => knowledge.2 (e ▸ knowledge.1)⟩

/-- ST I. 105.2, arg. 3 The argument from instantaneous motion. -/
theorem instantaneous_bodily_transition_would_identify_two_incompatible_endpoint_states_if_they_occupied_the_same_time
    (Stage Place : Type)
    (start finish : Stage)
    (position : Stage → Place)
    (opposites : position start ≠ position finish)
    : start ≠ finish ∧ ¬ (start = finish ∧ position start ≠ position finish) := by
  have h := fun e => opposites (congrArg position e)
  exact ⟨h,fun p => h p.1⟩

/-- ST I. 105.2, s. c. The waters of Genesis 1:9. -/
theorem the_gathering_of_waters_supplies_a_change_of_place_in_a_creature_whose_substance_persists
    (Thing Stage : Type)
    (before afterward : Stage)
    (subject place : Stage → Thing)
    (divineWork : Stage → Prop)
    (continuity : subject before = subject afterward)
    (relocation : place before ≠ place afterward)
    (agency : divineWork afterward)
    : (subject before = subject afterward ∧ before ≠ afterward) ∧ divineWork afterward ∧ ¬ (∀ x y, subject x = subject y → place x = place y) := by
  have h := a_change_only_of_location_does_not_require_making_a_new_substance_under_the_bodily_reading Thing Stage before afterward subject place continuity relocation
  exact ⟨h.1,agency,h.2⟩

/-- ST I. 105.2, co. Heating and the movement attributed to fire. -/
theorem the_ability_to_impress_form_reaches_both_movement_toward_the_form_and_movement_following_its_acquisition
    (Agent Body Motion : Type)
    (god : Agent)
    (body : Body)
    (canGive canDispose canMove : Agent → Body → Prop)
    (prepares follows feasible : Motion → Prop)
    (form : canGive god body)
    (before : ∀ a b, canGive a b → canDispose a b)
    (afterForm : ∀ a b, canGive a b → canMove a b)
    (kinds : ∀ m, prepares m ∨ follows m)
    (preparation : ∀ m, prepares m → canDispose god body → feasible m)
    (completed : ∀ m, follows m → canMove god body → feasible m)
    : (canDispose god body ∧ canMove god body) ∧ (∀ m, feasible m) := by
  have h := giving_form_includes_disposing_for_and_following_upon_form Agent Body god body canGive canDispose canMove form before afterForm
  exact ⟨h,fun m => (kinds m).elim (fun p => preparation _ p h.1) (fun f => completed _ f h.2)⟩

/-- ST I. 105.2, ad 1 Which direction of contact is denied?. -/
theorem moving_a_creature_can_constitute_contact_by_power_without_geometrical_contact_or_a_reciprocal_action_of_the_creature_on_god
    (Being : Type)
    (creature : Being)
    (moved effective geometrical actsBack : Being → Prop)
    (effect : moved creature)
    (contact : ∀ p, moved p → effective p)
    (separate : ¬ geometrical creature)
    (immutable : ¬ actsBack creature)
    : (effective creature ∧ ¬ geometrical creature ∧ ¬ actsBack creature) ∧ ¬ (∀ p, effective p → geometrical p) := by
  have h := contact_by_a_power_moving_a_body_does_not_require_the_mover_to_share_its_dimensions Being creature moved effective geometrical effect contact separate
  exact ⟨⟨h.1.1,h.1.2,immutable⟩,h.2⟩

/-- ST I. 105.2, ad 2 The end of action is known by God. -/
theorem an_end_known_and_desired_by_the_governing_agent_does_not_require_the_moved_body_to_know_that_end
    (Being Goal : Type)
    (god body : Being)
    (good : Goal)
    (knows wills movesFor : Being → Goal → Prop)
    (divine : knows god good ∧ wills god good)
    (bodily : ¬ knows body good)
    (direction : ∀ e, knows god e → wills god e → movesFor body e)
    : (movesFor body good ∧ knows god good) ∧ ¬ (∀ b e, movesFor b e → knows b e) := by
  have h := direction _ divine.1 divine.2
  exact ⟨⟨h,divine.1⟩,fun all => bodily (all _ _ h)⟩

/-- ST I. 105.2, ad 3 The antecedent of the physical comparison. -/
theorem the_reduction_against_infinite_power_in_a_magnitude_does_not_place_an_incorporeal_intelligent_agent_under_its_speed_rule
    (Agent : Type)
    (first : Agent)
    (inMagnitude unboundedPower : Agent → Prop)
    (comparisonSpeed : Agent → Nat)
    (infinite : unboundedPower first)
    (exercise : ∀ a, inMagnitude a → unboundedPower a → (∀ n: Nat, n ≤ comparisonSpeed a))
    : ¬ inMagnitude first ∧ ¬ (∃ v: Nat, ∀ n: Nat, n ≤ v) := by
  have noBound : ∀ v : Nat, ¬ (∀ n : Nat, n ≤ v) := fun v h => (Nat.not_succ_le_self v) (h (v+1))
  exact ⟨fun m => noBound _ (exercise _ m infinite),fun ⟨v,h⟩ => noBound v h⟩

end Aquinas.Prima
