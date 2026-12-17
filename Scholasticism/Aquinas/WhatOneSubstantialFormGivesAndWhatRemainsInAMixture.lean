import Scholasticism.Aquinas.TheGradesOfLifeAndTheUnityOfTheAnimal

namespace Aquinas.Prima

/-- ST I. 76.4, arg. 1 A body potentially alive. -/
theorem the_definition_of_soul_as_act_of_a_body_would_require_another_substantial_form_if_it_presupposed_an_actually_existing_body_without_soul
    (Kind : Type)
    (soul : Kind)
    (makesBody alreadyPresent : Kind → Prop)
    (earlierBody : ∃ f, makesBody f ∧ alreadyPresent f)
    (absent : ¬ alreadyPresent soul)
    : ∃ f, makesBody f ∧ f ≠ soul := by
  obtain ⟨f,h,k⟩ := earlierBody
  exact ⟨f,h,fun e => absent (e ▸ k)⟩

/-- ST I. 76.4, arg. 2 The source and patient of self-motion. -/
theorem the_self_movers_distinct_moved_part_would_need_a_prior_form_if_it_were_already_a_body_before_the_soul_acts_as_form
    (Kind : Type)
    (soul : Kind)
    (actualizesMoved priorToSoul : Kind → Prop)
    (body : ∃ f, actualizesMoved f)
    (earlier : ∀ f, actualizesMoved f → priorToSoul f)
    (asymmetry : ¬ priorToSoul soul)
    : ∃ f, actualizesMoved f ∧ priorToSoul f ∧ f ≠ soul := by
  obtain ⟨f,h⟩ := body
  have k := earlier _ h
  exact ⟨f,h,k,fun e => asymmetry (e ▸ k)⟩

/-- ST I. 76.4, arg. 3 The ordering of forms from matter. -/
theorem immediate_actualization_of_matter_only_entails_minimum_rank_if_all_immediate_forms_have_the_same_lowest_rank
    (Kind : Type)
    (soul : Kind)
    (immediate : Kind → Prop)
    (rank : Kind → Nat)
    (superior : 0 < rank soul)
    (ordering : ∀ f, immediate f → rank f = 0)
    : ¬ immediate soul ∧ rank soul ≠ 0 := by
  have n := Nat.ne_of_gt superior
  exact ⟨fun h => n (ordering _ h),n⟩

/-- ST I. 76.4, arg. 4 Is mixture only the loss of the ingredients. -/
theorem distinguishing_mixture_from_complete_corruption_yields_other_actual_forms_only_if_surviving_powers_require_the_forms_themselves_as_substances
    (Kind : Type)
    (element soul : Kind)
    (survivesInPower actualForm : Kind → Prop)
    (different : element ≠ soul)
    (constituent : survivesInPower element)
    (transfer : ∀ x, survivesInPower x → actualForm x)
    : actualForm element ∧ (∃ x, actualForm x ∧ x ≠ soul) := by
  have h := transfer _ constituent
  exact ⟨h,⟨element,h,different⟩⟩

/-- ST I. 76.4, s. c. One substantial existence. -/
theorem the_uniqueness_of_a_humans_substantial_act_of_being_gives_one_substantial_form_under_the_nonduplication_principle
    (Kind : Type)
    (soul : Kind)
    (substantial : Kind → Prop)
    (gives : Kind → Kind)
    (sharedBeing : Kind)
    (life : substantial soul)
    (one : ∀ f, substantial f → gives f = sharedBeing)
    (principle : ∀ f g, substantial f → substantial g → gives f = gives g → f = g)
    : (∀ f, substantial f → f = soul) ∧ ¬ (∃ f, substantial f ∧ f ≠ soul) := by
  have h : ∀ f, substantial f → f = soul := fun f ht => principle _ _ ht life ((one _ ht).trans (one _ life).symm)
  exact ⟨h,fun ⟨f,ht,n⟩ => n (h _ ht)⟩

/-- ST I. 76.4, co. Heating and generation. -/
theorem heating_an_existing_subject_changes_its_qualification_without_generating_the_subject_which_remains
    (Kind : Type)
    (cold heated : Kind)
    (existsAt hot : Kind → Prop)
    (before : existsAt cold ∧ ¬ hot cold)
    (after : existsAt heated ∧ hot heated)
    : (cold ≠ heated ∧ existsAt cold ∧ existsAt heated) ∧ ¬ (∀ x y, ¬ hot x → hot y → ¬ existsAt x) := by
  exact ⟨⟨fun e => before.2 (e ▸ after.2),before.1,after.1⟩,fun all => all _ _ before.2 after.2 before.1⟩

/-- ST I. 76.4, co. Motor or substantial form. -/
theorem an_already_substantial_substrate_would_reduce_the_arrival_of_the_human_soul_to_a_qualified_change
    (Kind : Type)
    (soul : Kind)
    (prior actualBefore givesBeing substantial : Kind → Prop)
    (form : substantial soul)
    (actuality : ∀ f, substantial f → givesBeing f)
    (earlier : ∀ f, prior f → actualBefore f)
    (limitation : ∀ f, actualBefore f → ¬ givesBeing f)
    : (substantial soul ∧ givesBeing soul) ∧ ¬ prior soul := by
  have n := a_prior_substantial_form_would_make_the_soul_accidental Kind soul prior actualBefore givesBeing substantial form actuality earlier limitation
  exact ⟨⟨form,actuality _ form⟩,n⟩

/-- ST I. 76.4, co. What the higher form contains. -/
theorem one_rational_form_can_supply_a_bodily_power_through_its_retention_of_the_lower_grade_which_has_that_power
    (Person Kind : Type)
    (higher animal bodily : Person)
    (power : Kind)
    (exercises : Person → Kind → Prop)
    (retains : Person → Person → Prop)
    (first : retains higher animal)
    (second : retains animal bodily)
    (preserve : ∀ x y f, retains x y → exercises y f → exercises x f)
    (bodilyAct : exercises bodily power)
    : exercises higher power ∧ exercises animal power := by
  have h := the_intellectual_souls_ability_to_supply_both_subordinate_grades_of_operation_transfers_through_the_sensitive_grade Person Kind higher animal bodily exercises retains first second preserve
  exact ⟨h.2 _ bodilyAct,preserve _ _ _ second bodilyAct⟩

/-- ST I. 76.4, ad 1 Aristotle’s qualification of potential life. -/
theorem the_ability_of_the_living_body_to_exercise_a_second_act_can_remain_while_its_first_actuality_is_already_present
    (Kind : Type)
    (sleeping acting : Kind)
    (alive usesSense canExercise : Kind → Prop)
    (first : alive sleeping ∧ alive acting)
    (activity : ¬ usesSense sleeping ∧ usesSense acting)
    (capacity : ∀ t, alive t → canExercise t)
    : (alive sleeping ∧ canExercise sleeping ∧ ¬ usesSense sleeping) ∧ ¬ (∀ t, canExercise t → ¬ alive t) := by
  have h := capacity _ first.1
  exact ⟨⟨first.1,h,activity.1⟩,fun all => all _ h first.1⟩

/-- ST I. 76.4, ad 2 Constitution and movement. -/
theorem the_bodys_prior_actuality_for_motion_is_explained_by_the_very_soul_whose_motive_power_later_moves_it
    (Kind : Type)
    (formation motion : Kind)
    (prior : Kind → Kind → Prop)
    (source : Kind → Kind)
    (soul : Kind)
    (order : prior formation motion)
    (strict : ∀ t, ¬ prior t t)
    (formative : source formation = soul)
    (motive : source motion = soul)
    : (formation ≠ motion ∧ source formation = source motion) ∧ ¬ (∀ x y, prior x y → source x ≠ source y) := by
  have same := formative.trans motive.symm
  exact ⟨⟨fun e => strict _ (e ▸ order),same⟩,fun all => all _ _ order same⟩

/-- ST I. 76.4, ad 3 The scale of perfections received by matter. -/
theorem two_immediate_forms_can_differ_in_rank_by_the_additional_perfection_one_supplies
    (Kind : Type)
    (lower higher : Kind)
    (immediate givesBeing understands : Kind → Prop)
    (both : immediate lower ∧ immediate higher)
    (first : givesBeing lower ∧ ¬ understands lower)
    (last : givesBeing higher ∧ understands higher)
    : (immediate lower ∧ immediate higher ∧ lower ≠ higher) ∧ ¬ (∀ x y, immediate x → immediate y → (understands x ↔ understands y)) := by
  have n : lower ≠ higher := fun e => first.2 (e ▸ last.2)
  exact ⟨⟨both.1,both.2,n⟩,fun all => first.2 ((all _ _ both.1 both.2).2 last.2)⟩

/-- ST I. 76.4, ad 4 The position attributed to Avicenna. -/
theorem two_intact_elementary_bodies_that_require_distinct_places_cannot_each_be_present_throughout_a_homogeneous_mixture
    (Person Kind : Type)
    (fire water : Person)
    (point : Kind)
    (occupies : Person → Kind → Prop)
    (throughout : Person → Prop)
    (elements : fire ≠ water)
    (each : ∀ b, throughout b → occupies b point)
    (exclusion : ∀ x y k, occupies x k → occupies y k → x = y)
    : ¬ (throughout fire ∧ throughout water) ∧ ¬ (∀ b, throughout b) := by
  have n : ¬ (throughout fire ∧ throughout water) := fun h => elements (exclusion _ _ _ (each _ h.1) (each _ h.2))
  exact ⟨n,fun all => n ⟨all _,all _⟩⟩

/-- ST I. 76.4, ad 4 The position attributed to Averroes. -/
theorem graded_amounts_of_some_quality_and_the_kinds_of_substantial_forms_have_different_rules_for_preserving_identity
    (Kind : Type)
    (first second : Kind)
    (degree kind : Kind → Nat)
    (substantive accidental : Kind → Prop)
    (degrees : degree first ≠ degree second)
    (unchanged : kind first = kind second)
    (determinate : ∀ x y, substantive x → substantive y → degree x ≠ degree y → kind x ≠ kind y)
    (division : ∀ x, substantive x ∨ accidental x)
    : ¬ (substantive first ∧ substantive second) ∧ ¬ (∃ x, ¬ substantive x ∧ ¬ accidental x) := by
  exact ⟨fun h => determinate _ _ h.1 h.2 degrees unchanged,fun ⟨x,noSub,noAcc⟩ => (division x).elim noSub noAcc⟩

/-- ST I. 76.4, ad 4 Virtual presence of the elements. -/
theorem a_tempered_quality_can_retain_an_elements_power_while_the_actual_substantial_form_is_the_mixtures_own
    (Kind : Type)
    (element mixture : Kind)
    (quality : Kind)
    (retainsPower disposes : Kind → Kind → Prop)
    (actualForm : Kind → Prop)
    (weakened : retainsPower quality element)
    (disposition : disposes quality mixture)
    (one : actualForm mixture ∧ ¬ actualForm element)
    : (retainsPower quality element ∧ disposes quality mixture ∧ element ≠ mixture) ∧ ¬ (∀ q e, retainsPower q e → actualForm e) := by
  exact ⟨⟨weakened,disposition,fun e => one.2 (e ▸ one.1)⟩,fun all => one.2 (all _ _ weakened)⟩

end Aquinas.Prima
