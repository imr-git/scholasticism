import Scholasticism.Aquinas.TheLivingHeavensAndTheScopeOfThePatristicWitnesses

namespace Aquinas.Prima

/-- ST I. 70.3, co. Nutrition, touch, and the heavenly body. -/
theorem nutritive_operation_and_sensory_apprehension_each_require_a_condition_excluded_from_the_medieval_celestial_body
    (Kind : Type)
    (star : Kind)
    (nourishes senses changes touches mixed : Kind → Prop)
    (nutritive : ∀ x, nourishes x → changes x)
    (sensitive : ∀ x, senses x → touches x)
    (touch : ∀ x, touches x → mixed x)
    (fifthBody : ¬ changes star ∧ ¬ mixed star)
    : (¬ nourishes star ∧ ¬ senses star) ∧ ¬ touches star := by
  have t := fun h => fifthBody.2 (touch _ h)
  exact ⟨⟨fun h => fifthBody.1 (nutritive _ h),fun h => t (sensitive _ h)⟩,t⟩

/-- ST I. 70.3, co. The help a body gives to understanding. -/
theorem the_intellects_need_for_bodily_images_in_humans_supplies_no_corresponding_need_for_union_with_the_unsensing_luminary
    (Kind : Type)
    (person star : Kind)
    (suppliesImages senses needsBodilyAid : Kind → Prop)
    (human : suppliesImages person)
    (assistance : ∀ x, needsBodilyAid x → suppliesImages x)
    (acquisition : ∀ x, suppliesImages x → senses x)
    (celestial : ¬ senses star)
    : (senses person ∧ ¬ suppliesImages star ∧ ¬ needsBodilyAid star) ∧ person ≠ star := by
  have p := acquisition _ human
  have n := fun h => celestial (acquisition _ h)
  exact ⟨⟨p,n,fun h => n (assistance _ h)⟩,fun e => celestial (e ▸ p)⟩

/-- ST I. 70.3, co. Which operation could justify union?. -/
theorem excluding_nutrition_sensation_and_the_bodily_aid_to_intellect_leaves_only_movement_as_a_proposed_end_of_stellar_union
    (Kind : Type)
    (star : Kind)
    (unionInView nutrition sense images motion : Kind → Prop)
    (purpose : unionInView star)
    (cases : ∀ x, unionInView x → nutrition x ∨ sense x ∨ images x ∨ motion x)
    (excluded : ¬ nutrition star ∧ ¬ sense star ∧ ¬ images star)
    : motion star ∧ ¬ (∀ x, unionInView x → nutrition x ∨ sense x ∨ images x) := by
  have h := cases _ purpose
  have n : ¬ (nutrition star ∨ sense star ∨ images star) := fun z => z.elim excluded.1 (fun w => w.elim excluded.2.1 excluded.2.2)
  exact ⟨h.elim (fun z => False.elim (excluded.1 z)) (fun w => w.elim (fun z => False.elim (excluded.2.1 z)) (fun v => v.resolve_left excluded.2.2)),fun all => n (all _ purpose)⟩

/-- ST I. 70.3, co. Contact of power. -/
theorem the_reach_of_an_incorporeal_mover_to_a_heavenly_body_need_not_be_reciprocal_contact_between_two_extended_bodies
    (Person Kind : Type)
    (mover body : Person)
    (place : Kind)
    (acts present measured : Person → Kind → Prop)
    (extended : Person → Prop)
    (act : acts mover place)
    (application : ∀ x p, acts x p → present x p)
    (measure : ∀ x p, measured x p → extended x)
    (spirit : ¬ extended mover)
    (occupant : present body place ∧ measured body place)
    : (present mover place ∧ present body place ∧ mover ≠ body) ∧ (measured body place ∧ ¬ measured mover place) := by
  have h := the_contact_of_an_extended_body_and_the_reach_of_an_angelic_power_do_not_supply_the_same_measure Person Kind mover body place acts present measured extended act application measure spirit occupant
  exact ⟨⟨h.1.1,occupant.1,h.2.1⟩,occupant.2,h.1.2⟩

/-- ST I. 70.3, co. A moving body and a natural resting place. -/
theorem a_motion_continuing_after_the_attainment_of_a_position_defeats_the_elemental_model_of_a_single_terminal_place
    (Kind : Type)
    (position : Kind)
    (reaches atRest continues : Kind → Prop)
    (singlePlace apprehending : Prop)
    (course : reaches position ∧ continues position)
    (motion : ∀ p, continues p → ¬ atRest p)
    (terminal : singlePlace → (∀ p, reaches p → atRest p))
    (alternatives : singlePlace ∨ apprehending)
    : ¬ singlePlace ∧ apprehending := by
  have n := fun h => motion _ course.2 (terminal h _ course.1)
  exact ⟨n,alternatives.resolve_left n⟩

/-- ST I. 70.3, co. One motion under two descriptions. -/
theorem using_animated_for_guidance_by_a_spirit_can_agree_in_fact_with_denying_a_luminary_the_soul_of_an_animal
    (Kind : Type)
    (mover sphere : Kind)
    (moves informs : Kind → Kind → Prop)
    (animalMode guided : Kind → Prop)
    (motion : moves mover sphere)
    (motor : ∀ x y, moves x y → guided y)
    (animation : ∀ y, animalMode y → (∃ x, informs x y))
    (celestial : ∀ x, ¬ informs x sphere)
    : (guided sphere ∧ ¬ animalMode sphere) ∧ ¬ (∀ x, guided x → animalMode x) := by
  have h := moving_a_luminary_need_not_be_its_substantial_form Kind mover sphere moves informs animalMode guided motion motor animation celestial
  exact ⟨h,fun all => h.2 (all _ h.1)⟩

/-- ST I. 70.3, ad 1 What the ornaments have in common. -/
theorem movement_from_a_living_source_can_be_shared_by_a_star_and_an_animal_without_a_shared_intrinsic_soul
    (Kind : Type)
    (star animal spirit : Kind)
    (moves : Kind → Kind → Prop)
    (living : Kind → Prop)
    (causes : moves spirit star ∧ moves animal animal)
    (lives : living spirit ∧ living animal)
    (body : ¬ living star)
    : ((∃ m, living m ∧ moves m star) ∧ (∃ m, living m ∧ moves m animal)) ∧ ¬ (∀ y, (∃ m, living m ∧ moves m y) → living y) := by
  have s : ∃ m, living m ∧ moves m star := ⟨_,lives.1,causes.1⟩
  exact ⟨⟨s,⟨_,lives.2,causes.2⟩⟩,fun all => body (all _ s)⟩

/-- ST I. 70.3, ad 2 Two comparisons of forms. -/
theorem the_perfection_of_matter_as_matter_can_reverse_the_ranking_obtained_from_life_without_contradiction
    (Kind : Type)
    (celestial animal : Kind)
    (absolute asForm : Kind → Nat)
    (life : absolute celestial < absolute animal)
    (completion : asForm animal < asForm celestial)
    : (celestial ≠ animal ∧ asForm animal < asForm celestial) ∧ ¬ (∀ x y, absolute x < absolute y → asForm x ≤ asForm y) := by
  exact ⟨⟨fun e => (Nat.ne_of_lt life) (congrArg absolute e),completion⟩,fun all => (Nat.not_le_of_lt completion) (all _ _ life)⟩

/-- ST I. 70.3, ad 3 Principal and instrument. -/
theorem a_living_principal_can_operate_through_a_nonliving_moved_instrument_in_producing_a_living_effect
    (Kind : Type)
    (mover tool animal : Kind)
    (employs produces : Kind → Kind → Prop)
    (alive : Kind → Prop)
    (principal : alive mover)
    (use : employs mover tool)
    (generated : produces tool animal ∧ alive animal)
    (toolLife : ¬ alive tool)
    (operation : ∀ p i e, employs p i → produces i e → produces p e)
    : (produces mover animal ∧ produces tool animal ∧ mover ≠ tool) ∧ ¬ (∀ x y, produces x y → alive y → alive x) := by
  exact ⟨⟨operation _ _ _ use generated.1,generated.1,fun e => toolLife (e ▸ principal)⟩,fun all => toolLife (all _ _ generated.1 generated.2)⟩

/-- ST I. 70.3, ad 4 The passive principle of natural motion. -/
theorem an_intrinsic_aptitude_to_be_moved_does_not_place_the_active_principle_of_that_motion_inside_the_body
    (Kind : Type)
    (star : Kind)
    (passiveApt natural internalActive : Kind → Prop)
    (aptitude : passiveApt star)
    (fitting : ∀ x, passiveApt x → natural x)
    (external : ¬ internalActive star)
    : (natural star ∧ ¬ internalActive star) ∧ ¬ (∀ x, natural x → internalActive x) := by
  have h := fitting _ aptitude
  exact ⟨⟨h,external⟩,fun all => external (all _ h)⟩

/-- ST I. 70.3, ad 5 The subject of self-motion. -/
theorem the_whole_composed_of_mover_and_moved_can_move_itself_without_the_mover_being_the_substantial_form_of_the_moved_part
    (Kind : Type)
    (whole mover body : Kind)
    (part moves informs : Kind → Kind → Prop)
    (selfMoving : Kind → Prop)
    (members : part mover whole ∧ part body whole)
    (agency : moves mover body)
    (unity : ∀ w m b, part m w → part b w → moves m b → selfMoving w)
    (unionMode : ¬ informs mover body)
    : (selfMoving whole ∧ ¬ informs mover body) ∧ ¬ (∀ m x, moves m x → informs m x) := by
  exact ⟨⟨unity _ _ _ members.1 members.2 agency,unionMode⟩,fun all => unionMode (all _ _ agency)⟩

end Aquinas.Prima
