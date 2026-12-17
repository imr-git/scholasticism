import Scholasticism.Aquinas.TheGoodSoughtInAnActOfResistance

namespace Aquinas.Prima

/-- ST I. 104.1, arg. 1 What the evenness of two illustrates. -/
theorem an_indestructible_form_has_no_intrinsic_principle_of_corruption_under_the_objectors_exhaustion_of_form_and_matter
    (Subject : Type)
    (separate fixed : Subject)
    (inForm inMatter corruptible needsCause : Subject → Prop)
    (formal : ¬ inForm separate ∧ ¬ inForm fixed)
    (material : ¬ inMatter separate ∧ ¬ inMatter fixed)
    (exhaustion : ∀ s, corruptible s → inForm s ∨ inMatter s)
    (participation : needsCause separate)
    : (¬ corruptible separate ∧ ¬ corruptible fixed) ∧ ¬ (∀ s, needsCause s → corruptible s) := by
  have n : ¬ corruptible separate := fun c => (exhaustion _ c).elim formal.1 material.1
  exact ⟨⟨n,fun c => (exhaustion _ c).elim formal.2 material.2⟩,fun all => n (all _ participation)⟩

/-- ST I. 104.1, arg. 2 The two surviving effects. -/
theorem a_house_standing_after_the_builder_departs_and_water_remaining_warm_for_a_time_refute_the_immediate_disappearance_of_every_produced_effect
    (Effect : Type)
    (house heat : Effect)
    (produced agentActive remains : Effect → Prop)
    (building : produced house ∧ ¬ agentActive house ∧ remains house)
    (warming : produced heat ∧ ¬ agentActive heat ∧ remains heat)
    : (∃ e, produced e ∧ remains e ∧ ¬ agentActive e) ∧ ¬ (∀ e, produced e → ¬ agentActive e → ¬ remains e) := by
  exact ⟨⟨house,building.1,building.2.2,building.2.1⟩,fun all => all heat warming.1 warming.2.1 warming.2.2⟩

/-- ST I. 104.1, arg. 3 The creature which has no contrary. -/
theorem absence_of_a_natural_destroyer_excludes_destruction_by_a_contrary_without_establishing_independence_of_a_sustaining_cause
    (Subject Agent : Type)
    (spirit : Subject)
    (corrupts : Agent → Subject → Prop)
    (destroyed dependent : Subject → Prop)
    (none : ∀ a, ¬ corrupts a spirit)
    (violence : ∀ s, destroyed s → (∃ a, corrupts a s))
    (participation : dependent spirit)
    : (¬ destroyed spirit ∧ dependent spirit) ∧ ¬ (∀ s, dependent s → destroyed s) := by
  have n : ¬ destroyed spirit := fun d => (violence _ d).elim (fun a h => none a h)
  exact ⟨⟨n,participation⟩,fun h => n (h _ participation)⟩

/-- ST I. 104.1, arg. 4 Must conservation keep adding something?. -/
theorem the_objection_from_an_ever_growing_effect_requires_every_efficacious_act_of_conservation_to_add_a_new_item
    (Stage : Type)
    (prior afterward : Stage)
    (additions : Stage → Nat)
    (efficacious : Stage → Prop)
    (noIncrease : additions afterward = additions prior)
    (novelty : efficacious afterward → additions prior < additions afterward)
    : ¬ efficacious afterward := by
  intro h
  have lt := novelty h
  rw [noIncrease] at lt
  exact Nat.lt_irrefl _ lt

/-- ST I. 104.1, s. c. Hebrews distinguishes creation and support. -/
theorem the_sons_upholding_all_things_in_hebrews_grounds_a_claim_about_present_support_in_addition_to_the_claim_about_making_the_ages
    (Thing Stage : Type)
    (creature : Thing)
    (making present : Stage)
    (made sustained : Thing → Stage → Prop)
    (existing : Thing → Prop)
    (creation : made creature making)
    (creatureNow : existing creature)
    (bearing : ∀ x, existing x → sustained x present)
    : (made creature making ∧ sustained creature present) ∧ ¬ (∃ x, existing x ∧ ¬ sustained x present) := by
  exact ⟨⟨creation,bearing _ creatureNow⟩,fun ⟨x,e,n⟩ => n (bearing x e)⟩

/-- ST I. 104.1, co. Two meanings of conserving. -/
theorem a_guardian_prevents_a_childs_fall_into_fire_while_a_creature_with_no_natural_destroyer_still_needs_direct_support
    (Thing : Type)
    (child incorruptible : Thing)
    (endangered safeguarded participates existsNow dependsNow active : Thing → Prop)
    (guard : endangered child ∧ safeguarded child)
    (safe : ¬ endangered incorruptible)
    (nature : participates incorruptible)
    (existence : existsNow incorruptible)
    (dependent : ∀ x, participates x → existsNow x → dependsNow x)
    (cause : ∀ x, dependsNow x → active x)
    : (endangered child ∧ safeguarded child) ∧ (active incorruptible ∧ ¬ endangered incorruptible) ∧ ¬ (∀ x, active x → endangered x) := by
  have h := participated_existence_requires_continued_causation Thing incorruptible participates existsNow dependsNow active nature existence dependent cause
  exact ⟨guard,⟨h,safe⟩,fun all => safe (all _ h)⟩

/-- ST I. 104.1, co. The house and its builder. -/
theorem lombards_reading_of_augustines_standing_house_separates_the_end_of_building_from_the_continuance_of_created_being
    (Thing Stage : Type)
    (creature house : Thing)
    (seventh : Stage)
    (subsists sustained established attended : Thing → Stage → Prop)
    (currentLife : subsists creature seventh)
    (dependence : ∀ k t, subsists k t → sustained k t)
    (rest : ∀ k, ¬ established k seventh)
    (building : subsists house seventh)
    (absent : ¬ attended house seventh)
    : (sustained creature seventh ∧ ¬ established creature seventh) ∧ (subsists house seventh ∧ ¬ attended house seventh) ∧ ¬ (∀ k, ¬ sustained k seventh) := by
  have h := Lombard.the_builders_departure_from_a_standing_house_does_not_model_the_creators_withdrawal_from_a_subsisting_creature creature house seventh subsists sustained established attended currentLife dependence rest building absent
  exact ⟨h.1,h.2.1,h.2.2.2⟩

/-- ST I. 104.1, co. Generation within a species. -/
theorem causing_this_subject_to_acquire_a_form_does_not_make_the_generator_the_cause_of_the_common_form_as_such
    (Bearer : Type)
    (parent child : Bearer)
    (sharesForm : Bearer → Prop)
    (givesForm : Bearer → Bearer → Prop)
    (kind : sharesForm parent ∧ sharesForm child)
    (generation : givesForm parent child)
    (prior : ¬ givesForm parent parent)
    : (givesForm parent child ∧ sharesForm child) ∧ ¬ (∀ x, sharesForm x → givesForm parent x) := by
  exact ⟨⟨generation,kind.2⟩,fun all => prior (all _ kind.1)⟩

/-- ST I. 104.1, co. Water and air. -/
theorem a_residual_heat_and_an_illumination_lost_with_the_source_distinguish_two_ways_a_subject_can_receive_a_quality
    (State : Type)
    (converted warm lit : State)
    (soon later quality : State → Prop)
    (full : soon converted ∧ later converted)
    (residual : soon warm ∧ ¬ later warm)
    (illumination : quality lit ∧ ¬ soon lit)
    : (converted ≠ warm ∧ warm ≠ lit ∧ converted ≠ lit) ∧ ¬ (∀ x, quality x → soon x) := by
  exact a_temporary_residue_of_heat_and_the_immediate_loss_of_light_express_different_degrees_of_dependence_on_the_agent State converted warm lit soon later quality full residual illumination

/-- ST I. 104.1, co. Two Augustinian comparisons. -/
theorem the_soul_illuminated_by_god_and_the_creature_sustained_in_being_give_two_distinct_applications_of_augustines_luminous_air
    (Person Stage : Type)
    (human : Person)
    (dim : Stage)
    (existsAt sustained illuminated enlightened : Person → Stage → Prop)
    (life : existsAt human dim)
    (darkness : ¬ enlightened human dim)
    (being : ∀ p t, existsAt p t → sustained p t)
    (light : ∀ p t, illuminated p t → enlightened p t)
    : (sustained human dim ∧ ¬ illuminated human dim) ∧ ¬ (∀ p t, existsAt p t → illuminated p t) := by
  have n := fun h => darkness (light _ _ h)
  exact ⟨⟨being _ _ life,n⟩,fun all => n (all _ _ life)⟩

/-- ST I. 104.1, co. Gregory on the meaning of Job’s alone. -/
theorem job_can_call_god_alone_immutable_in_his_own_being_while_the_creatures_listed_by_gregory_really_exist_through_a_sustaining_cause
    (Being : Type)
    (god creature : Being)
    (existsAt underived sustained : Being → Prop)
    (real : existsAt god ∧ existsAt creature)
    (two : creature ≠ god)
    (restriction : ∀ x, underived x → x = god)
    (dependence : ∀ x, existsAt x → ¬ underived x → sustained x)
    : (existsAt creature ∧ ¬ underived creature ∧ sustained creature) ∧ ¬ (∀ x, existsAt x → x = god) := by
  have n := fun h => two (restriction _ h)
  exact ⟨⟨real.2,n,dependence _ real.2 n⟩,fun all => two (all _ real.2)⟩

/-- ST I. 104.1, ad 1 Where Aquinas locates the power of withdrawal. -/
theorem a_form_necessarily_followed_by_existence_on_the_supposition_of_influx_does_not_make_the_influx_itself_intrinsically_necessary
    (Case : Type)
    (withSource withdrawn : Case)
    (form influx existsAt : Case → Prop)
    (condition : ∀ c, form c → influx c → existsAt c)
    (present : form withSource ∧ influx withSource)
    (removed : ¬ influx withdrawn)
    (participation : ∀ c, existsAt c → influx c)
    : (existsAt withSource ∧ ¬ existsAt withdrawn) ∧ ¬ (∀ c, existsAt c) := by
  have n := fun e => removed (participation _ e)
  exact ⟨⟨condition _ present.1 present.2,n⟩,fun all => n (all _)⟩

/-- ST I. 104.1, ad 2 The relevant causal power. -/
theorem granting_a_created_effect_independence_of_the_very_source_of_its_existence_would_remove_the_presupposition_that_it_is_that_sources_effect
    (Thing : Type)
    (creature : Thing)
    (givenBeing persists unsupported : Thing → Prop)
    (creation : givenBeing creature)
    (dependence : ∀ x, givenBeing x → persists x → ¬ unsupported x)
    : ¬ (persists creature ∧ unsupported creature) := by
  exact fun h => dependence _ creation h.1 h.2

/-- ST I. 104.1, ad 3 What the absence of a destroyer proves. -/
theorem incorruptibility_removes_the_need_for_a_guard_against_a_contrary_while_leaving_the_question_of_direct_support_open
    (Thing : Type)
    (spirit : Thing)
    (threat needsGuard receivesBeing : Thing → Prop)
    (incorruptible : ¬ threat spirit)
    (indirect : ∀ x, needsGuard x → threat x)
    (existence : receivesBeing spirit)
    : (¬ needsGuard spirit ∧ receivesBeing spirit) ∧ ¬ (∀ x, receivesBeing x → needsGuard x) := by
  have n := fun h => incorruptible (indirect _ h)
  exact ⟨⟨n,existence⟩,fun all => n (all _ existence)⟩

/-- ST I. 104.1, ad 4 The continuation of the giving. -/
theorem two_times_at_which_a_creature_receives_the_same_gift_of_being_do_not_require_two_giving_acts
    (Stage Act : Type)
    (first later : Stage)
    (giving : Act)
    (receivedFrom : Stage → Act)
    (distinct : first ≠ later)
    (persists : receivedFrom first = giving ∧ receivedFrom later = giving)
    : receivedFrom first = receivedFrom later ∧ ¬ (∀ t u, receivedFrom t = receivedFrom u → t = u) := by
  have h := persists.1.trans persists.2.symm
  exact ⟨h,fun inj => distinct (inj _ _ h)⟩

end Aquinas.Prima
