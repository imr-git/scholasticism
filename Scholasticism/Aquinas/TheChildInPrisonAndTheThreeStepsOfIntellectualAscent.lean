import Scholasticism.Aquinas.AdamsOrdinaryApprehensionTheMirrorAndTheTwoSensesOfObscurity

namespace Aquinas.Prima

/-- ST I. 94.2, arg. 1 The mother and the child born in prison. -/
theorem the_prisoners_lack_of_experience_does_not_discredit_the_mothers_testimony_or_decide_how_adam_knew_the_angels
    (Person Thing : Type)
    (mother child : Person)
    (sun : Thing)
    (experienced heard : Person → Thing → Prop)
    (existsOutside : Thing → Prop)
    (witness : experienced mother sun ∧ existsOutside sun)
    (report : heard child sun ∧ ¬ experienced child sun)
    : (mother ≠ child ∧ existsOutside sun) ∧ ¬ (∀ p x, heard p x → ¬ experienced p x → ¬ existsOutside x) := by
  exact ⟨⟨fun e => report.2 (e ▸ witness.1),witness.2⟩,fun all => all _ _ report.1 report.2 witness.2⟩

/-- ST I. 94.2, arg. 2 Two possible impediments. -/
theorem removing_the_weight_of_a_corruptible_body_leaves_open_the_proportion_of_the_human_knowers_natural_object
    (Object : Type)
    (angelicEssence : Object)
    (impedes proportioned seen : Object → Prop)
    (freedom : ¬ impedes angelicEssence)
    (disparity : ¬ proportioned angelicEssence)
    (access : ∀ x, seen x → proportioned x)
    : (¬ impedes angelicEssence ∧ ¬ seen angelicEssence) ∧ ¬ (∀ x, ¬ impedes x → seen x) := by
  exact freedom_from_organic_damage_does_not_supply_every_proportion_needed_for_intellectual_reception Object angelicEssence impedes proportioned seen freedom disparity access

/-- ST I. 94.2, arg. 3 The subject of the rule in the Book of Causes. -/
theorem a_rule_about_self_knowing_separate_intelligences_reaches_an_embodied_self_knower_only_with_a_further_premise
    (Being : Type)
    (angel human : Being)
    (intellect actual byEssence : Being → Prop)
    (kind : intellect angel ∧ intellect human)
    (grade : actual angel ∧ ¬ actual human)
    (mode : ∀ x, byEssence x ↔ actual x)
    : (byEssence angel ∧ ¬ byEssence human) ∧ ¬ (∀ x, intellect x → byEssence x) := by
  exact a_common_intellectual_genus_does_not_make_the_mode_of_self_knowledge_common_to_an_angel_and_a_human Being angel human intellect actual byEssence kind grade mode

/-- ST I. 94.2, s. c. What can be inferred from the common nature. -/
theorem the_argument_from_the_same_nature_excludes_angelic_vision_to_the_extent_that_the_capacity_belongs_to_the_shared_embodied_mode
    (Person Mode : Type)
    (adam later : Person)
    (naturalMode : Person → Mode)
    (permits : Mode → Prop)
    (canSee intact : Person → Prop)
    (same : naturalMode adam = naturalMode later)
    (criterion : ∀ x, canSee x ↔ permits (naturalMode x))
    (laterLimit : ¬ canSee later)
    (states : intact adam ∧ ¬ intact later)
    : (¬ canSee adam ∧ ¬ canSee later) ∧ adam ≠ later := by
  have no : ¬ canSee adam := by
    intro h
    apply laterLimit
    apply (criterion _).mpr
    rw [← same]
    exact (criterion _).mp h
  exact ⟨⟨no,laterLimit⟩,fun e => states.2 (e ▸ states.1)⟩

/-- ST I. 94.2, co. The two divisions of a state. -/
theorem the_two_embodied_states_share_the_use_of_phantasms_while_integrity_distinguishes_adam_from_the_present_state
    (State : Type)
    (innocence fallen separated : State)
    (embodied unimpeded fromImages : State → Prop)
    (attachment : embodied innocence ∧ embodied fallen ∧ ¬ embodied separated)
    (integrity : unimpeded innocence ∧ ¬ unimpeded fallen)
    (mode : ∀ s, embodied s → fromImages s)
    : (fromImages innocence ∧ fromImages fallen) ∧ innocence ≠ separated ∧ ¬ (∀ s, fromImages s → unimpeded s) := by
  exact ⟨⟨mode _ attachment.1,mode _ attachment.2.1⟩,fun e => attachment.2.2 (e ▸ attachment.1),fun all => integrity.2 (all _ (mode _ attachment.2.1))⟩

/-- ST I. 94.2, co. Object, act, and power. -/
theorem the_ascent_from_an_object_to_an_operation_and_its_power_can_succeed_without_measuring_a_higher_intellect_by_the_human_power
    (Person : Type)
    (adam angel : Person)
    (hasObject knowsAct knowsPower embodied sufficient seesAngel : Person → Prop)
    (angelKnowsSelf reachesDivine : Person → Prop)
    (start : hasObject adam)
    (acts : ∀ x, hasObject x → knowsAct x)
    (powers : ∀ x, knowsAct x → knowsPower x)
    (state : embodied adam)
    (mismatch : ∀ x, embodied x → ¬ sufficient x)
    (requirement : ∀ x, seesAngel x → sufficient x)
    (upper : angelKnowsSelf angel ∧ ¬ reachesDivine angel)
    : (knowsPower adam ∧ ¬ seesAngel adam) ∧ (angelKnowsSelf angel ∧ ¬ reachesDivine angel) ∧ ¬ (∀ x, knowsPower x → seesAngel x) := by
  have p := powers _ (acts _ start)
  have n := knowledge_of_the_soul_is_an_insufficient_measure_for_angelic_essence Person adam seesAngel sufficient embodied state mismatch requirement
  exact ⟨⟨p,n⟩,upper,fun all => n (all _ p)⟩

/-- ST I. 94.2, ad 1 The reply by reference to the answer. -/
theorem the_greater_certainty_gregory_describes_can_distinguish_two_knowers_even_when_neither_has_an_intuition_of_angelic_essence
    (Person : Type)
    (adam later : Person)
    (certainty : Person → Nat)
    (embodied sufficient sees : Person → Prop)
    (state : embodied adam ∧ embodied later)
    (disparity : ∀ x, embodied x → ¬ sufficient x)
    (need : ∀ x, sees x → sufficient x)
    (rank : certainty later < certainty adam)
    : (certainty later < certainty adam ∧ ¬ sees adam) ∧ ¬ sees later ∧ adam ≠ later := by
  have n := knowledge_of_the_soul_is_an_insufficient_measure_for_angelic_essence Person adam sees sufficient embodied state.1 disparity need
  have m := fun h => disparity _ state.2 (need _ h)
  exact ⟨⟨rank,n⟩,m,fun e => (Nat.ne_of_lt rank) (congrArg certainty e.symm)⟩

/-- ST I. 94.2, ad 2 The additional impediment after the fall. -/
theorem lack_of_proportion_to_an_angelic_essence_can_limit_two_embodied_knowers_although_only_one_is_weighed_down_by_the_body
    (Person : Type)
    (adam later : Person)
    (lacksProportion burdened sees : Person → Prop)
    (shared : lacksProportion adam ∧ lacksProportion later)
    (burden : ¬ burdened adam ∧ burdened later)
    (limit : ∀ x, lacksProportion x → ¬ sees x)
    : (¬ sees adam ∧ ¬ sees later) ∧ (∃ x, ¬ sees x ∧ ¬ burdened x) ∧ ¬ (∀ x, ¬ sees x → burdened x) := by
  have n := limit _ shared.1
  exact ⟨⟨n,limit _ shared.2⟩,⟨adam,n,burden.1⟩,fun all => burden.1 (all _ n)⟩

/-- ST I. 94.2, ad 3 The measure of the knower. -/
theorem a_lower_intelligence_can_know_a_higher_object_according_to_its_own_measure_without_equaling_the_objects_mode_in_itself
    (Being : Type)
    (below receiver above : Being)
    (measure : Being → Nat)
    (receivedMode : Being → Being → Nat)
    (rank : measure below < measure receiver ∧ measure receiver < measure above)
    (reception : ∀ x, receivedMode receiver x = measure receiver)
    : (receivedMode receiver above < measure above ∧ measure below < receivedMode receiver below) ∧ ¬ (∀ x, receivedMode receiver x = measure x) := by
  have h : receivedMode receiver above < measure above := by rw [reception]; exact rank.2
  have l : measure below < receivedMode receiver below := by rw [reception]; exact rank.1
  exact ⟨⟨h,l⟩,fun all => (Nat.ne_of_lt h) (all above)⟩

end Aquinas.Prima
