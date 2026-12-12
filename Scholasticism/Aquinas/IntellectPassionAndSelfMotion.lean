import Scholasticism.Aquinas.WillingTheGoodAndItsMeans
import Scholasticism.Aquinas.MoralMovers

namespace Aquinas.IntellectPassionAndSelfMotion

/-- I–II.9.1 arg. 1 and ad 1. In Augustine’s comment on the psalm, intellect precedes delayed or absent affection. Two occasions can agree on what is presented and disagree on whether the will is exercised. -/
theorem knowledge_of_the_good_can_precede_affection_without_settling_whether_the_will_acts {Good Occasion : Type}
    (idle active : Occasion)
    (objectOf : Occasion → Good)
    (recognized : Good → Prop)
    (elicited : Occasion → Prop)
    (same : objectOf idle = objectOf active)
    (known : recognized (objectOf idle))
    (later : elicited active)
    (notYet : ¬ elicited idle) :
    recognized (objectOf active) ∧ ¬ (∀ s, recognized (objectOf s) → elicited s) ∧ ¬ (∃ byObject : Good → Prop, ∀ s, elicited s ↔ byObject (objectOf s)) := by
  refine ⟨same ▸ known, fun h => notYet (h idle known), ?_⟩
  rintro ⟨byObject, h⟩
  have present := (h active).mp later
  exact notYet ((h idle).mpr (same ▸ present))

/-- I–II.9.1 arg. 2 and ad 2. A pictured form can be present without any estimate of suitability or harm. Merely grasping a truth has the same limitation in comparison with practical understanding. -/
theorem a_picture_and_a_practical_appraisal_supply_different_conditions_for_appetite {Presentation : Type}
    (picture judged : Presentation)
    (hasForm evaluated appetitive : Presentation → Prop)
    (shown : hasForm picture)
    (neutral : ¬ evaluated picture)
    (other : hasForm judged)
    (practical : evaluated judged)
    (rule : ∀ x, appetitive x ↔ hasForm x ∧ evaluated x) :
    ¬ appetitive picture ∧ appetitive judged ∧ ¬ (∀ x, hasForm x → appetitive x) := by
  have no : ¬ appetitive picture := fun h => neutral ((rule _).mp h).2
  exact ⟨no, (rule _).mpr ⟨other, practical⟩, fun all => no (all _ shown)⟩

/-- I–II.9.1 arg. 3, s.c., co. and ad 3. Truth is the intellect’s particular good, and the good presented to will falls within what intellect knows as true. The converse order of movers concerns exercise. -/
theorem mutual_motion_between_intellect_and_will_is_consistent_when_the_respect_is_named {Faculty Good : Type}
    (intellect will : Faculty)
    (object : Good)
    (presents : Faculty → Good → Prop)
    (specifies exercises : Faculty → Faculty → Prop)
    (underUniversal : Faculty → Prop)
    (representation : presents intellect object)
    (form : ∀ f g, presents f g → specifies f will)
    (particular : underUniversal intellect)
    (command : ∀ f, underUniversal f → exercises will f)
    (different : ¬ exercises intellect will) :
    specifies intellect will ∧ exercises will intellect ∧ ¬ (∀ a b, specifies a b → exercises a b) := by
  obtain ⟨spec, exercised⟩ := Aquinas.MoralMovers.intellect_specifies_will presents specifies exercises underUniversal intellect will intellect object representation form particular command
  exact ⟨spec, exercised, fun all => different (all _ _ spec)⟩

/-- I–II.9.2 arg. 1, s.c., co. and ad 1. The condition of the subject affects the relation of suitability to one particular object. A change in this disposition does not require a change in the object or in the rank of the faculty. -/
theorem one_sensible_option_can_win_approval_in_anger_and_lose_it_in_calm {Good State : Type}
    (anger calm : State)
    (option : Good)
    (suitable movesAsObject : State → Good → Prop)
    (disposition : suitable anger option ∧ ¬ suitable calm option)
    (presentation : ∀ s g, movesAsObject s g ↔ suitable s g) :
    anger ≠ calm ∧ movesAsObject anger option ∧ ¬ movesAsObject calm option ∧ ¬ (∃ byItem : Good → Prop, ∀ s g, movesAsObject s g ↔ byItem g) := by
  obtain ⟨yes, no⟩ := Aquinas.MoralMovers.passion_changes_apparent_suitability suitable movesAsObject anger calm option disposition presentation
  refine ⟨fun eq => no (eq ▸ yes), yes, no, ?_⟩
  rintro ⟨byItem, h⟩
  exact no ((h calm option).mpr ((h anger option).mp yes))

/-- I–II.9.2 arg. 2 and ad 2. Universal scope of rational appetite coexists with particular objects of choice. The influence need extend no further than one such deliberation. -/
theorem a_particular_passion_can_influence_a_singular_choice_without_supplying_a_universal_effect {Case : Type}
    (here elsewhere : Case)
    (scope touched chose : Case → Prop)
    (general : ∀ x, scope x)
    (singular : touched here)
    (choice : chose here)
    (elsewhereFree : ¬ touched elsewhere) :
    (scope here ∧ chose here ∧ touched here) ∧ scope elsewhere ∧ here ≠ elsewhere ∧ ¬ (∀ x, scope x → touched x) := by
  exact ⟨⟨general _, choice, singular⟩, general _, fun eq => elsewhereFree (eq ▸ singular), fun h => elsewhereFree (h _ (general _))⟩

/-- I–II.9.2 arg. 3 and ad 3. The political analogy permits resistance, whereas the stronger rule in the objection would make a command sufficient for compliance. James 1 describes the practical effect of desire. -/
theorem political_rule_allows_a_contrary_movement_in_what_is_governed {Occasion : Type}
    (resisted followed : Occasion)
    (commands complies resists influences : Occasion → Prop)
    (both : commands resisted ∧ commands followed)
    (obedient : complies followed)
    (contrary : resists resisted)
    (opposition : ∀ x, resists x → ¬ complies x)
    (pressure : influences resisted) :
    commands resisted ∧ influences resisted ∧ resisted ≠ followed ∧ ¬ (∀ x, commands x → complies x) := by
  have no := opposition _ contrary
  exact ⟨both.1, pressure, fun eq => no (eq ▸ obedient), fun h => no (h _ both.1)⟩

/-- I–II.9.3 arg. 1, s.c., co. and ad 1. The very same faculty can actually seek health and have yet to elicit the choice of a physician. Its desire for health supplies a premise in the move to choosing a means. -/
theorem being_actual_in_the_end_and_potential_with_respect_to_the_means_requires_two_respects {Good : Type}
    (health physician : Good)
    (wills : Good → Prop)
    (deliberated movesToward : Good → Good → Prop)
    (actual : wills health)
    (undetermined : ¬ wills physician)
    (counsel : deliberated health physician)
    (transfer : ∀ e m, wills e → deliberated e m → movesToward e m) :
    health ≠ physician ∧ (∃ e, wills e ∧ movesToward e physician) ∧ ¬ (∀ e m, deliberated e m → wills e → wills m) := by
  have movement := Aquinas.MoralMovers.willed_end_moves_will_to_means wills deliberated movesToward health physician actual counsel transfer
  exact ⟨fun eq => undetermined (eq ▸ actual), movement, fun h => undetermined (h _ _ counsel actual)⟩

/-- I–II.9.3 arg. 2 and ad 2. The will is present even where the volition of an end, through which it moves itself, has yet to be exercised. -/
theorem presence_of_the_faculty_can_be_constant_while_its_act_of_willing_an_end_varies {Occasion : Type}
    (first second : Occasion)
    (present willsEnd movesItself : Occasion → Prop)
    (always : ∀ x, present x)
    (before : ¬ willsEnd first)
    (after : movesItself second)
    (condition : ∀ x, movesItself x → willsEnd x) :
    present first ∧ present second ∧ first ≠ second ∧ ¬ (∀ x, present x → movesItself x) := by
  have no : ¬ movesItself first := fun h => before (condition _ h)
  exact ⟨always _, always _, fun eq => no (eq ▸ after), fun h => no (h first (always first))⟩

/-- I–II.9.3 arg. 3 and ad 3. Indexing the immediate mover by respect allows simultaneous intellectual specification and voluntary exercise. Dropping the respect would force the two sources to coincide. -/
theorem two_immediate_explanations_of_a_choice_can_answer_different_questions {Respect Source : Type}
    (objectCause endCause : Source)
    (specification exercise : Respect)
    (mover : Respect → Source)
    (intellectual : mover specification = objectCause)
    (voluntary : mover exercise = endCause)
    (different : objectCause ≠ endCause) :
    specification ≠ exercise ∧ ¬ (∃ source, ∀ respect, mover respect = source) := by
  refine ⟨fun eq => different (intellectual.symm.trans ((congrArg mover eq).trans voluntary)), ?_⟩
  rintro ⟨s, h⟩
  exact different (intellectual.symm.trans ((h specification).trans ((h exercise).symm.trans voluntary)))

/-- I–II.9.1 co. Direction comes from the art whose end includes the
    other's work. Reuse the pilot and builder from I–II.8.2, and separate
    the pilot's command from the builder's execution of construction. -/
theorem the_pilot_can_direct_a_subordinate_work_that_the_builder_executes
    {Art Work : Type} (pilot builder : Art) (voyage construction : Work)
    (executes commands ordersTo considers : Art → Work → Prop)
    (steers : executes pilot voyage) (commissions : commands pilot construction)
    (builds : executes builder construction) (purpose : ordersTo builder voyage)
    (division : ¬ executes builder voyage) (delegated : ¬ executes pilot construction)
    (practical : ∀ a x, executes a x ∨ commands a x ∨ ordersTo a x → considers a x) :
    pilot ≠ builder ∧ considers pilot construction ∧ considers builder voyage ∧
    (commands pilot construction ∧ executes builder construction) ∧
    ¬ (∀ a x, commands a x → executes a x) := by
  obtain ⟨distinct, _, considersWork, considersEnd, _⟩ :=
    Aquinas.WillingTheGoodAndItsMeans.command_and_execution_distinguish_the_pilot_and_builder_while_both_consider_the_voyage
      pilot builder voyage construction executes commands ordersTo considers steers commissions builds purpose division practical
  exact ⟨distinct, considersWork, considersEnd, ⟨commissions, builds⟩,
    fun all => delegated (all _ _ commissions)⟩

end Aquinas.IntellectPassionAndSelfMotion
