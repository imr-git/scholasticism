import Scholasticism.Lombard.IntentionAndPower
import Scholasticism.Aquinas.MoralIntention

namespace Aquinas.TheFacultyAndTermOfIntention

/-- I–II.12.1 arg. 1, arg. 3, co., ad 1 and ad 3. Reason orders and presents the goal. The will principally moves the other powers toward it. A dependence on prior presentation therefore does not transfer ownership of the elicited act to reason. -/
theorem a_rational_presentation_of_an_end_and_the_act_of_tending_to_it_have_distinct_subjects {End Faculty : Type}
    (will reason source : Faculty)
    (serves : Faculty → Faculty → Prop)
    (principal : Faculty → Prop)
    (presents tends : Faculty → End → Prop)
    (goal : End)
    (powers : ∀ f, f = will ∨ serves f will)
    (primacy : ∀ f g, principal f → ¬ serves f g)
    (intender : principal source)
    (moves : tends source goal)
    (ordered : presents reason goal)
    (faculties : reason ≠ will) :
    source = will ∧ tends will goal ∧ presents reason goal ∧ source ≠ reason := by
  have seat := Aquinas.MoralIntention.intention_belongs_to_directing_will serves principal will source powers primacy intender
  exact ⟨seat,seat ▸ moves,ordered,fun eq => faculties (eq.symm.trans seat)⟩

/-- I–II.12.1 arg. 2 and ad 2. Augustine’s contrast between light within and the darkness of the work permits two outcomes consistent with the same intended end. Knowing that end therefore need not identify the outcome. -/
theorem the_light_of_the_agents_intention_does_not_determine_what_the_work_will_bring_about {Case End Outcome : Type}
    (first second : Case)
    (aim : Case → End)
    (result : Case → Outcome)
    (attribution : End → Outcome)
    (knownAim : aim first = aim second)
    (uncertain : result first ≠ result second) :
    ¬ (attribution (aim first) = result first ∧ attribution (aim second) = result second) := by
  intro h
  exact uncertain (h.1.symm.trans ((congrArg attribution knownAim).trans h.2))

/-- I–II.12.1 s.c. Augustine attributes both acts of joining to volitional attention. The visible body is joined to present sight, and a remembered likeness to the inner gaze. The agent of joining can be the same although the pairs of terms differ. -/
theorem the_wills_attention_can_join_perception_and_memory_to_distinct_objects {Act Faculty Object : Type}
    (sight thought : Act)
    (seen remembered : Object)
    (will : Faculty)
    (attendsTo : Act → Object)
    (director : Act → Faculty)
    (external : attendsTo sight = seen)
    (internal : attendsTo thought = remembered)
    (different : seen ≠ remembered)
    (attention : director sight = will ∧ director thought = will) :
    sight ≠ thought ∧ director sight = director thought ∧ ¬ (∀ x y, director x = director y → attendsTo x = attendsTo y) := by
  have targets : attendsTo sight ≠ attendsTo thought := fun h => different (external.symm.trans (h.trans internal))
  have same := attention.1.trans attention.2.symm
  exact ⟨fun eq => targets (congrArg attendsTo eq),same,fun all => targets (all _ _ same)⟩

/-- I–II.12.1 arg. 4 and ad 4. Absolute willing concerns health in itself. Intention regards it as the end of a route. Fruition adds repose. A mere wish and an intention before treatment reaches its end exhibit the missing implications in the objection’s inventory. -/
theorem health_willed_absolutely_as_a_terminus_and_in_repose_gives_three_descriptions_of_an_end {Act End Means : Type}
    (wish treatment : Act)
    (health : End)
    (wants rests intends : Act → End → Prop)
    (route : Act → Means → End → Prop)
    (medicine : Means)
    (desire : wants wish health)
    (bare : ¬ (∃ m, route wish m health))
    (through : route treatment medicine health)
    (directed : ∀ a g, intends a g ↔ wants a g ∧ (∃ m, route a m g))
    (aim : wants treatment health)
    (unfulfilled : ¬ rests treatment health) :
    (wants wish health ∧ ¬ intends wish health) ∧ (intends treatment health ∧ ¬ rests treatment health) := by
  exact ⟨⟨desire,fun h => bare ((directed _ _).1 h).2⟩,⟨(directed _ _).2 ⟨aim,⟨medicine,through⟩⟩,unfulfilled⟩⟩

/-- I–II.12.2 arg. 2, arg. 3, co., ad 2 and ad 3. In the author’s A–B–C journey both B and C are terms of a movement. Rest terminating the whole belongs to C. This gives an intendable intermediate goal without final fruition in it. -/
theorem the_end_of_one_leg_of_a_journey_need_not_be_a_place_of_final_repose {Goal : Type}
    (a b c : Goal)
    (leg : Goal → Goal → Prop)
    (intendable restsFinally properFruition : Goal → Prop)
    (ab : leg a b)
    (bc : leg b c)
    (endOfLeg : ∀ x y, leg x y → intendable y)
    (distinct : b ≠ c)
    (finalRest : ∀ x, restsFinally x ↔ x = c)
    (enjoyment : ∀ x, properFruition x → restsFinally x) :
    (intendable b ∧ ¬ properFruition b) ∧ (intendable c ∧ restsFinally c) ∧ ¬ (∀ x, intendable x → x = c) := by
  obtain ⟨middle,last,diff⟩ := Aquinas.MoralIntention.intermediate_end_can_be_intended leg intendable a b c ab bc endOfLeg distinct
  exact ⟨⟨middle,fun h => diff ((finalRest _).1 (enjoyment _ h))⟩,⟨last,(finalRest _).2 rfl⟩,fun all => diff (all _ middle)⟩

/-- I–II.12.2 s.c. Apply the inference from Lombard II.38 on Augustine’s account of several acts directed toward beatitude. If intending applied only to the common ultimate object, the distinct proximate intentions could not be distinguished on their objects. -/
theorem a_common_final_happiness_leaves_distinct_proximate_objects_of_intention {Act End : Type}
    (first second : Act)
    (proximate : Act → End)
    (ultimate : End → End)
    (beatitude : End)
    (distinct : proximate first ≠ proximate second)
    (one : ultimate (proximate first) = beatitude)
    (two : ultimate (proximate second) = beatitude) :
    (∃ x y, x ≠ y ∧ ultimate x = ultimate y) ∧ ¬ (∀ a, proximate a = beatitude) := by
  have h := Lombard.distinct_proximate_ends_can_share_one_ultimate_end first second proximate ultimate beatitude distinct one two
  exact ⟨⟨_,_,h.1,h.2⟩,fun all => h.1 ((all _).trans (all _).symm)⟩

/-- I–II.12.2 arg. 1 and ad 1. Prosper’s cry to God admits two readings. God knows the intention, or the intention of prayer is addressed to God. Without an added premise neither reading identifies the immediate object of every intention with God. -/
theorem knowing_every_intention_and_being_addressed_in_prayer_leave_other_immediate_objects_possible {Act Object : Type}
    (god other : Object)
    (prayer journey : Act)
    (objectOf : Act → Object)
    (knows : Object → Act → Prop)
    (prays : Act → Prop)
    (omniscient : ∀ a, knows god a)
    (cry : prays prayer)
    (addressed : ∀ a, prays a → objectOf a = god)
    (travels : objectOf journey = other)
    (different : other ≠ god) :
    (knows god journey ∧ objectOf prayer = god) ∧ ¬ prays journey ∧ ¬ (∀ a, objectOf a = god) := by
  have no : objectOf journey ≠ god := fun h => different (travels.symm.trans h)
  exact ⟨⟨omniscient _,addressed _ cry⟩,fun h => no (addressed _ h),fun all => no (all _)⟩

end Aquinas.TheFacultyAndTermOfIntention
