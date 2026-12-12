import Scholasticism.Lombard.PerseveranceAndDivineLoveArguments
import Scholasticism.Aquinas.ADeedThatHasCeasedAndTheRangeOfAvoidability

namespace Aquinas.ContinuingAidAndPerseveranceToTheEnd

/-- I-II.109.9, arg. 1. The objection disjoins futility and imperfection on the assumption that usefulness and perfection together imply independence. -/
theorem the_charge_of_a_wasted_gift_presupposes_that_the_gift_was_meant_to_work_independently
    {G : Type}
    (gift : G)
    (useful perfect independent : G → Prop)
    (reliance : ¬ independent gift)
    (criterion : ∀ g, useful g → perfect g → independent g) :
    ¬ (useful gift ∧ perfect gift) := fun h => reliance (criterion gift h.1 h.2)

/-- I-II.109.9, ad 1. The future state supplies a counterexample to the inference from continuing dependence to imperfect grace. -/
theorem perfect_grace_in_glory_still_depends_on_conservation_and_so_refutes_the_proposed_criterion_of_perfection
    {S : Type}
    (glory : S)
    (perfect receivesGood conserved : S → Prop)
    (consummation : perfect glory ∧ receivesGood glory)
    (preservation : ∀ s, receivesGood s → conserved s) :
    (perfect glory ∧ conserved glory) ∧ ¬ (∀ s, conserved s → ¬ perfect s) := by
  have c := preservation glory consummation.2
  exact ⟨⟨consummation.1,c⟩,fun all => all glory c consummation.1⟩

/-- I-II.109.9, arg. 2. First Corinthians 3 supplies the indwelling Spirit. Concluding that his previously given habit excludes further help requires identifying all his work with producing that habit. -/
theorem the_sufficiency_of_the_indwelling_spirit_locates_the_agent_without_limiting_his_operations_to_a_single_effect
    {P : Type}
    (disciple : P)
    (indwelling sufficient furtherAction : P → Prop)
    (temple : indwelling disciple)
    (power : ∀ p, indwelling p → sufficient p)
    (restriction : ∀ p, sufficient p → ¬ furtherAction p) :
    sufficient disciple ∧ ¬ furtherAction disciple := by
  have s := power disciple temple
  exact ⟨s,restriction disciple s⟩

/-- I-II.109.9, ad 2. The argument distinguishes an abiding effect and a present action of the same agent. Aquinas attributes the motion and protection to the three divine persons together. -/
theorem the_same_spirit_can_give_a_habit_and_also_move_and_protect_the_one_in_whom_he_dwells
    {P E : Type}
    (disciple : P)
    (habit motion : E)
    (worksIn : E → P → Prop)
    (habitual : E → Prop)
    (gift : worksIn habit disciple ∧ habitual habit)
    (action : worksIn motion disciple ∧ ¬ habitual motion) :
    habit ≠ motion ∧ ¬ (∀ e, worksIn e disciple → habitual e) := ⟨fun eq => action.2 (eq ▸ gift.2),fun all => action.2 (all motion action.1)⟩

/-- I-II.109.9, arg. 3. The regress argument treats every additional help as another habit in need of a successor. That universal iteration is the disputed premise. -/
theorem repeating_the_same_demand_for_a_further_habit_excludes_any_last_sufficient_habit
    {H : Type}
    (nextHelp : H → H)
    (sufficientAsLast : H → Prop)
    (requiredAfter : H → H → Prop)
    (iterate : ∀ h, requiredAfter (nextHelp h) h)
    (last : ∀ h j, sufficientAsLast h → ¬ requiredAfter j h) :
    ¬ (∃ h, sufficientAsLast h) := fun ⟨h,s⟩ => last h (nextHelp h) s (iterate h)

/-- I-II.109.9, ad 3. Aquinas grants the conclusion only about another habitual grace. One actual help outside that class refutes the wider reading. -/
theorem exclusion_of_a_further_infused_habit_is_compatible_with_a_distinct_help_in_act
    {H : Type}
    (presentMotion : H)
    (furtherHabit requiredNow : H → Prop)
    (distinct : ¬ furtherHabit presentMotion)
    (motion : requiredNow presentMotion)
    (regress : ∀ h, furtherHabit h → ¬ requiredNow h) :
    (∀ h, furtherHabit h → ¬ requiredNow h) ∧ (∃ h, requiredNow h ∧ ¬ furtherHabit h) ∧ ¬ (∀ h, ¬ requiredNow h) := ⟨regress,⟨presentMotion,motion,distinct⟩,fun all => all presentMotion motion⟩

/-- I-II.109.9, s. c.. Augustine distinguishes a faculty already restored from the illumination under which it operates. Romans 3 specifies justification as given by grace. -/
theorem a_sound_eye_needs_light_in_order_to_see_just_as_the_justified_person_needs_illumination_to_act_rightly
    {P : Type}
    (disciple : P)
    (justified seesRightly assisted : P → Prop)
    (state : justified disciple)
    (light : ∀ p, seesRightly p → assisted p) :
    justified disciple ∧ ¬ (seesRightly disciple ∧ ¬ assisted disciple) := ⟨state,fun h => h.2 (light disciple h.1)⟩

/-- I-II.109.9, co.. The argument from creaturely motion holds universally. The separate argument from uncertainty about one’s good in Wisdom 9 and Romans 8 bears on a renewed person’s need for direction. -/
theorem uncertain_discernment_and_the_motion_of_a_created_agent_give_two_reasons_for_present_help
    {P : Type}
    (disciple : P)
    (inGrace uncertain needsDirection acts moved : P → Prop)
    (grace : inGrace disciple)
    (limitation : uncertain disciple)
    (direction : ∀ p, uncertain p → needsDirection p)
    (acting : acts disciple)
    (creature : ∀ p, acts p → moved p) :
    (inGrace disciple ∧ needsDirection disciple) ∧ moved disciple := ⟨Aquinas.MoralNeedForGrace.habitual_grace_does_not_remove_the_need_for_present_guidance inGrace uncertain needsDirection disciple grace limitation direction,creature disciple acting⟩

/-- I-II.109.10, arg. 1. Aristotle’s comparison of endurance with continence is about a disposition to resist a kind of pressure. The objection transfers a claim about possessing a habit to perseverance. -/
theorem a_lesser_steady_disposition_can_accompany_virtue_without_proving_lifelong_continuation
    {P : Type}
    (disciple : P)
    (justified virtues steady : P → Prop)
    (state : justified disciple)
    (infusion : ∀ p, justified p → virtues p)
    (lesser : ∀ p, virtues p → steady p) :
    virtues disciple ∧ steady disciple := by
  have v := infusion disciple state
  exact ⟨v,lesser disciple v⟩

/-- I-II.109.10, arg. 2. The universal premise quantifies over virtues and the middle term identifies perseverance as one of those virtues. -/
theorem the_joint_infusion_argument_applies_to_perseverance_under_the_description_of_a_virtue
    {P V : Type}
    (disciple : P)
    (perseverance : V)
    (justified : P → Prop)
    (virtue : V → Prop)
    (possesses : P → V → Prop)
    (state : justified disciple)
    (joint : ∀ p v, justified p → virtue v → possesses p v)
    (classifies : virtue perseverance) :
    possesses disciple perseverance := joint disciple perseverance state classifies

/-- I-II.109.10, ad 1. The first and second objections concern the first and second senses of perseverance respectively. A lapse refutes the stronger inference about the entire life. -/
theorem the_two_objections_reach_steadfastness_under_sadness_and_the_intention_to_persist_while_leaving_actual_final_continuation_open
    {P : Type}
    (disciple : P)
    (grace steadfast intends finishes : P → Prop)
    (present : grace disciple)
    (dispositions : ∀ p, grace p → steadfast p ∧ intends p)
    (lapse : ¬ finishes disciple) :
    (steadfast disciple ∧ intends disciple) ∧ ¬ (∀ p, steadfast p ∧ intends p → finishes p) := by
  have both := dispositions disciple present
  exact ⟨both,fun all => lapse (all disciple both)⟩

/-- I-II.109.10, arg. 3. Romans 5 supplies the comparison of gift and fault. The objection infers restored ability from Adam’s ability, then treats that as sufficient for what the article asks. -/
theorem a_greater_restorative_gift_can_restore_the_ability_to_persevere_without_making_ability_equivalent_to_its_exercise
    {P : Type}
    (adam disciple : P)
    (able actuallyPersists : P → Prop)
    (first : able adam)
    (restoration : able adam → able disciple)
    (bridge : ∀ p, able p → actuallyPersists p) :
    able disciple ∧ actuallyPersists disciple := by
  have a := restoration first
  exact ⟨a,bridge disciple a⟩

/-- I-II.109.10, ad 3. Augustine’s two kinds of aid distinguish a necessary enabling condition from a gift by which the actual continuation follows. Aquinas applies the latter to many recipients of Christ’s gift. -/
theorem the_witness_of_adam_separates_help_giving_capacity_from_help_that_brings_perseverance_to_completion
    {P : Type}
    (adam recipient : P)
    (enabling effective persists : P → Prop)
    (first : enabling adam ∧ ¬ persists adam)
    (restored : enabling recipient ∧ effective recipient)
    (efficacy : ∀ p, effective p → persists p) :
    (enabling adam ∧ ¬ effective adam) ∧ (enabling recipient ∧ persists recipient) ∧ ¬ (∀ p, enabling p → persists p) := ⟨⟨first.1,fun h => first.2 (efficacy adam h)⟩,⟨restored.1,efficacy recipient restored.2⟩,fun all => first.2 (all adam first.1)⟩

/-- I-II.109.10, s. c.. Cyprian reads the first petition about the Name as asking that sanctification received in baptism abide in the petitioners. Augustine adds that earnest petition presupposes the requested gift can be given. -/
theorem the_baptized_can_sincerely_ask_for_preservation_of_the_holiness_they_have_already_received
    {P : Type}
    (disciple : P)
    (baptized holy asksPreservation canReceivePreservation : P → Prop)
    (washing : baptized disciple)
    (initial : ∀ p, baptized p → holy p)
    (petition : ∀ p, baptized p → asksPreservation p)
    (sincerity : ∀ p, asksPreservation p → canReceivePreservation p) :
    (holy disciple ∧ asksPreservation disciple) ∧ canReceivePreservation disciple := by
  have ask := petition disciple washing
  exact ⟨⟨initial disciple washing,ask⟩,sincerity disciple ask⟩

/-- I-II.109.10, co.. Lombard III.31 c.1 supplies the lapse witness. The distinction among steadiness of mind, purpose and the entire course is Aquinas’s own division. -/
theorem a_witness_of_present_charity_can_have_both_dispositions_to_persevere_without_having_completed_the_course
    {P : Type}
    (disciple : P)
    (justNow charity steadfast intends persists finalGood : P → Prop)
    (entry : justNow disciple)
    (love : ∀ p, justNow p → charity p)
    (later : ¬ finalGood disciple)
    (completion : ∀ p, persists p → finalGood p)
    (infusion : ∀ p, justNow p → steadfast p ∧ intends p) :
    (charity disciple ∧ steadfast disciple ∧ intends disciple) ∧ ¬ (∀ p, charity p → persists p) ∧ ¬ persists disciple := by
  have witness := Lombard.being_good_for_a_time_does_not_entail_final_perseverance disciple justNow charity persists finalGood entry love later completion
  exact ⟨⟨witness.1,infusion disciple entry⟩,witness.2,fun h => later (completion disciple h)⟩

end Aquinas.ContinuingAidAndPerseveranceToTheEnd
