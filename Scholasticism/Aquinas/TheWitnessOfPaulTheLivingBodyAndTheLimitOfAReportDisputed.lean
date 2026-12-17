import Scholasticism.Lombard.DegreesOfBeatitudeAndFinalWillArguments
import Scholasticism.Aquinas.TheEndDesiredThePowerOfLoveAndTheThirdHeavenDisputed

namespace Aquinas.TheWitnessOfPaulTheLivingBodyAndTheLimitOfAReportDisputed

inductive TimeOfReport where
 | rapture | testimony
 deriving DecidableEq

def livingAt : Bool → TimeOfReport → Bool
 | bodilyState, .rapture => bodilyState
 | _, .testimony => true

/-- II-II.175.4, arg. 1. The objection compares the object of Paul’s vision to the object seen by the risen saints. Aquinas distinguishes a passing episode lacking the overflow into lower powers from a transformed permanent embodied state. Identity of the object leaves the sensory operations during the two events undetermined. -/
theorem the_object_seen_after_resurrection_and_in_a_passing_rapture_can_be_the_same_while_the_sensory_operations_differ
    {E O : Type}
    (seen : E → O)
    (sensesActive : E → Prop)
    (risen passingVision : E)
    (oneObject : seen risen = seen passingVision)
    (risenLife : sensesActive risen)
    (suspension : ¬ sensesActive passingVision) :
    risen ≠ passingVision ∧ ¬ (∀ a b, seen a = seen b → (sensesActive a ↔ sensesActive b)) := ⟨fun same => suspension (same ▸ risenLife),fun all => suspension ((all _ _ oneObject).1 risenLife)⟩

/-- II-II.175.4, arg. 2. Christ is called a wayfarer though he enjoys vision continuously. Aquinas locates passibility on the side of his body while he assigns habitual glory to his intellect. The earlier comparison concerning his present and expected goods proves that the two descriptions concern different respects. -/
theorem the_wayfarer_description_of_christ_does_not_locate_a_defect_in_his_intellectual_vision
    {G : Type}
    (possessed expected : G → Prop)
    (vision impassibility : G)
    (visionGiven : possessed vision)
    (futureBody : expected impassibility)
    (futureCondition : ∀ g, expected g → ¬ possessed g) :
    vision ≠ impassibility := Aquinas.HopeAndTheStateOfItsBearerDisputed.the_two_respects_in_christ_allow_present_fruition_and_an_expected_bodily_good possessed expected vision impassibility visionGiven futureBody futureCondition

/-- II-II.175.4, arg. 3. The objector appeals to Paul’s ability to remember the rapture afterward and to Aristotle’s treatment of memory. Aquinas distinguishes an intellectual impression left by vision from subsequent recall with images. Exercising memory later does not require simultaneous sensory attention during the original act. -/
theorem later_remembrance_of_what_was_seen_does_not_establish_simultaneous_sensory_attention_during_the_vision
    {T : Type}
    (sees attending remembers : T → Prop)
    (thenTime nowTime : T)
    (intellectual : sees thenTime)
    (withdrawal : ¬ attending thenTime)
    (memory : remembers nowTime ∧ ¬ sees nowTime) :
    thenTime ≠ nowTime ∧ remembers nowTime ∧ ¬ (∀ t, sees t → attending t) := ⟨fun h => memory.2 (h ▸ intellectual),memory.1,fun h => withdrawal (h _ intellectual)⟩

/-- II-II.175.4, s. c.. Augustine requires a kind of dying to ordinary bodily perception, distinguishing an actual departure from the body from withdrawal of the senses. The earlier question about seeing God supplies Moses and Paul as living persons in exceptional vision under the premise that ordinary sensory activity excludes it. Their examples establish the withdrawal in question. -/
theorem augustines_disjunction_about_withdrawal_is_compatible_with_the_living_examples_of_moses_and_paul
    {P : Type}
    (moses paul : P)
    (living sees senses : P → Prop)
    (witnesses : (living moses ∧ sees moses) ∧ (living paul ∧ sees paul))
    (ordinary : ∀ p, senses p → ¬ sees p) :
    (living moses ∧ ¬ senses moses) ∧ (living paul ∧ ¬ senses paul) := Aquinas.Prima.a_rapture_while_living_preserves_the_exclusion_of_vision_in_ordinary_sensory_activity P moses paul living sees senses witnesses ordinary

/-- II-II.175.4, ad 1. The reply assigns the simultaneous use of sense and intellect after resurrection to the overflow from the perfected intellect into the lower powers. Aquinas withholds that overflow during passing rapture. These two states can therefore differ without a difference in the object known. -/
theorem a_shared_object_does_not_entail_the_same_overflow_of_intellectual_vision_into_the_senses
    {E O : Type}
    (seen : E → O)
    (sensesActive : E → Prop)
    (risen passingVision : E)
    (oneObject : seen risen = seen passingVision)
    (risenLife : sensesActive risen)
    (suspension : ¬ sensesActive passingVision) :
    risen ≠ passingVision ∧ ¬ (∀ a b, seen a = seen b → (sensesActive a ↔ sensesActive b)) := the_object_seen_after_resurrection_and_in_a_passing_rapture_can_be_the_same_while_the_sensory_operations_differ seen sensesActive risen passingVision oneObject risenLife suspension

/-- II-II.175.4, ad 2. The qualification about the wayfarer in Hebrews 2 concerns bodily passibility in this reply. Aquinas’s separate premise about the habitual light of glory accounts for the exceptional case. The formal consequence identifies the distinct goods to which the qualifications apply. -/
theorem christs_bodily_passibility_supplies_no_argument_against_his_habitual_intellectual_light
    {G : Type}
    (possessed expected : G → Prop)
    (vision impassibility : G)
    (visionGiven : possessed vision)
    (futureBody : expected impassibility)
    (futureCondition : ∀ g, expected g → ¬ possessed g) :
    vision ≠ impassibility := the_wayfarer_description_of_christ_does_not_locate_a_defect_in_his_intellectual_vision possessed expected vision impassibility visionGiven futureBody futureCondition

/-- II-II.175.4, ad 3. Aquinas’s reply turns on the order of two operations. An impression can remain in the intellect when the vision has ceased, and the knower can later return to images. Paul’s account of the event entails neither continued vision during recall nor simultaneous attention to bodily senses during the original act. -/
theorem recollection_can_use_images_after_an_intellectual_act_has_ceased
    {T : Type}
    (sees attending remembers : T → Prop)
    (thenTime nowTime : T)
    (intellectual : sees thenTime)
    (withdrawal : ¬ attending thenTime)
    (memory : remembers nowTime ∧ ¬ sees nowTime) :
    thenTime ≠ nowTime ∧ remembers nowTime ∧ ¬ (∀ t, sees t → attending t) := later_remembrance_of_what_was_seen_does_not_establish_simultaneous_sensory_attention_during_the_vision sees attending remembers thenTime nowTime intellectual withdrawal memory

/-- II-II.175.5, arg. 1. Second Corinthians 5 describes walking by faith while absent from the Lord. The objection uses this description of the ordinary condition to exclude the possibility of sight in any act of someone still living. The exceptional act gives the logical difference between a state and the acts usually characteristic of it. -/
theorem being_on_the_way_as_a_standing_condition_is_compatible_with_a_particular_act_of_sight
    {T : Type}
    (onWay sees ordinaryFaithAct : T → Prop)
    (rapture : T)
    (condition : onWay rapture)
    (vision : sees rapture)
    (incompatibility : ∀ t, sees t → ¬ ordinaryFaithAct t) :
    onWay rapture ∧ ¬ ordinaryFaithAct rapture ∧ ¬ (∀ t, onWay t → ordinaryFaithAct t) := by
  have excluded := incompatibility _ vision
  exact ⟨condition,excluded,fun h => excluded (h _ condition)⟩

/-- II-II.175.5, arg. 2. The objector treats a sensory faculty’s reliance on an embodied soul as setting a limit on every operation, including what divine power can give. Aquinas accepts a natural limit and makes divine agency an additional premise. The argument tests the proposed universal limit without concluding that the substance itself has changed. -/
theorem the_ordinary_reach_of_a_power_cannot_by_itself_exclude_a_received_elevation_beyond_it
    {E : Type}
    (native given extraordinary : E → Prop)
    (actOfKnowing : E)
    (grant : given actOfKnowing)
    (beyond : extraordinary actOfKnowing)
    (limit : ∀ e, native e → ¬ extraordinary e) :
    ∃ e, given e ∧ ¬ native e := Aquinas.RaptureAndKnowledge.an_external_elevation_can_exceed_the_subjects_natural_mode given extraordinary native actOfKnowing grant beyond limit

/-- II-II.175.5, arg. 3. The objector ranks vegetative powers as more material and concludes that their bodily operations must cease before sensory operations do. Aquinas compares their relation to attention: vital functions proceed naturally while present attention can be withdrawn. A living case with suspended senses suffices to refute the proposed necessity. -/
theorem withdrawal_of_deliberate_attention_and_continuing_bodily_life_can_belong_to_one_state
    {E : Type}
    (suspended informs dead naturalLife : E → Prop)
    (livingCase : E)
    (attention : suspended livingCase)
    (union : informs livingCase)
    (loss : ∀ e, dead e → ¬ informs e)
    (living : ∀ e, informs e → naturalLife e) :
    naturalLife livingCase ∧ ¬ (∀ e, suspended e → dead e) := ⟨living _ union,Aquinas.RaptureAndKnowledge.suspension_of_sensory_operation_need_not_mean_cessation_of_bodily_life suspended informs dead livingCase attention union loss⟩

/-- II-II.175.5, s. c.. The counter appeals to Augustine’s willingness to allow such a grant to some saints with no corpse left for burial. A possible living case is enough to deny that death was necessary. No conclusion about exactly what happened to Paul follows without stronger evidence. -/
theorem augustines_letter_to_paulina_allows_a_living_case_and_so_denies_the_necessity_of_death_for_vision
    {E : Type}
    (vision dead possible : E → Prop)
    (livingCase : E)
    (augustine : possible livingCase ∧ vision livingCase ∧ ¬ dead livingCase) :
    ¬ (∀ e, possible e → vision e → dead e) := fun h => augustine.2.2 (h _ augustine.1 augustine.2.1)

/-- II-II.175.5, ad 1. The reply distinguishes being a wayfarer by state from walking by faith in the very act being considered. This preserves the ordinary interpretation of Paul’s words without using it as an exhaustive description of every exceptional episode. -/
theorem paul_can_be_absent_by_state_while_his_present_act_is_vision
    {T : Type}
    (onWay sees ordinaryFaithAct : T → Prop)
    (rapture : T)
    (condition : onWay rapture)
    (vision : sees rapture)
    (incompatibility : ∀ t, sees t → ¬ ordinaryFaithAct t) :
    onWay rapture ∧ ¬ ordinaryFaithAct rapture ∧ ¬ (∀ t, onWay t → ordinaryFaithAct t) := being_on_the_way_as_a_standing_condition_is_compatible_with_a_particular_act_of_sight onWay sees ordinaryFaithAct rapture condition vision incompatibility

/-- II-II.175.5, ad 2. Aquinas distinguishes a power operating through its own resources from the same power elevated by divine agency. His analogy about natural place illustrates changing the mode of operation. The proof uses the stipulated exceptional operation and the natural limit separately. -/
theorem what_an_embodied_faculty_cannot_do_naturally_does_not_exhaust_what_it_can_receive
    {E : Type}
    (native given extraordinary : E → Prop)
    (actOfKnowing : E)
    (grant : given actOfKnowing)
    (beyond : extraordinary actOfKnowing)
    (limit : ∀ e, native e → ¬ extraordinary e) :
    ∃ e, given e ∧ ¬ native e := the_ordinary_reach_of_a_power_cannot_by_itself_exclude_a_received_elevation_beyond_it native given extraordinary actOfKnowing grant beyond limit

/-- II-II.175.5, ad 3. Aquinas denies the ranking inference because vegetative activity does not use the soul’s attention in the way sensory activity does. The continued animation of a body with sensory withdrawal establishes the precise possibility he needs. -/
theorem the_operation_of_nutritive_life_need_not_compete_for_the_attention_given_to_intellectual_vision
    {E : Type}
    (suspended informs dead naturalLife : E → Prop)
    (livingCase : E)
    (attention : suspended livingCase)
    (union : informs livingCase)
    (loss : ∀ e, dead e → ¬ informs e)
    (living : ∀ e, informs e → naturalLife e) :
    naturalLife livingCase ∧ ¬ (∀ e, suspended e → dead e) := withdrawal_of_deliberate_attention_and_continuing_bodily_life_can_belong_to_one_state suspended informs dead naturalLife livingCase attention union loss living

/-- II-II.175.6, arg. 1. The objector reads the present identification of a man as telling us his bodily state during the rapture. Aquinas points out that Paul identifies the man at the time of reporting. In a two-history example his being alive at the report is held fixed and his bodily state in the episode differs. No inference based on the later observation recovers the earlier state. -/
theorem being_able_to_name_a_person_now_does_not_determine_the_persons_bodily_state_fourteen_years_earlier
:
    (∀ state, livingAt state .testimony = true) ∧
      ¬ Aquinas.SignsAndForeknowledge.determinedBy
        (fun state => livingAt state .testimony) (fun state => livingAt state .rapture) := by
  refine ⟨fun _ => rfl, ?_⟩
  exact Aquinas.SignsAndForeknowledge.one_unchanged_observation_cannot_determine_two_opposite_futures
    (fun state => livingAt state .testimony) (fun state => livingAt state .rapture)
    true false rfl (by decide)

/-- II-II.175.6, arg. 2. The objection assumes that knowing the third heaven settles how Paul reached it. Aquinas replies that knowing an incorporeal object is compatible with the intellect of a soul still informing the body. A constant report of a known object cannot distinguish the possibilities of separation and union. -/
theorem knowing_the_object_of_a_vision_does_not_supply_an_infallible_test_for_the_souls_union_with_the_body
:
    ¬ Aquinas.SignsAndForeknowledge.determinedBy (fun _ : Bool => true) id :=
  Aquinas.RaptureAndKnowledge.the_same_report_of_rapture_can_leave_the_bodily_state_undetermined

/-- II-II.175.6, arg. 3. Augustine likens the object seen by Paul to what the blessed see. Equal access to that one object gives no general transfer of knowledge of further facts. The difference of what is known about the bodily state identifies precisely where the proposed inference fails. -/
theorem seeing_the_same_object_as_the_blessed_does_not_impart_every_further_fact_available_in_the_fulfilled_mode
    {P C : Type}
    (knows : P → C → Prop)
    (blessed paul : P)
    (commonObject bodilyState : C)
    (vision : knows paul commonObject ∧ knows blessed commonObject)
    (limitation : ¬ knows paul bodilyState)
    (fulfilled : knows blessed bodilyState) :
    commonObject ≠ bodilyState ∧ ¬ (∀ c, knows blessed c → knows paul c) := ⟨fun h => limitation (h ▸ vision.1),fun general => limitation (general _ fulfilled)⟩

/-- II-II.175.6, s. c.. Second Corinthians 12:2–3 distinguishes what Paul knows from what he says God knows. The same report that he was caught up can be admitted in two histories whose bodily facts differ. This proof addresses what Paul’s testimony alone determines. -/
theorem pauls_explicit_distinction_between_his_report_and_his_ignorance_is_consistent_in_two_bodily_histories
:
    ¬ Aquinas.SignsAndForeknowledge.determinedBy (fun _ : Bool => true) id :=
  knowing_the_object_of_a_vision_does_not_supply_an_infallible_test_for_the_souls_union_with_the_body

/-- II-II.175.6, ad 1. Aquinas allows synecdoche or reference to the man as known fourteen years later. The latter reading can be tested directly. Knowing he is alive now gives the same evidence whichever bodily state held at the earlier time. Aquinas calls later determinations conjectural. -/
theorem the_present_tense_of_i_know_a_man_cannot_by_itself_settle_the_past_union_of_soul_and_body
:
    ¬ Aquinas.SignsAndForeknowledge.determinedBy
      (fun state => livingAt state .testimony) (fun state => livingAt state .rapture) :=
  being_able_to_name_a_person_now_does_not_determine_the_persons_bodily_state_fourteen_years_earlier.2

/-- II-II.175.6, ad 2. The reply distinguishes what was known intellectually from the body’s actual condition. In the information model an unchanging report remains compatible with both possibilities. Perception by bodily sense is not a premise for knowing the incorporeal object. -/
theorem an_incorporeal_object_known_in_the_third_heaven_can_leave_the_question_of_bodily_separation_open
:
    ¬ Aquinas.SignsAndForeknowledge.determinedBy (fun _ : Bool => true) id :=
  knowing_the_object_of_a_vision_does_not_supply_an_infallible_test_for_the_souls_union_with_the_body

/-- II-II.175.6, ad 3. Aquinas quotes Augustine, Literal Meaning of Genesis XII.36.69, on what Paul lacked beside angelic knowledge. Lombard IV.49 c.4 quotes XII.35.68, which proposes an unfulfilled aptitude to animate a body as one possible explanation of a limit on attention. Under that proposed explanation for the separated state, and the distinct evidence about Paul, both the embodied comparison and the limit on what follows from sharing the object are derivable. -/
theorem augustines_limit_on_unembodied_attention_and_pauls_ignorance_distinguish_modes_of_vision_with_a_common_object
    {S P C : Type}
    (separated reunited : S)
    (unsettled limited : S → Prop)
    (knows : P → C → Prop)
    (blessed paul : P)
    (object bodilyState : C)
    (aptitude : unsettled separated)
    (possibleExplanation : ∀ s, unsettled s → limited s)
    (completeState : ¬ limited reunited)
    (sight : knows paul object ∧ knows blessed object)
    (ignorance : ¬ knows paul bodilyState)
    (fulfilled : knows blessed bodilyState) :
    ((limited separated ∧ ¬ limited reunited) ∧ separated ≠ reunited) ∧ (object ≠ bodilyState ∧ ¬ (∀ c, knows blessed c → knows paul c)) := ⟨Lombard.the_natural_desire_to_animate_ones_body_is_a_proposed_explanation_of_a_limit_on_unembodied_contemplation separated reunited unsettled limited aptitude possibleExplanation completeState,seeing_the_same_object_as_the_blessed_does_not_impart_every_further_fact_available_in_the_fulfilled_mode knows blessed paul object bodilyState sight ignorance fulfilled⟩

end Aquinas.TheWitnessOfPaulTheLivingBodyAndTheLimitOfAReportDisputed
