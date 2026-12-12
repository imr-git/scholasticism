import Scholasticism.Lombard.DegreesOfBeatitudeAndFinalWillArguments
import Scholasticism.Aquinas.ConsultationPraiseAndTheKnowledgeOfTheAddressee

namespace Aquinas.Prima

/-- ST I. 107.4, arg. 1 The place of the angel’s operation. -/
theorem the_damascenes_assignment_of_an_angel_to_one_station_does_not_locate_every_recipient_of_its_message_at_that_station
    (Place : Type)
    (station far : Place)
    (occurs perceived : Place → Prop)
    (separation : station ≠ far)
    (whereAt : ∀ p, occurs p ↔ p = station)
    (recipient : perceived far)
    : occurs station ∧ ¬ occurs far ∧ ¬ (∀ p, perceived p → occurs p) := by
  have n : ¬ occurs far := fun h => separation ((whereAt _).mp h).symm
  exact ⟨(whereAt _).mpr rfl,n,fun all => n (all _ recipient)⟩

/-- ST I. 107.4, arg. 2 The cry of the seraphim. -/
theorem isaiahs_description_of_two_seraphim_calling_does_not_measure_the_distance_between_them
    (Event : Type)
    (farCall praise : Event)
    (remote cry : Event → Prop)
    (distant : remote farCall ∧ cry farCall)
    (present : ¬ remote praise ∧ cry praise)
    : (∃ e, remote e ∧ cry e) ∧ ¬ (∀ e, cry e → remote e) := by
  exact ⟨⟨farCall,distant⟩,fun all => present.1 (all _ present.2)⟩

/-- ST I. 107.4, s. c. Two kinds of access in Luke 16. -/
theorem the_chasm_which_prevents_crossing_in_luke_does_not_prevent_the_rich_man_and_abraham_from_addressing_each_other
    (Person : Type)
    (richMan abraham : Person)
    (crosses addresses : Person → Person → Prop)
    (separated : ¬ crosses richMan abraham ∧ ¬ crosses abraham richMan)
    (exchange : addresses richMan abraham ∧ addresses abraham richMan)
    : (addresses richMan abraham ∧ ¬ crosses richMan abraham) ∧ (addresses abraham richMan ∧ ¬ crosses abraham richMan) ∧ ¬ (∀ p q, addresses p q → crosses p q) := by
  exact ⟨⟨exchange.1,separated.1⟩,⟨exchange.2,separated.2⟩,fun all => separated.1 (all _ _ exchange.1)⟩

/-- ST I. 107.4, s. c. Can the rich man’s tongue settle the medium?. -/
theorem the_conversation_in_luke_and_the_distinct_fates_of_lazarus_and_the_rich_man_need_no_inference_to_a_bodily_vocal_organ
    (Subject Person : Type)
    (dreamer : Subject)
    (richMan lazarus abraham : Person)
    (walking likeness isBody : Subject → Prop)
    (inPain rests : Person → Prop)
    (talks : Person → Person → Prop)
    (dream : walking dreamer)
    (portrayed : ∀ s, walking s → likeness s)
    (incorporeal : ¬ isBody dreamer)
    (distress : inPain richMan)
    (repose : rests lazarus)
    (words : talks richMan abraham)
    : (talks richMan abraham ∧ inPain richMan ∧ rests lazarus) ∧ ¬ (∀ s, likeness s → isBody s) := by
  have h := Lombard.the_certain_contrast_of_the_rich_man_and_lazarus_does_not_settle_the_corporeal_interpretation_of_the_images dreamer richMan lazarus walking likeness isBody inPain rests dream portrayed incorporeal distress repose
  exact ⟨⟨words,h.1⟩,h.2⟩

/-- ST I. 107.4, co. What makes distance an obstacle?. -/
theorem the_absence_of_a_spatial_medium_leaves_no_distance_that_can_block_angelic_speech_by_interruption_of_that_medium
    (Act Distance : Type)
    (speech : Act)
    (purelyIntellectual needsMedium limited : Act → Prop)
    (blocked : Act → Distance → Prop)
    (act : purelyIntellectual speech)
    (abstraction : ∀ a, purelyIntellectual a → ¬ needsMedium a)
    (spatial : ∀ a, limited a → needsMedium a)
    (failure : ∀ a d, blocked a d → limited a)
    : ¬ limited speech ∧ (∀ d, ¬ blocked speech d) := by
  have n := intellectual_speech_has_no_spatial_medium_to_be_blocked Act speech needsMedium limited purelyIntellectual act abstraction spatial
  exact ⟨n,fun d h => n (failure _ d h)⟩

/-- ST I. 107.4, ad 1 A locally present speaker and a distant hearer. -/
theorem a_thought_present_in_its_speaker_can_be_perceived_by_one_to_whom_it_is_directed_at_another_place
    (Angel Place : Type)
    (speaker hearer : Angel)
    (location : Angel → Place)
    (beholds directed understands : Angel → Angel → Prop)
    (apart : location speaker ≠ location hearer)
    (sees : beholds hearer speaker)
    (intended : directed speaker hearer)
    (receives : ∀ a b, beholds b a → directed a b → understands b a)
    : understands hearer speaker ∧ speaker ≠ hearer ∧ ¬ (∀ a b, understands b a → location a = location b) := by
  have h := receives _ _ sees intended
  exact ⟨h,fun e => apart (congrArg location e),fun all => apart (all _ _ h)⟩

/-- ST I. 107.4, ad 2 The cry heard without a change of distance. -/
theorem gregorys_measure_of_a_cry_by_desire_can_distinguish_two_cries_at_one_distance
    (Event : Type)
    (quieter stronger : Event)
    (distance longing cry : Event → Nat)
    (same : distance quieter = distance stronger)
    (desire : longing quieter < longing stronger)
    (expression : ∀ a b, longing a < longing b → cry a < cry b)
    : cry quieter < cry stronger ∧ ¬ (∀ a b, distance a = distance b → cry a = cry b) := by
  have h := expression _ _ desire
  exact ⟨h,fun all => Nat.ne_of_lt h (all _ _ same)⟩

end Aquinas.Prima
