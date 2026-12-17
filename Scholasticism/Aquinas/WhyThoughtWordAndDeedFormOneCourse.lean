import Scholasticism.Lombard.CountingFaultsAndFinalImpenitenceArguments
import Scholasticism.Aquinas.MoralSinSpecies

namespace Aquinas.WhyThoughtWordAndDeedFormOneCourse

/-- I–II.72.7 arg. 1 and ad 1. Aquinas reads Augustine’s three stages within the single degree distinguished by concealment. -/
inductive InteriorStage where | thought | delight | consent
  deriving DecidableEq
inductive Expression where | heart | word | deed
  deriving DecidableEq
inductive Occurrence where
  | interior (stage : InteriorStage)
  | utterance
  | action

def expression : Occurrence → Expression
  | .interior _ => .heart
  | .utterance => .word
  | .action => .deed

theorem three_distinct_interior_stages_can_all_be_hidden :
    (∀ s, expression (.interior s) = .heart) ∧
    (InteriorStage.thought ≠ .delight ∧ InteriorStage.delight ≠ .consent ∧
      InteriorStage.thought ≠ .consent) :=
  ⟨fun _ => rfl, by decide⟩

/-- I–II.72.7, arg. 2 and ad 2. Gregory classifies speech and work together by publicity. Jerome's division by mode can refine the public class. -/
def isPublic : Expression → Bool
  | .heart => false
  | .word | .deed => true

theorem publicity_groups_words_and_works_while_their_modes_remain_distinct :
    isPublic (expression .utterance) = true ∧ isPublic (expression .action) = true ∧
    expression .utterance ≠ expression .action := by decide

/-- I–II.72.7 s.c. and body, with Lombard II.42. When speech and deed express one thought and retain its specifying motive, the completed course takes its moral kind from that motive. Distinct means of expression persist. The application conditions matter because a common efficient cause alone does not fix the chosen object. -/
theorem a_shared_intention_can_specify_an_angry_course_with_distinct_modes_of_expression {Kind Mode Motive OccurrenceType : Type}
    (thought utterance deed : OccurrenceType)
    (intended : OccurrenceType → Motive)
    (kind : Motive → Kind)
    (mode : OccurrenceType → Mode)
    (expresses : OccurrenceType → OccurrenceType → Prop)
    (develops : expresses utterance thought ∧ expresses deed thought)
    (retains : ∀ x t, expresses x t → intended x = intended t)
    (distinct : mode utterance ≠ mode deed) :
    kind (intended thought) = kind (intended deed) ∧ mode utterance ≠ mode deed := by
  obtain ⟨same,different,_⟩ := Lombard.speech_and_deed_proceeding_from_one_intention_can_share_a_motive_while_differing_in_mode thought utterance deed (mode utterance) (mode deed) intended mode expresses develops retains rfl rfl distinct
  have first := (retains _ _ develops.1).symm
  exact ⟨Aquinas.MoralSinSpecies.one_intended_end_can_order_thought_speech_and_deed intended kind thought utterance deed first same,different⟩

/-- I–II.72.7 ad 2. In Jerome’s comparison speech aims principally at declaring the interior thought. A deed can manifest in consequence while its principal aim is fulfillment. -/
theorem manifesting_a_fault_and_carrying_it_out_have_different_immediate_aims {Act Purpose : Type}
    (utterance deed : Act)
    (disclosure fulfillment : Purpose)
    (principalAim : Act → Purpose)
    (manifests : Act → Prop)
    (speech : principalAim utterance = disclosure)
    (work : principalAim deed = fulfillment)
    (different : disclosure ≠ fulfillment)
    (outward : manifests utterance ∧ manifests deed) :
    (manifests utterance ∧ manifests deed) ∧ ¬ (∀ a b, manifests a → manifests b → principalAim a = principalAim b) := by
  exact ⟨outward, fun rule => different (speech.symm.trans ((rule _ _ outward.1 outward.2).trans work))⟩

/-- I–II.72.7 arg. 2 and ad 2. Grant that the act has reached completion before habit or despair follows. The later development is not a necessary condition of the original act having its complete kind. -/
theorem a_later_habit_or_despair_can_follow_a_fault_that_is_already_complete {Moment : Type}
    (first later : Moment)
    (complete established : Moment → Prop)
    (deed : complete first)
    (beforeHabit : ¬ established first)
    (subsequent : established later) :
    (∃ t, established t) ∧ ¬ (∀ t, complete t → established t) := by
  exact ⟨⟨later,subsequent⟩,fun all => beforeHabit (all first deed)⟩

/-- I–II.72.7 arg. 3 and ad 3. A directed course may terminate in the middle. Within one continuous course an earlier stage is a proper prefix. Its presence does not count a second independent course. -/
theorem a_course_stopped_at_utterance_has_an_endpoint_distinct_from_the_complete_course :
    ∃ stopped complete : List Expression,
      stopped = [.heart, .word] ∧ complete = stopped ++ [.deed] ∧
      stopped.getLast? = some .word ∧ complete.getLast? = some .deed ∧ stopped ≠ complete := by
  exact ⟨[.heart,.word],[.heart,.word,.deed],rfl,rfl,rfl,rfl,by decide⟩

end Aquinas.WhyThoughtWordAndDeedFormOneCourse
