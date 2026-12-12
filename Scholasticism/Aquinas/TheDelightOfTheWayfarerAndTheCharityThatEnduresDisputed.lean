import Scholasticism.Lombard.PerseveranceAndDivineLoveArguments
import Scholasticism.Aquinas.TheEffectsTheMirrorAndTheMovementsOfContemplationDisputed

namespace Aquinas.TheDelightOfTheWayfarerAndTheCharityThatEnduresDisputed

/-- II-II.180.7, arg. 1. The objection locates delight in appetite and contemplation in intellect. This assigns two faculties but does not exclude a sequence between their operations. The earlier analysis of love as motive allows the knower to delight in the truth sought and attained. -/
theorem the_intellectual_character_of_vision_does_not_exclude_delight_in_the_beloved_which_it_reaches
    {P T : Type}
    (loves studies enjoys : P → T → Prop)
    (person : P)
    (truth : T)
    (charity : loves person truth)
    (motion : ∀ p t, loves p t → studies p t)
    (attainment : ∀ p t, loves p t → studies p t → enjoys p t) :
    studies person truth ∧ enjoys person truth := Aquinas.TheLoveThatMovesStudyAndTheManyActsOfOneInquiryDisputed.gregorys_rachel_can_represent_an_intellectual_vision_prompted_by_love loves studies enjoys person truth charity motion attainment

/-- II-II.180.7, ad 1. The reply describes an affective beginning and end with intellectual vision between them. Gregory further says that sight intensifies love. The formal consequence concerns the delight which follows, leaving intensification to the additional premise in Gregory. -/
theorem gregorys_order_from_love_to_vision_and_delight_passes_between_distinct_powers
    {P T : Type}
    (loves studies enjoys : P → T → Prop)
    (person : P)
    (truth : T)
    (charity : loves person truth)
    (motion : ∀ p t, loves p t → studies p t)
    (attainment : ∀ p t, loves p t → studies p t → enjoys p t) :
    studies person truth ∧ enjoys person truth := the_intellectual_character_of_vision_does_not_exclude_delight_in_the_beloved_which_it_reaches loves studies enjoys person truth charity motion attainment

/-- II-II.180.7, arg. 2. Gregory describes struggling to remain in contemplation. Aquinas locates resistance in limited intellect or bodily distraction and delight in the truth pursued. The inference from aversion to the obstacle to aversion to the goal confuses two objects. -/
theorem the_obstacle_against_which_a_person_struggles_can_differ_from_the_object_for_which_the_person_struggles
    {O : Type}
    (resists loves enjoys : O → Prop)
    (burden truth : O)
    (obstacle : resists burden ∧ ¬ loves burden)
    (beloved : loves truth)
    (fruition : ∀ item, loves item → enjoys item) :
    burden ≠ truth ∧ enjoys truth := ⟨fun h => obstacle.2 (h ▸ beloved),fruition _ beloved⟩

/-- II-II.180.7, ad 2. Aquinas cites Augustine’s Confessions VIII on how overcoming difficulty can intensify joy. The proof distinguishes the distressing obstacle from the attained good and therefore retains a reason for joy even where the path involved effort. -/
theorem opposition_to_a_difficulty_does_not_entail_opposition_to_the_truth_attained_through_it
    {O : Type}
    (resists loves enjoys : O → Prop)
    (burden truth : O)
    (obstacle : resists burden ∧ ¬ loves burden)
    (beloved : loves truth)
    (fruition : ∀ item, loves item → enjoys item) :
    burden ≠ truth ∧ enjoys truth := the_obstacle_against_which_a_person_struggles_can_differ_from_the_object_for_which_the_person_struggles resists loves enjoys burden truth obstacle beloved fruition

/-- II-II.180.7, arg. 3. First Corinthians 13 calls present knowledge partial. Aquinas distinguishes perfection without qualification from an actually attained participation sufficient for some pleasure. One can lack exhaustive sight and delight in the truth genuinely known. -/
theorem an_imperfect_present_knowledge_can_still_be_pleasant_in_the_measure_of_what_is_attained
    {E : Type}
    (partialAttainment delightful complete : E → Prop)
    (glimpse : E)
    (present : partialAttainment glimpse ∧ ¬ complete glimpse)
    (good : ∀ e, partialAttainment e → delightful e) :
    delightful glimpse ∧ ¬ (∀ e, delightful e → complete e) := ⟨good _ present.1,fun h => present.2 (h _ (good _ present.1))⟩

/-- II-II.180.7, ad 3. The reply compares present and final contemplation, and cites Aristotle on the value of even a little knowledge of noble objects. The proof shows why the imperfection of a present act does not suffice to rule out delight. -/
theorem a_limited_grasp_of_a_loved_truth_can_give_pleasure_before_the_fullness_of_vision
    {E : Type}
    (partialAttainment delightful complete : E → Prop)
    (glimpse : E)
    (present : partialAttainment glimpse ∧ ¬ complete glimpse)
    (good : ∀ e, partialAttainment e → delightful e) :
    delightful glimpse ∧ ¬ (∀ e, delightful e → complete e) := an_imperfect_present_knowledge_can_still_be_pleasant_in_the_measure_of_what_is_attained partialAttainment delightful complete glimpse present good

/-- II-II.180.7, arg. 4. Genesis 32 reports Jacob’s limp after the encounter. Aquinas follows Gregory in an allegorical reading of the two legs as two loves. In this reading what weakens and what supports Jacob are distinct. Literal bodily injury supplies no inference to a loss of all delight in the divine object. -/
theorem gregorys_reading_of_jacobs_limp_allows_worldly_attachment_to_weaken_as_the_love_of_god_strengthens
    {A : Type}
    (weakened reliedOn : A → Prop)
    (attachment divineLove : A)
    (gregory : weakened attachment ∧ ¬ reliedOn attachment)
    (support : reliedOn divineLove) :
    attachment ≠ divineLove ∧ ¬ (∀ a, reliedOn a → a = attachment) := ⟨fun eq => gregory.2 (eq ▸ support),fun all => gregory.2 ((all _ support) ▸ support)⟩

/-- II-II.180.7, ad 4. The reply makes the sound leg the one on which the person leans. The interpretation concerns the priority of divine love when worldly attachment weakens. Its allegorical premise must be supplied independently of the literal fact of the limp. -/
theorem the_limp_and_the_sound_leg_identify_different_supports_under_gregorys_allegory
    {A : Type}
    (weakened reliedOn : A → Prop)
    (attachment divineLove : A)
    (gregory : weakened attachment ∧ ¬ reliedOn attachment)
    (support : reliedOn divineLove) :
    attachment ≠ divineLove ∧ ¬ (∀ a, reliedOn a → a = attachment) := gregorys_reading_of_jacobs_limp_allows_worldly_attachment_to_weaken_as_the_love_of_god_strengthens weakened reliedOn attachment divineLove gregory support

/-- II-II.180.7, s. c.. Wisdom 8 commends the happiness of life with wisdom, and Gregory speaks of the sweetness of contemplation. Aquinas separates natural or habitual delight in exercising a fitting activity from delight in knowing the one who is loved. Either account needs its own ground. -/
theorem wisdoms_fellowship_can_be_pleasant_in_both_the_operation_and_the_object_attained
    {E : Type}
    (fitting beloved pleasantAct pleasantObject : E → Prop)
    (contemplation : E)
    (operation : fitting contemplation)
    (object : beloved contemplation)
    (first : ∀ e, fitting e → pleasantAct e)
    (second : ∀ e, beloved e → pleasantObject e) :
    pleasantAct contemplation ∧ pleasantObject contemplation := Aquinas.ContemplationAndItsActs.delight_in_the_object_and_delight_in_the_operation_have_distinct_grounds fitting beloved pleasantAct pleasantObject contemplation operation object first second

/-- II-II.180.8, arg. 1. First Corinthians 13 describes prophecy and partial knowledge as passing. Lombard III.31 c.2 asks explicitly why the same language does not apply to charity, which is also imperfect here. The same love can be present before and after its imperfection ceases. Aquinas uses charity at the beginning and end of contemplation to explain continuity. -/
theorem pauls_passing_gifts_do_not_require_charity_to_disappear_when_its_present_imperfection_ends
    {T : Type}
    (way glory : T)
    (love imperfect : T → Prop)
    (pilgrimage : love way ∧ imperfect way)
    (fulfillment : love glory ∧ ¬ imperfect glory) :
    (love way ∧ love glory) ∧ ¬ (∀ t, love t → imperfect t) := Lombard.abiding_love_can_lose_its_imperfection_without_the_love_itself_ceasing way glory love imperfect pilgrimage fulfillment

/-- II-II.180.8, ad 1. Aquinas says the mode of seeing differs here and hereafter, while the charity that prompts and crowns the contemplative life endures. This is precisely the distinction between a continuing love and its earlier imperfection treated in Lombard on the same Pauline text. -/
theorem the_enduring_charity_of_contemplation_does_not_require_the_wayfarers_present_mode_to_persist
    {T : Type}
    (way glory : T)
    (love imperfect : T → Prop)
    (pilgrimage : love way ∧ imperfect way)
    (fulfillment : love glory ∧ ¬ imperfect glory) :
    (love way ∧ love glory) ∧ ¬ (∀ t, love t → imperfect t) := pauls_passing_gifts_do_not_require_charity_to_disappear_when_its_present_imperfection_ends way glory love imperfect pilgrimage fulfillment

/-- II-II.180.8, arg. 2. Augustine in Confessions X describes a fleeting sweetness and a return to ordinary cares, and Gregory speaks of the mind unable to remain fixed. Even when attention changes, the truth can remain the same at the two times. Thus interruption of a high act need not mark the disappearance of the object or of the whole contemplative life. -/
theorem augustines_return_from_a_brief_taste_is_compatible_with_the_endurance_of_the_truth_tasted
    {T : Type}
    (remains attending : T → Prop)
    (first later : T)
    (firstTruth : remains first)
    (laterTruth : remains later)
    (attention : attending first)
    (withdrawal : ¬ attending later) :
    (remains first ∧ attending first) ∧ (remains later ∧ ¬ attending later) := Aquinas.ContemplationAndItsActs.the_endurance_of_a_contemplated_object_differs_from_continuity_of_attention remains attending first later firstTruth laterTruth attention withdrawal

/-- II-II.180.8, ad 2. The reply distinguishes time at the highest uniformity from duration in a variety of other acts of contemplation. The proof isolates the difference between a continuing truth and a discontinuous attention to it. Duration of any particular lesser act requires its own evidence. -/
theorem the_endurance_of_other_contemplative_acts_is_compatible_with_an_interruption_at_the_summit
    {T : Type}
    (remains attending : T → Prop)
    (first later : T)
    (firstTruth : remains first)
    (laterTruth : remains later)
    (attention : attending first)
    (withdrawal : ¬ attending later) :
    (remains first ∧ attending first) ∧ (remains later ∧ ¬ attending later) := augustines_return_from_a_brief_taste_is_compatible_with_the_endurance_of_the_truth_tasted remains attending first later firstTruth laterTruth attention withdrawal

/-- II-II.180.8, arg. 3. The objection applies Aristotle’s description of contemplation as above human life to an alleged rule of short duration. Aquinas traces the elevated description to intellect as divine in its excellence and to its incorruptibility. The same description therefore fails to give the asserted limit. -/
theorem describing_intellective_life_as_above_the_ordinary_human_measure_does_not_show_it_is_short_lived
    {M : Type}
    (elevated incorruptible canEndure : M → Prop)
    (intellectual : M)
    (aristotle : elevated intellectual)
    (principle : incorruptible intellectual)
    (duration : ∀ m, incorruptible m → canEndure m) :
    elevated intellectual ∧ ¬ (∀ m, elevated m → ¬ canEndure m) := ⟨aristotle,fun general => general _ aristotle (duration _ principle)⟩

/-- II-II.180.8, ad 3. The reply argues that the activity of the intellect can endure precisely by reason of the kind of principle to which it belongs. This is conditional on Aquinas’s premise about intellectual incorruptibility and does not imply continuous present attention by every person. -/
theorem the_intellects_elevated_operation_can_be_called_enduring_under_the_premise_of_its_incorruptibility
    {M : Type}
    (elevated incorruptible canEndure : M → Prop)
    (intellectual : M)
    (aristotle : elevated intellectual)
    (principle : incorruptible intellectual)
    (duration : ∀ m, incorruptible m → canEndure m) :
    elevated intellectual ∧ ¬ (∀ m, elevated m → ¬ canEndure m) := describing_intellective_life_as_above_the_ordinary_human_measure_does_not_show_it_is_short_lived elevated incorruptible canEndure intellectual aristotle principle duration

/-- II-II.180.8, s. c.. Luke 10 as read by Gregory describes Mary’s portion as enduring and perfected hereafter. The persistence claim is made through charity. Shared love at two stages does not oblige the final stage to exhibit the earlier imperfection. -/
theorem marys_chosen_part_can_persist_in_charity_even_as_its_mode_of_knowledge_changes
    {T : Type}
    (way glory : T)
    (loves limited : T → Prop)
    (present : loves way ∧ limited way)
    (futureState : loves glory ∧ ¬ limited glory) :
    (loves way ∧ loves glory) ∧ ¬ (∀ t, loves t → limited t) := pauls_passing_gifts_do_not_require_charity_to_disappear_when_its_present_imperfection_ends way glory loves limited present futureState

end Aquinas.TheDelightOfTheWayfarerAndTheCharityThatEnduresDisputed
