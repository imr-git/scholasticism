import Scholasticism.Aquinas.MoralGoodness
import Scholasticism.Aquinas.MoralObjects

namespace Aquinas.TheDueCircumstanceAndTheIntendedEnd

/-- I–II.18.3 arg. 1 and ad 1. Two deeds of one species can differ in the time at which they occur. This refutes the inference from lying outside the essence to lying wholly outside the deed. -/
theorem an_accident_can_belong_to_the_deed_without_entering_its_essential_description {Act Kind : Type}
    (early late : Act)
    (kind : Act → Kind)
    (atDueTime : Act → Prop)
    (oneKind : kind early = kind late)
    (timely : atDueTime early)
    (untimely : ¬ atDueTime late) :
    early ≠ late ∧ ¬ (∀ a b, kind a = kind b → (atDueTime a ↔ atDueTime b)) := by
  exact ⟨fun eq => untimely (eq ▸ timely),fun rule => untimely ((rule early late oneKind).mp timely)⟩

/-- I–II.18.3 arg. 2 and ad 2. The objector excludes what is coincidental from scientific consideration. A circumstance can be accidental to the essence and still follow from a subject in a way the discipline studies. -/
theorem a_due_condition_can_belong_to_moral_inquiry_among_the_accidents_of_an_act {Condition : Type}
    (time : Condition)
    (accidentalToSpecies dueForAct studied : Condition → Prop)
    (accident : accidentalToSpecies time)
    (due : dueForAct time)
    (science : ∀ f, dueForAct f → studied f) :
    studied time ∧ ¬ (∀ f, accidentalToSpecies f → ¬ studied f) := by
  have h := science _ due
  exact ⟨h,fun all => all _ accident h⟩

/-- I–II.18.3 s.c., co., arg. 3 and ad 3. Taking due time as one of Aristotle’s circumstantial demands leaves a fitting object in place but excludes integral virtuous performance when that condition fails. -/
theorem an_untimely_act_can_lack_integral_goodness_while_keeping_its_fitting_species {Act Circ : Type}
    (a : Act)
    (time : Circ)
    (fitting whole virtuous : Act → Prop)
    (required observed : Act → Circ → Prop)
    (objectFit : fitting a)
    (due : required a time)
    (missing : ¬ observed a time)
    (fullness : ∀ x c, whole x → required x c → observed x c)
    (virtue : ∀ x, virtuous x → whole x) :
    fitting a ∧ ¬ whole a ∧ ¬ virtuous a := by
  obtain ⟨obj,no⟩ := Aquinas.MoralGoodness.circumstance_can_spoil_an_objectively_fitting_act fitting whole required observed a time objectFit due missing fullness
  exact ⟨obj,no,fun h => no (virtue a h)⟩

/-- I–II.18.4 arg. 1 and ad 1. The will need not aim at evil under that description. Apply I–II.8.1 to the giver who pursues vainglory under the appearance of a good. -/
theorem vainglory_can_supply_the_appearance_that_makes_a_bad_end_eligible {Goal Person : Type}
    (giver : Person)
    (glory : Goal)
    (wills appearsSuitable appearsGood : Person → Goal → Prop)
    (realGood : Goal → Prop)
    (appetite : ∀ x y, wills x y → appearsSuitable x y)
    (apprehension : ∀ x y, appearsSuitable x y → appearsGood x y)
    (pursuit : wills giver glory)
    (vain : ¬ realGood glory) :
    appearsGood giver glory ∧ ¬ (∀ x y, wills x y → realGood y) := by
  obtain ⟨appearance,defect⟩ := Aquinas.MoralObjects.apparent_good_as_object wills appearsSuitable appearsGood realGood giver glory appetite apprehension pursuit vain
  exact ⟨appearance,fun rule => defect (rule giver glory pursuit)⟩

/-- I–II.18.4 arg. 2 and ad 2. A single type of exterior performance can be directed to distinct ends. The external goals need not themselves be ingredients of the action for a goal-directed relation to distinguish the performances. -/
theorem a_deed_can_bear_its_own_relation_to_an_end_outside_it {Act Goal Kind : Type}
    (first second : Act)
    (kind : Act → Kind)
    (aim : Act → Goal)
    (fits : Goal → Prop)
    (kindEq : kind first = kind second)
    (right : fits (aim first))
    (wrong : ¬ fits (aim second)) :
    aim first ≠ aim second ∧ ¬ (∀ a b, kind a = kind b → (fits (aim a) ↔ fits (aim b))) := by
  exact ⟨fun eq => wrong (eq ▸ right),fun rule => wrong ((rule first second kindEq).mp right)⟩

/-- I–II.18.4 arg. 3, co. and ad 3. Two crossed cases distinguish an end from the object when evaluating the whole. The complete cause requires every due good. The action as something actual remains a good in the first of the four respects. -/
theorem a_good_purpose_does_not_repair_theft_and_fitting_alms_can_be_spoiled_by_vainglory {Act Goal : Type}
    (alms theft : Act)
    (vainglory aid : Goal)
    (suitableObject dueConditions integral goodAsBeing : Act → Prop)
    (purpose : Act → Goal)
    (suitable : Goal → Prop)
    (gift : suitableObject alms)
    (circumstances : dueConditions alms)
    (pride : purpose alms = vainglory)
    (defect : ¬ suitable vainglory)
    (relief : purpose theft = aid)
    (charitable : suitable aid)
    (takesAnothers : ¬ suitableObject theft)
    (dependence : ∀ x, integral x → suitable (purpose x))
    (objectRule : ∀ x, integral x → suitableObject x)
    (actuality : goodAsBeing alms ∧ goodAsBeing theft) :
    (goodAsBeing alms ∧ suitableObject alms ∧ dueConditions alms ∧ ¬ integral alms) ∧ (goodAsBeing theft ∧ suitable (purpose theft) ∧ ¬ integral theft) := by
  obtain ⟨fit,due,no⟩ := Aquinas.MoralGoodness.end_is_a_distinct_source_of_goodness suitableObject dueConditions integral purpose suitable alms vainglory gift circumstances dependence pride defect
  have aidGood : suitable (purpose theft) := by simpa only [relief] using charitable
  exact ⟨⟨actuality.1,fit,due,no⟩,⟨actuality.2,aidGood,fun full => takesAnothers (objectRule theft full)⟩⟩

/-- I–II.18.4 s.c. In De differentiis topicis II Boethius uses happiness as the end of justice. Applying his maxim to that proper end does not make a good ulterior end sufficient for every use of a means. -/
theorem boethiuss_example_tracks_the_proper_end_of_justice {Goal Practice : Type}
    (justice means : Practice)
    (happiness relief : Goal)
    (properGoal : Practice → Goal)
    (ulterior : Practice → Goal → Prop)
    (goodGoal : Goal → Prop)
    (goodPractice : Practice → Prop)
    (endOfJustice : properGoal justice = happiness)
    (blessed : goodGoal happiness)
    (maxim : ∀ x, goodGoal (properGoal x) → goodPractice x)
    (further : ulterior means relief)
    (goodRelief : goodGoal relief)
    (badMeans : ¬ goodPractice means) :
    goodPractice justice ∧ ¬ (∀ x e, ulterior x e → goodGoal e → goodPractice x) := by
  have finalGood : goodGoal (properGoal justice) := by simpa only [endOfJustice] using blessed
  exact ⟨maxim _ finalGood,fun rule => badMeans (rule _ _ further goodRelief)⟩

/-- I–II.18.4 co. The exposition contrasts created actions with a divine person whose goodness does not depend on another. The explanatory condition on goodness from an end cannot be dropped. -/
theorem the_divine_goodness_limits_the_claim_about_derivation_from_an_external_end {Goal Subject : Type}
    (divine : Subject)
    (good : Subject → Prop)
    (dependsForGood : Subject → Goal → Prop)
    (divineGood : good divine)
    (fromNoOther : ∀ e, ¬ dependsForGood divine e) :
    ¬ (∀ x, good x → (∃ e, dependsForGood x e)) := by
  intro all
  obtain ⟨e,h⟩ := all divine divineGood
  exact fromNoOther e h

end Aquinas.TheDueCircumstanceAndTheIntendedEnd
