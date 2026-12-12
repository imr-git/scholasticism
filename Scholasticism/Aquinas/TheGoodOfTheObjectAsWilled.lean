import Scholasticism.Aquinas.MoralGoodWill
import Scholasticism.Aquinas.ApprehensionAndFruition

namespace Aquinas.TheGoodOfTheObjectAsWilled

/-- I–II.19.1 arg. 1 and ad 1. The claim that nothing is willed except under an appearance of good allows a choice whose object is bad without qualification. Dionysius’s account supplies no guarantee of the goodness of every exercise of the will. -/
theorem a_choice_can_pursue_a_good_as_it_appears_and_fail_the_measure_of_right_appetite {Good Person : Type}
    (agent : Person)
    (endChosen : Good)
    (wills suitable appears : Person → Good → Prop)
    (trulyFit : Good → Prop)
    (rightChoice : Person → Good → Prop)
    (appetite : ∀ p g, wills p g → suitable p g)
    (presentation : ∀ p g, suitable p g → appears p g)
    (choice : wills agent endChosen)
    (deception : ¬ trulyFit endChosen)
    (standard : ∀ p g, rightChoice p g → trulyFit g) :
    appears agent endChosen ∧ ¬ rightChoice agent endChosen ∧ ¬ (∀ p g, wills p g → rightChoice p g) := by
  have appearance := Aquinas.MoralObjects.apparent_good_as_object wills suitable appears trulyFit agent endChosen appetite presentation choice deception
  have defective : ¬ rightChoice agent endChosen := fun h => appearance.2 (standard _ _ h)
  exact ⟨appearance.1,defective,fun rule => defective (rule _ _ choice)⟩

/-- I–II.19.1 arg. 2 and ad 2 with I–II.3.4. Aristotle distinguishes action from making something. Even when the end is an operation, desiring the end before having it and rejoicing once one has it exhibit distinct orders of dependence. -/
theorem an_operation_can_be_an_end_while_desire_of_that_end_falls_short_of_attainment {Stage : Type}
    (seeking possessing : Stage)
    (desires attained rejoices : Stage → Prop)
    (desire : desires seeking)
    (absence : ¬ attained seeking)
    (obtained : attained possessing)
    (joy : rejoices possessing)
    (afterAttainment : ∀ s, rejoices s → attained s) :
    (¬ (∀ s, desires s → attained s) ∧ ¬ rejoices seeking) ∧ seeking ≠ possessing := by
  have order := Aquinas.ApprehensionAndFruition.the_example_of_money_supplies_a_counterexample_to_acquisition_by_desire_alone seeking possessing desires attained rejoices desire absence obtained joy afterAttainment
  exact ⟨⟨order.1,order.2.1⟩,fun h => absence (h.symm ▸ order.2.2.1)⟩

/-- I–II.19.1 arg. 3, co. and ad 3. One physical thing, good in its natural existence, can be presented under two rational aspects. Distinct moral species of willing require distinct formal objects even in that case. -/
theorem natural_goodness_of_a_thing_leaves_open_the_willing_of_it_under_different_descriptions {Aspect Kind Thing Volition : Type}
    (right wrong : Volition)
    (thing : Volition → Thing)
    (aspect : Volition → Aspect)
    (kind : Volition → Kind)
    (fromObject : Aspect → Kind)
    (naturalGood : Thing → Prop)
    (sameThing : thing right = thing wrong)
    (positive : naturalGood (thing right))
    (criterion : ∀ a, kind a = fromObject (aspect a))
    (difference : kind right ≠ kind wrong) :
    naturalGood (thing wrong) ∧ aspect right ≠ aspect wrong ∧ ¬ (∀ x y, thing x = thing y → kind x = kind y) := by
  have objects := Aquinas.MoralGoodWill.object_specifies_good_or_bad_willing aspect fromObject kind right wrong criterion difference
  exact ⟨sameThing ▸ positive,objects,fun rule => difference (rule _ _ sameThing)⟩

/-- I–II.19.1 s.c. Aristotle’s characterization of justice supplies a determinate relation from a just disposition to willing just objects. Aquinas extends this by analogy to the good object of willing proceeding from virtue. -/
theorem justice_directs_its_characteristic_willing_to_what_is_just {Object Person : Type}
    (agent : Person)
    (share : Object)
    (justice : Person → Prop)
    (chooses : Person → Object → Prop)
    (isJust goodForChoice : Object → Prop)
    (habit : justice agent)
    (decision : chooses agent share)
    (characteristic : ∀ p x, justice p → chooses p x → isJust x)
    (fitting : ∀ x, isJust x → goodForChoice x) :
    isJust share ∧ goodForChoice share := by
  have fair := characteristic _ _ habit decision
  exact ⟨fair,fitting _ fair⟩

/-- I–II.19.2 arg. 1 and ad 1. An exterior deed can have an ulterior aim additional to its outward object. In the interior choice its very end serves as its object. A further end can motivate a further willing. -/
theorem the_end_of_willing_and_its_object_supply_one_formal_measure {Good Volition : Type}
    (w : Volition)
    (intended formalObject : Volition → Good)
    (fit : Good → Prop)
    (good : Volition → Prop)
    (endIsObject : formalObject w = intended w)
    (criterion : good w ↔ fit (formalObject w)) :
    (good w ↔ fit (intended w)) ∧ (fit (formalObject w) ↔ fit (intended w)) := by
  simpa only [endIsObject, iff_self, and_true] using criterion

/-- I–II.19.2 s.c. and co. The specific moral difference of a volition is invariant under changes of accident that leave its object under reason the same. Distinct exterior settings can therefore accompany the same verdict. -/
theorem an_incidental_change_preserving_the_formal_object_preserves_the_verdict_on_willing {Object Setting Volition : Type}
    (first second : Volition)
    (circumstance : Volition → Setting)
    (object : Volition → Object)
    (fit : Object → Prop)
    (right : Volition → Prop)
    (changed : circumstance first ≠ circumstance second)
    (same : object first = object second)
    (criterion : ∀ a, right a ↔ fit (object a)) :
    (right first ↔ right second) ∧ ¬ (∀ a b, object a = object b → circumstance a = circumstance b) := by
  have initial := Aquinas.MoralGoodWill.constant_formal_object_constant_will_goodness object fit right first second criterion same
  exact ⟨initial,fun rule => changed (rule _ _ same)⟩

/-- I–II.19.2 arg. 2 and ad 2. When the time qualifies the exercise of willing, Aquinas locates the fault in leaving another due good unwilled. Wishing a thing to be done at an improper time instead qualifies the object itself. -/
theorem a_due_good_can_be_omitted_while_another_good_is_willed {Aim : Type}
    (first due : Aim)
    (rightToWant nowRequired chosen : Aim → Prop)
    (omitted : Aim → Prop)
    (fit : rightToWant first)
    (chosenGood : chosen first)
    (obligation : nowRequired due)
    (neglected : ¬ chosen due)
    (omission : ∀ g, nowRequired g → ¬ chosen g → omitted g) :
    (rightToWant first ∧ chosen first) ∧ omitted due ∧ first ≠ due := by
  exact ⟨⟨fit,chosenGood⟩,omission _ obligation neglected,fun same => neglected (same ▸ chosenGood)⟩

/-- I–II.19.2 arg. 3 and ad 3. The excusing ignorance concerns a circumstance of the deed the agent wishes. Where apprehending that condition is necessary for intending the qualified object, ignorance can leave willing under an unqualified description intact. -/
theorem an_ignorance_of_circumstance_can_exclude_choosing_the_act_under_its_wrongful_aspect {Person : Type}
    (agent : Person)
    (knowsCondition choosesQualified choosesBare : Person → Prop)
    (ignorance : ¬ knowsCondition agent)
    (unqualified : choosesBare agent)
    (specific : ∀ p, choosesQualified p → knowsCondition p) :
    choosesBare agent ∧ ¬ choosesQualified agent ∧ ¬ (∀ p, choosesBare p → choosesQualified p) := by
  have limits : ¬ choosesQualified agent := fun h => ignorance (specific _ h)
  exact ⟨unqualified,limits,fun rule => limits (rule _ unqualified)⟩

/-- I–II.19.2 ad 2. When time belongs to the thing willed, the choice includes a deed at that time. The unqualified deed can be a good type while its performance then is unfitting. The two predicates consequently need distinct arguments. -/
theorem choosing_to_do_a_deed_at_a_forbidden_time_changes_what_the_agent_wants {Deed Time : Type}
    (deed : Deed)
    (occasion : Time)
    (goodKind : Deed → Prop)
    (permitted chosenPair rightChoice : Deed → Time → Prop)
    (generic : goodKind deed)
    (intention : chosenPair deed occasion)
    (undue : ¬ permitted deed occasion)
    (standard : ∀ d t, chosenPair d t → rightChoice d t → permitted d t) :
    goodKind deed ∧ ¬ rightChoice deed occasion ∧ ¬ (∀ d t, goodKind d → chosenPair d t → rightChoice d t) := by
  have defective : ¬ rightChoice deed occasion := fun h => undue (standard _ _ intention h)
  exact ⟨generic,defective,fun rule => defective (rule _ _ generic intention)⟩

end Aquinas.TheGoodOfTheObjectAsWilled
