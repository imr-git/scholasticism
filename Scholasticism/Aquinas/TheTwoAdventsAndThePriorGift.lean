import Scholasticism.Aquinas.ThreeMeaningsOfTheBookOfLife

namespace Aquinas.Prima

/-- ST I. 21.4, s. c. Lombard on how mercy and truth appear. -/
theorem the_reading_of_the_two_advents_remains_consistent_with_an_unseen_ground_of_mercy_in_a_just_work
    (Person Kind : Type)
    (first second : Person)
    (divineWork mercy equity showsMercy showsEquity measured : Person → Prop)
    (depends : Person → Kind → Prop)
    (gratuitous : Kind → Prop)
    (advents : divineWork first ∧ divineWork second)
    (display : showsMercy first ∧ showsEquity second)
    (division : ∀ w, divineWork w → mercy w ∨ equity w)
    (order : ∀ w, divineWork w → measured w)
    (justice : ∀ w, measured w → equity w)
    (priorGift : ∀ w, divineWork w → equity w → (∃ g, depends w g ∧ gratuitous g))
    (source : ∀ w g, depends w g → gratuitous g → mercy w)
    (hidden : ¬ showsMercy second)
    : (showsMercy first ∧ equity first) ∧ (showsEquity second ∧ mercy second) ∧ (∃ g, depends second g ∧ gratuitous g) ∧ ¬ (∀ w, equity w → showsMercy w) := by
  have fromMercy : ∀ w, divineWork w → mercy w → equity w := fun w d _ => justice w (order w d)
  have fromEquity : ∀ w, divineWork w → equity w → mercy w := by
    intro w d e
    obtain ⟨g,dep,free⟩ := priorGift w d e
    exact source _ _ dep free
  have h := Lombard.the_two_advents_can_display_different_aspects_while_each_work_contains_both_mercy_and_equity first second divineWork mercy equity showsMercy showsEquity advents display division fromMercy fromEquity
  have e := (h.2.2.1 _ advents.2).2
  exact ⟨h.1,h.2.1,priorGift _ advents.2 e,fun general => hidden (general _ e)⟩

end Aquinas.Prima
