import Scholasticism.Aquinas.TruthAndManifestation

namespace Aquinas.LyingAndSignification

/-- The actual fact, the speaker's belief, and the content deliberately asserted. -/
structure Assertion where
  fact : Bool
  belief : Bool
  asserted : Bool

def materiallyFalse (a : Assertion) : Prop := a.asserted ≠ a.fact

def formallyFalse (a : Assertion) : Prop := a.asserted ≠ a.belief

/-- II-II.110.1, co. An honest mistake and an accidentally true lie witness both failures of implication between material falsehood and speaking against one’s mind. -/
theorem material_and_formal_falsehood_can_each_occur_without_the_other :
    (∃ a, materiallyFalse a ∧ ¬ formallyFalse a) ∧
      (∃ b, formallyFalse b ∧ ¬ materiallyFalse b) :=
  ⟨⟨⟨false, true, true⟩, by simp [materiallyFalse], by simp [formallyFalse]⟩,
   ⟨⟨true, false, true⟩, by simp [formallyFalse], by simp [materiallyFalse]⟩⟩

/-- II-II.110.2, co.. The article distinguishes injurious, helpful and jocose lies by their ends while retaining their common formal defect. -/
theorem two_lies_can_share_a_formal_defect_and_differ_in_their_intended_end
    {A E : Type}
    (endOf : A → E)
    (formallyDeceptive : A → Prop)
    (helpful harmful : A)
    (forms : formallyDeceptive helpful ∧ formallyDeceptive harmful)
    (purposes : endOf helpful ≠ endOf harmful) :
    ∃ a c, formallyDeceptive a ∧ formallyDeceptive c ∧ endOf a ≠ endOf c := ⟨helpful, harmful, forms.1, forms.2, purposes⟩

/-- II-II.110.3, co.. Aquinas argues that a good moral act requires all its proper grounds, including truthfulness of its chosen signification. -/
theorem a_good_purpose_cannot_supply_a_missing_due_object
    {A : Type}
    (lies hasDueSignification goodAct : A → Prop)
    (defect : ∀ a, lies a → ¬ hasDueSignification a)
    (integrity : ∀ a, goodAct a → hasDueSignification a) :
    ∀ a, lies a → ¬ goodAct a := fun a h k => defect a h (integrity a k)

/-- II-II.110.4, co.. Aquinas distinguishes the matter of what is said, the harm intended, and the further effects when assessing opposition to charity. -/
theorem a_lie_can_be_grave_through_its_intended_harm
    {A : Type}
    (aimsAtGraveHarm opposesCharity gravelyWrong : A → Prop)
    (lie : A)
    (purpose : aimsAtGraveHarm lie)
    (malice : ∀ a, aimsAtGraveHarm a → opposesCharity a)
    (gravity : ∀ a, opposesCharity a → gravelyWrong a) :
    gravelyWrong lie := gravity lie (malice lie purpose)

end Aquinas.LyingAndSignification
