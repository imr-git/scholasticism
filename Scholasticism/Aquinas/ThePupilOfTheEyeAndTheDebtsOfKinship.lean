import Scholasticism.Aquinas.CircumstancesHarmAndForeseeability
import Scholasticism.Aquinas.PersonsWrongedAndPersonsResponsible

namespace Aquinas.ThePupilOfTheEyeAndTheDebtsOfKinship

/-- I-II.73.9 co. The Leonine main text has tangit and numerous witnesses have quasi tangat or quasi tangit. The analogy can express the wrong to God through a protected person while preserving divine impassibility. -/
theorem zechariahs_comparison_can_refer_a_wrong_to_god_without_entailing_a_bodily_injury_to_god
    {A : Type} (profanation injury : A) (harmsDivine sacred asTouching : A → Prop)
    (damage gravity : A → Nat) (analogy : ∀ a, sacred a → asTouching a)
    (wrong : sacred profanation ∧ ¬ harmsDivine profanation)
    (loss : damage profanation < damage injury) (order : gravity injury < gravity profanation) :
    (asTouching profanation ∧ ¬ harmsDivine profanation) ∧
    ¬ (∀ a, asTouching a → harmsDivine a) ∧
    ¬ (∀ a b, damage a < damage b → gravity a < gravity b) := by
  have measured := CircumstancesHarmAndForeseeability.an_act_can_assail_something_dedicated_to_god_without_damaging_the_divine_substance_and_so_harm_alone_does_not_measure_its_disorder
    profanation injury harmsDivine sacred damage gravity wrong loss order
  have image := analogy _ measured.1.1
  exact ⟨⟨image, measured.1.2⟩, fun all => measured.1.2 (all _ image), measured.2⟩

/-- I-II.73.9 co. and ad 2. Kinship or benefits can create a special debt. The example of disposing of one’s own goods cannot transfer the owner’s consent to the relative. -/
theorem the_debt_to_a_relative_can_aggravate_a_wrong_while_leaving_disposition_of_the_relatives_goods_with_the_owner
    {P G : Type} (actor relative : P) (item : G) (kin extraDebt : P → P → Prop)
    (owns consents mayDispose : P → G → Prop)
    (bond : kin actor relative) (duty : ∀ p q, kin p q → extraDebt p q)
    (title : owns relative item) (reserved : ¬ consents relative item)
    (right : ∀ g, owns relative g → mayDispose actor g → consents relative g) :
    extraDebt actor relative ∧ ¬ mayDispose actor item ∧
    ¬ (∀ p q, extraDebt p q → ∀ g, owns q g → mayDispose p g) := by
  have limit := PersonsWrongedAndPersonsResponsible.kinship_does_not_transfer_the_power_to_dispose_of_anothers_possessions_in_the_absence_of_consent
    actor relative item kin owns consents mayDispose bond title reserved right
  have debt := duty _ _ bond
  exact ⟨debt, limit.1.2, fun all => limit.1.2 (all _ _ debt _ title)⟩

end Aquinas.ThePupilOfTheEyeAndTheDebtsOfKinship
