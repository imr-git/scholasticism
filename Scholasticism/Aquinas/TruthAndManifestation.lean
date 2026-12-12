import Scholasticism.Aquinas.RedressAndIntention

namespace Aquinas.TruthAndManifestation

/-- II-II.109.1, co.. Aquinas distinguishes the relation of sign to thing from the habit disposing the speaker to speak truly. -/
theorem a_habit_of_truthful_speech_and_the_truth_of_a_sign_have_distinct_roles
    {H A : Type}
    (disposesToward : H → A → Prop)
    (signifiesTruly : A → Prop)
    (habit : H)
    (act : A)
    (disposition : disposesToward habit act)
    (conformity : signifiesTruly act) :
    ∃ a, disposesToward habit a ∧ signifiesTruly a := ⟨act, disposition, conformity⟩

/-- II-II.109.2, co.. The conformity of outward word or deed to what it signifies supplies the particular goodness at issue in truthfulness. -/
theorem the_order_of_sign_to_thing_specifies_a_particular_good
    {A : Type}
    (signFitsThing wellOrderedManifestation goodAsManifestation : A → Prop)
    (act : A)
    (conformity : signFitsThing act)
    (order : ∀ a, signFitsThing a → wellOrderedManifestation a)
    (goodness : ∀ a, wellOrderedManifestation a → goodAsManifestation a) :
    goodAsManifestation act := goodness act (order act conformity)

/-- II-II.109.3, co.. Truthfulness shares justice’s reference to another and to what is owed, though the particular debt can be one of honesty. -/
theorem a_debt_of_truth_can_be_moral_without_being_a_strict_legal_debt
    {A : Type}
    (towardAnother morallyDue legallyDue : A → Prop)
    (disclosure : A)
    (recipient : towardAnother disclosure)
    (honesty : morallyDue disclosure)
    (noLegalDebt : ¬ legallyDue disclosure) :
    ∃ a, towardAnother a ∧ morallyDue a ∧ ¬ legallyDue a := ⟨disclosure, recipient, honesty, noLegalDebt⟩

/-- II-II.109.4, co.. An act of self-description can reveal a genuine lesser excellence and leave a greater one unmentioned. -/
theorem modest_disclosure_can_be_true_without_disclosing_every_excellence
    {G : Type}
    (possessed disclosed : G → Prop)
    (lesser greater : G)
    (minorGood : possessed lesser ∧ disclosed lesser)
    (majorGood : possessed greater ∧ ¬ disclosed greater)
    (truthful : ∀ g, disclosed g → possessed g) :
    (∀ g, disclosed g → possessed g) ∧ (∃ g, disclosed g) ∧ (∃ g, possessed g ∧ ¬ disclosed g) := ⟨truthful, ⟨lesser, minorGood.2⟩, ⟨greater, majorGood⟩⟩

end Aquinas.TruthAndManifestation
