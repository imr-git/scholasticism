import Scholasticism.Aquinas.GluttonyAndMeasure

namespace Aquinas.SobrietyAndReason

/-- II-II.149.1, co.. Aquinas distinguishes sobriety as measure generally from sobriety regarding intoxicating drink. -/
theorem sobriety_in_its_special_sense_is_limited_by_the_drinks_capacity_to_impair
    {G : Type}
    (drink mayIntoxicate specialMatter : G → Prop)
    (water : G)
    (beverage : drink water)
    (clear : ¬ mayIntoxicate water)
    (proper : ∀ g, specialMatter g → mayIntoxicate g) :
    ∃ g, drink g ∧ ¬ specialMatter g := ⟨water, beverage, fun h => clear (proper water h)⟩

/-- II-II.149.2, co.. Aquinas infers a special office for virtue from the distinct risk intoxicating drink presents to the exercise of reason. -/
theorem an_impediment_to_reason_distinguishes_the_office_of_sobriety
    {G : Type}
    (intoxicates canImpedeReason warrantsSpecialModeration : G → Prop)
    (drink : G)
    (potency : intoxicates drink)
    (impediment : ∀ g, intoxicates g → canImpedeReason g)
    (office : ∀ g, canImpedeReason g → warrantsSpecialModeration g) :
    warrantsSpecialModeration drink := office drink (impediment drink potency)

/-- II-II.149.3, co.. Aquinas distinguishes wine in itself and the act of taking it against a particular binding promise. -/
theorem a_duty_created_by_a_vow_can_change_the_evaluation_of_drinking_wine
    {A : Type}
    (usesWine violatesVow permissible : A → Prop)
    (act : A)
    (wine : usesWine act)
    (promise : violatesVow act)
    (fidelity : ∀ a, violatesVow a → ¬ permissible a) :
    ∃ a, usesWine a ∧ ¬ permissible a := ⟨act, wine, fidelity act promise⟩

/-- II-II.149.4, co.. One argument from the end of an office applies to teaching, spiritual ministry and public judgment. -/
theorem an_office_requiring_clear_judgment_gives_a_distinct_reason_for_sobriety
    {P : Type}
    (responsibleForJudgment needsClarity particularReasonForSobriety : P → Prop)
    (officeholder : P)
    (office : responsibleForJudgment officeholder)
    (reason : ∀ p, responsibleForJudgment p → needsClarity p)
    (duty : ∀ p, needsClarity p → particularReasonForSobriety p) :
    particularReasonForSobriety officeholder := duty officeholder (reason officeholder office)

end Aquinas.SobrietyAndReason
