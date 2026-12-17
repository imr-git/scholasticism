import Scholasticism.Lombard.FractionSacrificeAndMinisterArguments

namespace Aquinas.TheScopeOfCounselAndTheMinistersAtTheAltar

/-- III.80.10, co.. The counsel invoked by Aquinas is qualified in the source. The positive case of a recipient free of persevering attachment and the countercase of a recipient still willing the fault are preserved together in Lombard IV.12. -/
theorem gennadiuss_sunday_counsel_for_a_person_free_of_attachment_does_not_commend_every_actual_reception
    {P : Type}
    (prepared attached : P)
    (persists eligible receives burdened : P → Prop)
    (amendment : ¬ persists prepared)
    (attachment : persists attached)
    (invitation : ∀ p, ¬ persists p → eligible p)
    (scope : ∀ p, eligible p → ¬ persists p)
    (action : receives attached)
    (warning : ∀ p, persists p → receives p → burdened p) :
    eligible prepared ∧ burdened attached ∧ ¬ (∀ p, receives p → eligible p) := by
  have bounds := Lombard.the_sunday_counsel_and_the_warning_about_remaining_intent_govern_different_cases_in_the_two_forms_of_gennadiuss_text prepared attached persists eligible receives burdened amendment attachment invitation scope action warning
  exact ⟨bounds.1.1,bounds.1.2.2,bounds.2⟩

/-- III.80.10, ad 5. The text under Anacletus concerns all ministers serving at the altar. Aquinas separately interprets the course of discipline for all the faithful. The particular rule permits a layperson to observe the annual feasts without falling under every ministerial occasion. -/
theorem the_heading_about_those_serving_at_the_altar_does_not_establish_a_daily_precept_for_every_baptized_person
    {P E : Type}
    (minister lay : P)
    (consecration : E)
    (serves covers : P → E → Prop)
    (impeded annual : P → Prop)
    (rubric : ∀ p e, covers p e ↔ serves p e)
    (office : serves minister consecration)
    (other : ¬ serves lay consecration)
    (unimpeded : ¬ impeded lay)
    (feasts : ∀ p, ¬ impeded p → annual p) :
    (covers minister consecration ∧ annual lay) ∧ ¬ (∀ p, annual p → covers p consecration) := by
  have reach := Lombard.the_rule_for_ministers_at_the_altar_does_not_by_itself_impose_communion_at_every_consecration_upon_every_lay_recipient minister lay consecration serves covers impeded annual rubric office other unimpeded feasts
  exact ⟨⟨reach.1.1,reach.1.2.2⟩,reach.2⟩

end Aquinas.TheScopeOfCounselAndTheMinistersAtTheAltar
