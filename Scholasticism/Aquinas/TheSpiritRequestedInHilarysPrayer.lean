import Scholasticism.Aquinas.AngelicAndHumanUnderstandingAndTheGradesOfIntellectualNature
import Scholasticism.Lombard.SpiritAndOriginArguments

namespace Aquinas.Prima

/-- ST I. 36.3, s. c. Hilary’s petition as transmitted through the Sentences. -/
theorem the_short_form_of_the_prayer_preserves_mediation_and_the_petition_but_does_not_express_every_clause_of_hilarys_profession
    (Kind : Type)
    (spirit creature : Kind)
    (fromFather throughSon requested searches alien created longText shortText : Kind → Prop)
    (prayer : requested spirit)
    (full : longText spirit)
    (longSense : ∀ x, longText x ↔ (fromFather x ∧ throughSon x))
    (shortSense : ∀ x, shortText x ↔ throughSon x)
    (paul : searches spirit)
    (intimate : ∀ x, searches x → ¬ alien x)
    (division : ∀ x, created x → alien x)
    (createdCase : created creature)
    : (requested spirit ∧ fromFather spirit ∧ throughSon spirit) ∧ (shortText spirit ∧ ¬ created spirit) ∧ (∀ x, longText x → shortText x) := by
  have h := Lombard.the_shorter_citation_of_hilarys_prayer_retains_the_son_as_mediator_while_the_full_text_also_names_the_father_as_source spirit creature fromFather throughSon requested searches alien created longText shortText prayer full longSense shortSense paul intimate division createdCase
  exact ⟨⟨h.1.1,h.1.2.1,h.1.2.2.1⟩,h.1.2.2.2,h.2.1⟩

end Aquinas.Prima
