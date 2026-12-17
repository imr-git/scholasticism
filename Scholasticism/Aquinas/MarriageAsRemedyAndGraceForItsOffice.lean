import Scholasticism.Aquinas.SupplementMarriageGraceAndPerfection
import Scholasticism.Lombard.InstitutionAndPrefigurationArguments

namespace Aquinas.MarriageAsRemedyAndGraceForItsOffice

/-- Suppl. 42.3 co., drawn from Scriptum IV.26 q.2 a.3 co. (CT 19322),
compared with Lombard IV.2 c.1 (pl-l4d2c1-d1e115). The model compares
what each account attributes to a marriage contracted in the faith of
Christ, retaining the office-and-provision premise of the third view. -/
theorem the_remedy_alone_classification_and_the_third_opinion_on_assistance_disagree_for_marriage_contracted_in_christs_faith
    {Rite Celebration Help : Type} (baptism marriage eucharist orders : Rite)
    (masterRemedy masterAssistance strengthens : Rite → Prop)
    (wedding : Celebration) (riteOf : Celebration → Rite)
    (inFaith entrusted : Celebration → Prop)
    (supplied fits : Celebration → Help → Prop) (includesGrace : Help → Prop)
    (baptismal : masterRemedy baptism ∧ masterAssistance baptism)
    (marital : masterRemedy marriage ∧ ¬ masterAssistance marriage)
    (support : strengthens eucharist ∧ strengthens orders)
    (married : riteOf wedding = marriage) (christian : inFaith wedding)
    (institution : ∀ c, riteOf c = marriage → inFaith c → entrusted c)
    (provision : ∀ c, entrusted c → ∃ h, supplied c h ∧ fits c h)
    (necessary : ∀ h, fits wedding h → includesGrace h) :
    (inFaith wedding ∧ masterRemedy (riteOf wedding) ∧ ¬ masterAssistance (riteOf wedding)) ∧
      (∃ h, supplied wedding h ∧ includesGrace h) ∧
      ¬ (∀ c, inFaith c → (masterAssistance (riteOf c) ↔ ∃ h, supplied c h ∧ includesGrace h)) := by
  have classification := Lombard.marriage_is_a_remedy_in_lombards_classification_while_the_assisting_grace_attributed_to_baptism_has_a_distinct_scope
    baptism marriage eucharist orders masterRemedy masterAssistance strengthens
    baptismal marital support
  have master := married.symm ▸ classification.1
  have aid := Aquinas.Supplement.a_divinely_provided_aid_must_include_grace_when_the_office_requires_it_for_fitting_exercise
    Celebration Help wedding entrusted supplied fits includesGrace
    (institution wedding married christian) provision necessary
  exact ⟨⟨christian, master⟩, aid, fun uniform => master.2 ((uniform wedding christian).2 aid)⟩

end Aquinas.MarriageAsRemedyAndGraceForItsOffice
