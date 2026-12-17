import Scholasticism.Aquinas.MoralCeremonies

namespace Aquinas.MoralRitualReasons

/-- I-II.102.1. A wise ordinance orders a means to a due end and proportions the means to that end. -/
theorem a_rite_ordered_by_wisdom_admits_a_reason_from_its_end
    {R E : Type}
    (wise : R → Prop)
    (directs suitable : R → E → Prop)
    (rite : R)
    (source : wise rite)
    (intention : ∀ x, wise x → ∃ e, directs x e)
    (proportion : ∀ x e, wise x → directs x e → suitable x e) :
    ∃ e, directs rite e ∧ suitable rite e := by
  obtain ⟨e, d⟩ := intention rite source
  exact ⟨e, d, proportion rite e source d⟩

/-- I-II.102.2. The historical purpose of worship and the signification of Christ supply two explanations for the same rite. -/
theorem a_rite_can_admit_literal_and_figurative_reasons
    {R : Type}
    (servesWorship signifiesChrist literalReason figurativeReason : R → Prop)
    (rite : R)
    (objects : servesWorship rite ∧ signifiesChrist rite)
    (history : ∀ x, servesWorship x → literalReason x)
    (typology : ∀ x, signifiesChrist x → figurativeReason x) :
    literalReason rite ∧ figurativeReason rite := ⟨history rite objects.1, typology rite objects.2⟩

/-- I-II.102.3. Given the typological relation, the meaning Aquinas ascribes to a legal sacrifice derives from the sacrifice of Christ. -/
theorem the_reality_signified_guides_the_reading_of_sacrifice
    {R E : Type}
    (figures : R → E → Prop)
    (readFrom : R → E → Prop)
    (offering : R)
    (christSacrifice : E)
    (figure : figures offering christSacrifice)
    (hermeneutic : ∀ x e, figures x e → readFrom x e) :
    ∃ e, figures offering e ∧ readFrom offering e := ⟨christSacrifice, figure, hermeneutic offering christSacrifice figure⟩

/-- I-II.102.4. A specially designated place or vessel of worship can draw attention to the excellence of what is honored. -/
theorem setting_apart_sacred_things_can_serve_reverence
    {R : Type}
    (setApart markedForHonor supportsReverence : R → Prop)
    (vessel : R)
    (designation : setApart vessel)
    (distinction : ∀ x, setApart x → markedForHonor x)
    (response : ∀ x, markedForHonor x → supportsReverence x) :
    supportsReverence vessel := response vessel (distinction vessel designation)

/-- I-II.102.5. An entrance rite and a rite for removing an impediment address different conditions of worshippers. -/
theorem consecratory_rites_differ_by_office_and_condition
    {R C : Type}
    (condition : R → C)
    (initiation purification : R)
    (office : condition initiation ≠ condition purification) :
    initiation ≠ purification := fun h => office (congrArg condition h)

/-- I-II.102.6. The distinctive conduct of the worshipping people can have a historical role in worship and a further figurative reading. -/
theorem distinctive_observance_and_figurative_reading_can_coexist
    {R : Type}
    (distinguishesPeople servesWorship figuresLife : R → Prop)
    (r : R)
    (observance : distinguishesPeople r)
    (duty : ∀ x, distinguishesPeople x → servesWorship x)
    (typology : figuresLife r) :
    servesWorship r ∧ figuresLife r := ⟨duty r observance, typology⟩

end Aquinas.MoralRitualReasons
