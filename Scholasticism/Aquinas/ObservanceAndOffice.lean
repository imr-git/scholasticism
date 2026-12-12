import Scholasticism.Aquinas.PietyAndRelations

namespace Aquinas.ObservanceAndOffice

/-- II-II.102.1, co.. A person exercising a limited share in governance can receive observance in virtue of that specific office. -/
theorem particular_responsibility_can_ground_observance_beyond_parenthood
    {P : Type}
    (directsParticularGood hasOffice owedObservance : P → Prop)
    (teacher : P)
    (direction : directsParticularGood teacher)
    (office : ∀ p, directsParticularGood p → hasOffice p)
    (honor : ∀ p, hasOffice p → owedObservance p) :
    owedObservance teacher := honor teacher (office teacher direction)

/-- II-II.102.2, co.. Recognition of excellence and the service owed in response to governance are distinguished in the same officeholder. -/
theorem excellence_of_station_and_work_of_governance_ground_different_debts
    {P : Type}
    (distinguishedStation governs owedHonor owedService : P → Prop)
    (holder : P)
    (dignity : distinguishedStation holder)
    (office : governs holder)
    (honor : ∀ p, distinguishedStation p → owedHonor p)
    (work : ∀ p, governs p → owedService p) :
    owedHonor holder ∧ owedService holder := ⟨honor holder dignity, work holder office⟩

/-- II-II.102.3, co.. The immediate recipient can be an officeholder while the common good gives the service its distinctive end. -/
theorem serving_an_official_for_the_country_can_belong_to_piety
    {A P : Type}
    (servesOfficial : A → P → Prop)
    (promotesCommonGood belongsToCivicPiety : A → Prop)
    (work : A)
    (officer : P)
    (recipient : servesOfficial work officer)
    (endOfWork : promotesCommonGood work)
    (piety : ∀ a, promotesCommonGood a → belongsToCivicPiety a) :
    ∃ a, servesOfficial a officer ∧ belongsToCivicPiety a := ⟨work, recipient, piety work endOfWork⟩

end Aquinas.ObservanceAndOffice
