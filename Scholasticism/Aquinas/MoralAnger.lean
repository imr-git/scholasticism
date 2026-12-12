import Scholasticism.Aquinas.MoralDaring

namespace Aquinas.MoralAnger

/-- I-II.46.1. Injury may produce sorrow without anger where there is no hope of redress. -/
theorem anger_requires_grief_and_prospective_redress
    {P : Type}
    (injured sorrowful angry expectsRedress : P → Prop)
    (p : P)
    (wrong : injured p)
    (weighs : ∀ x, injured x → sorrowful x)
    (hope : ∀ x, angry x → expectsRedress x)
    (impossible : ¬ expectsRedress p) :
    sorrowful p ∧ ¬ angry p := ⟨weighs p wrong, fun h => impossible (hope p h)⟩

/-- I-II.46.2. Anger concerns redress as an apparent good and the injurer as a source of evil. -/
theorem anger_has_two_aspects_of_object
    {G : Type}
    (soughtAsGood resentedAsHarmful : G → Prop)
    (redress wrongdoer : G)
    (willedPurelyAsHarm : G → Prop)
    (remedy : soughtAsGood redress)
    (injury : resentedAsHarmful wrongdoer)
    (qualified : ∀ g, soughtAsGood g → ¬ willedPurelyAsHarm g) :
    ¬ willedPurelyAsHarm redress ∧ resentedAsHarmful wrongdoer := ⟨qualified redress remedy, injury⟩

/-- I-II.46.3. The already-present injury presents a difficult evil,
and anger falls within the corresponding irascible faculty. -/
theorem anger_belongs_to_irascible :
    Aquinas.MoralPassions.objectOf .anger = .arduousEvil ∧
    Aquinas.MoralPassions.faculty .anger = .irascible := by decide

/-- I-II.46.4. Seeking redress under an appearance of justice requires relating a response to an earlier injury. -/
theorem anger_presupposes_a_comparison
    {P : Type}
    (angry seeksRedress compares usesReason : P → Prop)
    (p : P)
    (passion : angry p)
    (justice : ∀ x, angry x → seeksRedress x)
    (proportion : ∀ x, seeksRedress x → compares x)
    (cognition : ∀ x, compares x → usesReason x) :
    usesReason p := cognition p (proportion p (justice p passion))

/-- I-II.46.5. Desire for food belongs to animal nature while anger bears a closer relation to rational assessment. -/
theorem naturality_depends_on_the_comparison
    {Aspect P : Type}
    (moreNatural : Aspect → P → P → Prop)
    (animal rational : Aspect)
    (desire anger : P)
    (conservation : moreNatural animal desire anger)
    (reckoning : moreNatural rational anger desire)
    (order : ∀ a x y, moreNatural a x y → ¬ moreNatural a y x) :
    animal ≠ rational := fun eq => order animal desire anger conservation (eq ▸ reckoning)

/-- I-II.46.6. Wishing someone ill as such differs from pursuing a response under an appearance of justice. -/
theorem hatred_and_anger_differ_in_formal_reason
    {A : Type}
    (asEvil asJust withoutQualification : A → Prop)
    (hatred anger : A)
    (illWill : asEvil hatred)
    (redress : asJust anger)
    (simple : ∀ x, asEvil x → withoutQualification x)
    (condition : ∀ x, asJust x → ¬ withoutQualification x) :
    hatred ≠ anger := fun h => condition anger redress (h ▸ simple hatred illWill)

/-- I-II.46.7. The desire for just redress presupposes a subject to whom injury or recompense can be attributed. -/
theorem anger_ranges_over_those_regarded_as_answerable
    {P : Type}
    (angryAt eligibleForJustice attributedInjury : P → Prop)
    (p : P)
    (anger : angryAt p)
    (source : ∀ x, angryAt x → attributedInjury x)
    (justice : ∀ x, attributedInjury x → eligibleForJustice x) :
    eligibleForJustice p := justice p (source p anger)

/-- I-II.46.8. The bitter disposition persists through memory of an injury, as distinct from the swiftness of onset. -/
theorem lasting_anger_can_outlive_initial_arousal
    {P : Type}
    (bitter remembers persists quick : P → Prop)
    (p : P)
    (disposition : bitter p)
    (memory : ∀ x, bitter x → remembers x)
    (retention : ∀ x, remembers x → persists x)
    (slow : ¬ quick p) :
    persists p ∧ ¬ quick p := ⟨retention p (memory p disposition), slow⟩

end Aquinas.MoralAnger
