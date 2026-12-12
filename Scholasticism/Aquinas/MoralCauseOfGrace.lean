import Scholasticism.Aquinas.MoralGraceDivisions

namespace Aquinas.MoralCauseOfGrace

/-- I-II.112.1. Given proportion between an effect and its principal active power, a created power cannot confer grace of itself. -/
theorem no_created_agent_principally_causes_participation_in_divine_nature
    {A : Type}
    (created canCommunicateDivineNature causesGracePrincipally : A → Prop)
    (a : A)
    (creature : created a)
    (limit : ∀ x, created x → ¬ canCommunicateDivineNature x)
    (proportion : ∀ x, causesGracePrincipally x → canCommunicateDivineNature x) :
    ¬ causesGracePrincipally a := fun h => limit a creature (proportion a h)

/-- I-II.112.2. The person preparing for habitual grace acts freely under an antecedent divine movement. -/
theorem preparation_can_be_both_free_and_divinely_moved
    {A : Type}
    (prepares freelyActs turnsToGod divinelyMoved : A → Prop)
    (a : A)
    (preparation : prepares a)
    (will : ∀ x, prepares x → freelyActs x)
    (conversion : ∀ x, prepares x → turnsToGod x)
    (mover : ∀ x, turnsToGod x → divinelyMoved x) :
    freelyActs a ∧ divinelyMoved a := ⟨will a preparation, Aquinas.MoralNeedForGrace.preparation_for_grace_itself_requires_divine_motion prepares turnsToGod divinelyMoved a preparation conversion mover⟩

/-- I-II.112.3. Aquinas distinguishes the certainty of the divine intention from coercion of a will moved according to its own nature. -/
theorem an_infallibly_intended_gift_need_not_be_coerced
    {A : Type}
    (intendedGift receives free coercion : A → Prop)
    (a : A)
    (intention : intendedGift a)
    (efficacy : ∀ x, intendedGift x → receives x)
    (humanMode : free a)
    (contrary : ∀ x, coercion x → ¬ free x) :
    receives a ∧ ¬ coercion a := ⟨efficacy a intention, fun h => contrary a h humanMode⟩

/-- I-II.112.4. Different measures of participation do not require different ultimate objects. -/
theorem a_common_end_permits_diverse_measures_of_grace
    {P G D : Type}
    (endOf : P → G)
    (measure : P → D)
    (a b : P)
    (oneEnd : endOf a = endOf b)
    (differentGifts : measure a ≠ measure b) :
    ¬ (∀ x y, endOf x = endOf y → measure x = measure y) := fun h => differentGifts (h a b oneEnd)

/-- I-II.112.5. A person can have an experiential sign including absence of a known grave fault while lacking certain knowledge of the state of grace. -/
theorem ordinary_signs_of_grace_are_not_infallible_self_knowledge
    {A : Type}
    (sign knowsPrinciple ordinaryCertainty : A → Prop)
    (a : A)
    (experience : sign a)
    (hidden : ¬ knowsPrinciple a)
    (demonstration : ∀ x, ordinaryCertainty x → knowsPrinciple x) :
    sign a ∧ ¬ ordinaryCertainty a := ⟨experience, fun h => hidden (demonstration a h)⟩

end Aquinas.MoralCauseOfGrace
