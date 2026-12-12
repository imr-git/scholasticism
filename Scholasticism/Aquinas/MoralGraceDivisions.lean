import Scholasticism.Aquinas.MoralEssenceOfGrace

namespace Aquinas.MoralGraceDivisions

/-- I-II.111.1. A gift enabling one person to help another can have an end distinct from the sanctification of the bearer. -/
theorem a_gift_for_anothers_benefit_does_not_of_itself_justify_its_recipient
    {G P : Type}
    (bearer beneficiary : G → P)
    (sanctifiesBearerByOffice : G → Prop)
    (gift : G)
    (other : beneficiary gift ≠ bearer gift)
    (office : ∀ g, sanctifiesBearerByOffice g → beneficiary g = bearer g) :
    ¬ sanctifiesBearerByOffice gift := fun h => other (office gift h)

/-- I-II.111.2. Sanctifying the subject is the first effect of grace and supporting free meritorious operation is a further effect. -/
theorem one_habitual_gift_can_operate_and_cooperate_under_different_effects
    {G : Type}
    (heals supportsFreeWork operative cooperative : G → Prop)
    (grace : G)
    (effects : heals grace ∧ supportsFreeWork grace)
    (first : ∀ g, heals g → operative g)
    (second : ∀ g, supportsFreeWork g → cooperative g) :
    operative grace ∧ cooperative grace := ⟨first grace effects.1, second grace effects.2⟩

/-- I-II.111.3. An intermediate effect follows an earlier effect and precedes a later effect in the same ordered sequence. -/
theorem one_effect_can_be_prevenient_and_subsequent_relatively
    {E : Type}
    (precedes : E → E → Prop)
    (healing willing doing : E)
    (first : precedes healing willing)
    (second : precedes willing doing)
    (order : ∀ x y z, precedes x y → precedes y z → precedes x z) :
    precedes healing willing ∧ precedes willing doing ∧ precedes healing doing := ⟨first, second, order healing willing doing first second⟩

/-- I-II.111.4. A listener can require both an accessible language and the intelligible exposition of what it signifies. -/
theorem language_and_interpretation_answer_to_different_needs_of_instruction
    {A : Type}
    (comprehendsWords understandsSense receivesTeaching : A → Prop)
    (listener : A)
    (languageGift : comprehendsWords listener)
    (interpretation : understandsSense listener)
    (communication : ∀ x, comprehendsWords x → understandsSense x → receivesTeaching x) :
    receivesTeaching listener := communication listener languageGift interpretation

/-- I-II.111.5. Union with the ultimate end gives sanctifying grace precedence over gifts that prepare other people for that union. -/
theorem sanctifying_grace_has_priority_by_its_end
    {G : Type}
    (unites prepares : G → Prop)
    (higher : G → G → Prop)
    (sanctifying charismatic : G)
    (endAttained : unites sanctifying)
    (service : prepares charismatic)
    (priority : ∀ x y, unites x → prepares y → higher x y) :
    higher sanctifying charismatic := priority sanctifying charismatic endAttained service

end Aquinas.MoralGraceDivisions
