import Scholasticism.Aquinas.EquityAndTheLetter

namespace Aquinas.FilialPietyAndBeatitude

/-- II-II.121.1, co.. Aquinas reads Romans 8 on adoption through a disposition making the person responsive to the Spirit’s motion. -/
theorem filial_reverence_moved_by_the_spirit_falls_under_the_account_of_a_gift
    {A : Type}
    (filialReverenceBySpirit responsiveToSpirit exemplifiesGift : A → Prop)
    (worship : A)
    (adoption : filialReverenceBySpirit worship)
    (motion : ∀ a, filialReverenceBySpirit a → responsiveToSpirit a)
    (gift : ∀ a, responsiveToSpirit a → exemplifiesGift a) :
    exemplifiesGift worship := gift worship (motion worship adoption)

/-- II-II.121.2, co.. Aquinas distinguishes Augustine’s ordering of the beatitudes from likeness of object and assigns meekness an indirect relation to piety. -/
theorem a_beatitude_can_suit_piety_by_removing_an_obstacle
    {A : Type}
    (removesObstacleToPiety assistsPiety hasPietysImmediateObject : A → Prop)
    (meekness : A)
    (moderates : removesObstacleToPiety meekness)
    (support : ∀ a, removesObstacleToPiety a → assistsPiety a)
    (distinct : ¬ hasPietysImmediateObject meekness) :
    ∃ a, assistsPiety a ∧ ¬ hasPietysImmediateObject a := ⟨meekness, support meekness moderates, distinct⟩

end Aquinas.FilialPietyAndBeatitude
