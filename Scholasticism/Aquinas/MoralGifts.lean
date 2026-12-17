import Scholasticism.Aquinas.MoralVirtuesInGlory

namespace Aquinas.MoralGifts

/-- I-II.68.1. Disposition to follow divine inspiration and disposition under rational direction take their species from different moving principles. -/
theorem distinct_movers_explain_the_distinction_of_gifts
    {H P : Type}
    (mover : H → P)
    (gift virtue : H)
    (spirit reason : P)
    (inspiration : mover gift = spirit)
    (deliberation : mover virtue = reason)
    (distinct : spirit ≠ reason) :
    gift ≠ virtue := fun eq => distinct (inspiration.symm.trans ((congrArg mover eq).trans deliberation))

/-- I-II.68.2. Reaching the supernatural inheritance presupposes divine leading and the disposition for receiving it. -/
theorem divine_leading_requires_receptivity_to_the_spirit
    {A : Type}
    (inherits led receptive : A → Prop)
    (a : A)
    (destination : inherits a)
    (witness : ∀ x, inherits x → led x)
    (disposition : ∀ x, led x → receptive x) :
    receptive a := disposition a (witness a destination)

/-- I-II.68.3. Readiness to follow the divine mover is compared with the stable disposition of appetite to follow reason. -/
theorem the_gifts_are_stable_dispositions
    {H : Type}
    (gift lastingReadiness habit : H → Prop)
    (h : H)
    (given : gift h)
    (disposition : ∀ x, gift x → lastingReadiness x)
    (principle : ∀ x, lastingReadiness x → habit x) :
    habit h := principle h (disposition h given)

inductive Gift where
  | understanding | counsel | wisdom | knowledge | piety | fortitude | fear
  deriving DecidableEq
inductive Office where
  | speculativeApprehension | practicalInquiry | speculativeJudgment | practicalJudgment
  | dutyToOthers | firmnessInDanger | restraintOfDesire
  deriving DecidableEq

def giftFor : Office → Gift
  | .speculativeApprehension => .understanding
  | .practicalInquiry => .counsel
  | .speculativeJudgment => .wisdom
  | .practicalJudgment => .knowledge
  | .dutyToOthers => .piety
  | .firmnessInDanger => .fortitude
  | .restraintOfDesire => .fear

/-- I-II.68.4. Each of the seven gifts is assigned a distinct office. -/
theorem seven_gifts_have_distinct_offices (x y : Office) (h : giftFor x = giftFor y) :
    x = y := by
  cases x <;> cases y <;> cases h <;> rfl

/-- I-II.68.5. Indwelling through charity connects different dispositions for obeying the same Spirit. -/
theorem gifts_are_connected_through_charity
    {A G : Type}
    (hasGift : A → G → Prop)
    (charity indwelling : A → Prop)
    (a : A)
    (g : G)
    (given : hasGift a g)
    (unity : ∀ x u, hasGift x u → charity x)
    (presence : ∀ x, charity x → indwelling x)
    (powers : ∀ x u, indwelling x → hasGift x u) :
    ∀ u, hasGift a u := fun u => powers a u (presence a (unity a g given))

/-- I-II.68.6. Complete subjection to God retains receptivity to the Spirit as the earthly matter of operation passes away. -/
theorem the_essence_of_a_gift_remains_in_glory
    {A : Type}
    (subjectToGod followsSpirit earthlyMaterial : A → Prop)
    (blessed : A)
    (consummation : subjectToGod blessed)
    (direction : ∀ x, subjectToGod x → followsSpirit x)
    (change : ¬ earthlyMaterial blessed) :
    followsSpirit blessed ∧ ¬ earthlyMaterial blessed := ⟨direction blessed consummation, change⟩

/-- I-II.68.7. Piety precedes fortitude by dignity of its office but fortitude treats more difficult matter. -/
theorem ranking_by_difficulty_can_reverse_ranking_by_office
    {G : Type}
    (higherOffice harderMatter : G → G → Prop)
    (piety fortitude : G)
    (office : higherOffice piety fortitude)
    (difficulty : harderMatter fortitude piety)
    (asymmetry : ∀ x y, harderMatter x y → ¬ harderMatter y x) :
    ¬ (∀ x y, higherOffice x y → harderMatter x y) := fun h => asymmetry fortitude piety difficulty (h piety fortitude office)

/-- I-II.68.8. Theological virtues unite to God as principle and gifts dispose powers for the higher mover. -/
theorem gifts_are_intermediate_in_two_comparisons
    {H : Type}
    (unitesToMover fitsHigherMover followsReason : H → Prop)
    (superior : H → H → Prop)
    (theology gift acquired : H)
    (union : unitesToMover theology)
    (disposition : fitsHigherMover gift)
    (direction : followsReason acquired)
    (precedence : ∀ x y, unitesToMover x → fitsHigherMover y → superior x y)
    (elevation : ∀ x y, fitsHigherMover x → followsReason y → superior x y) :
    superior theology gift ∧ superior gift acquired := ⟨precedence theology gift union disposition, elevation gift acquired disposition direction⟩

end Aquinas.MoralGifts
