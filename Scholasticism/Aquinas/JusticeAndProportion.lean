import Scholasticism.Aquinas.JusticeAndJudgment

namespace Aquinas.JusticeAndProportion

/-- II-II.61.1, co.. The direction from a common stock to an individual differs from the direction between two individuals, identifying two offices of particular justice. -/
theorem distribution_and_exchange_have_different_directions_between_part_and_whole
    {R G : Type}
    (origin : R → G)
    (distribution exchange : R)
    (commonStock privateHolding : G)
    (whole : origin distribution = commonStock)
    (part : origin exchange = privateHolding)
    (distinction : commonStock ≠ privateHolding) :
    distribution ≠ exchange := fun h => distinction (whole.symm.trans ((congrArg origin h).trans part))


/-- Cross multiplication expresses the distributive proportion without
assigning a standard of political desert. -/
def Proportionate (weightA weightB shareA shareB : Nat) : Prop :=
  shareA * weightB = shareB * weightA

/-- II-II.61.2, co. With worth weights two and one, shares four and two are proportional, while the source’s exchange example restores holdings of six and four to five each. -/
theorem proportionate_distribution_and_equalizing_repayment_use_different_measures :
    Proportionate 2 1 4 2 ∧ ¬ JusticeAndRight.MeetsDue 4 2 ∧
      JusticeAndRight.MeetsDue 5 (6 - 1) ∧ JusticeAndRight.MeetsDue 5 (4 + 1) := by
  simp [Proportionate, JusticeAndRight.MeetsDue]

/-- II-II.61.3, co.. Common matter does not erase the special form of a distribution from a whole and an exchange between persons. -/
theorem the_same_external_good_can_be_distributed_or_exchanged
    {A G R : Type}
    (goodIn : A → G)
    (relation : A → R)
    (distribution exchange : A)
    (sameGood : goodIn distribution = goodIn exchange)
    (differentRelation : relation distribution ≠ relation exchange) :
    ¬ (∀ x y, goodIn x = goodIn y → relation x = relation y) := fun h => differentRelation (h distribution exchange sameGood)

/-- II-II.61.4, co.. Aquinas’s discussion of reciprocal exchange uses a common measure to compare goods that differ in kind. -/
theorem different_things_can_be_equalized_in_exchange_by_a_common_measure
    {G M : Type}
    (valueInMoney : G → M)
    (first second : G)
    (goods : first ≠ second)
    (equivalent : valueInMoney first = valueInMoney second) :
    ¬ (∀ a b, valueInMoney a = valueInMoney b → a = b) := fun h => goods (h first second equivalent)

end Aquinas.JusticeAndProportion
