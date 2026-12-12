import Scholasticism.Aquinas.MoralVenialEffects

namespace Aquinas.MoralLaw

/-- I-II.90.1. Reason orders action to an end and so supplies the measure by which law directs human acts. -/
theorem law_as_a_measure_belongs_to_reason
    {L : Type}
    (law measuresActs ordersToEnd rational : L → Prop)
    (l : L)
    (ordinance : law l)
    (ruleOfAction : ∀ x, law x → measuresActs x)
    (practical : ∀ x, measuresActs x → ordersToEnd x)
    (faculty : ∀ x, ordersToEnd x → rational x) :
    rational l := faculty l (practical l (ruleOfAction l ordinance))

/-- I-II.90.2. A particular prescription derives legal force from its ordering to the common end. -/
theorem particular_laws_receive_their_character_from_the_common_good
    {L : Type}
    (particularLaw participatesInCommonEnd commonGood : L → Prop)
    (l : L)
    (precept : particularLaw l)
    (whole : ∀ x, particularLaw x → participatesInCommonEnd x)
    (endOfLaw : ∀ x, participatesInCommonEnd x → commonGood x) :
    commonGood l := endOfLaw l (whole l precept)

/-- I-II.90.3. Ordering to the common end falls to the whole community or to someone entrusted with its care. -/
theorem legislation_belongs_to_the_community_or_its_custodian
    {A : Type}
    (makesLaw ordersCommunity wholeCommunity custodian : A → Prop)
    (a : A)
    (legislates : makesLaw a)
    (commonGood : ∀ x, makesLaw x → ordersCommunity x)
    (authority : ∀ x, ordersCommunity x → wholeCommunity x ∨ custodian x) :
    wholeCommunity a ∨ custodian a := authority a (commonGood a legislates)

/-- The four elements in Aquinas's stated definition. -/
structure Ordinance where
  rational : Prop
  forCommonGood : Prop
  byCustodian : Prop
  promulgated : Prop

def IsLaw (o : Ordinance) : Prop :=
  o.rational ∧ o.forCommonGood ∧ o.byCustodian ∧ o.promulgated

/-- I-II.90.4. Even an authorized rational ordinance for the common
good still needs promulgation to satisfy the definition. -/
theorem promulgation_is_required (o : Ordinance) (r : o.rational)
    (g : o.forCommonGood) (c : o.byCustodian) :
    IsLaw o ↔ o.promulgated :=
  ⟨fun h => h.2.2.2, fun p => ⟨r, g, c, p⟩⟩

end Aquinas.MoralLaw
