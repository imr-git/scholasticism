import Scholasticism.Aquinas.HopePrecepts

namespace Aquinas.CharityAsFriendship


/-- Aquinas specifies the good held in common as well as reciprocal goodwill. -/
def FriendsThrough {P G : Type} (wellWishes : P → P → Prop)
    (shares : P → G → Prop) (g : G) (a b : P) : Prop :=
  wellWishes a b ∧ wellWishes b a ∧ shares a g ∧ shares b g

/-- II-II.23.1, co. On Paul’s witness to fellowship in the Son, divine communication of beatitude can ground reciprocal benevolence between God and the human person. -/
theorem reciprocity_and_communicated_beatitude_ground_friendship
    {P G : Type} (wishes : P → P → Prop) (shares : P → G → Prop)
    (communicates : P → P → G → Prop) (god human : P) (beatitude : G)
    (divineLove : wishes god human) (humanLove : wishes human god)
    (fellowship : communicates god human beatitude)
    (sharedGood : ∀ giver receiver g, communicates giver receiver g →
      shares giver g ∧ shares receiver g) :
    FriendsThrough wishes shares beatitude human god := by
  obtain ⟨divineGood, receivedGood⟩ := sharedGood god human beatitude fellowship
  exact ⟨humanLove, divineLove, receivedGood, divineGood⟩

/-- II-II.23.2, co.. Aquinas argues against a reading of Lombard by ruling out an account on which a person lacks the inward disposition rendering this act prompt and delightful. -/
theorem a_ready_supernatural_act_requires_an_intrinsic_inclination
    {A : Type}
    (promptAndDelightful hasIntrinsicPrinciple naturalPowerSuffices addedForm : A → Prop)
    (act : A)
    (readiness : promptAndDelightful act)
    (modeOfAction : ∀ a, promptAndDelightful a → hasIntrinsicPrinciple a)
    (alternatives : ∀ a, hasIntrinsicPrinciple a → naturalPowerSuffices a ∨ addedForm a)
    (supernatural : ¬ naturalPowerSuffices act) :
    addedForm act := (alternatives act (modeOfAction act readiness)).resolve_left supernatural

/-- II-II.23.3, co.. The rule of charity is reached by union with God, supplying the goodness of the act required of a virtue. -/
theorem union_with_the_divine_rule_meets_the_measure_of_virtue
    {V : Type}
    (unitesWithGod reachesRule goodOperation : V → Prop)
    (charity : V)
    (union : unitesWithGod charity)
    (measure : ∀ v, unitesWithGod v → reachesRule v)
    (goodness : ∀ v, reachesRule v → goodOperation v) :
    goodOperation charity := goodness charity (measure charity union)

/-- II-II.23.4, co.. Divine goodness considered as beatitude supplies a distinctive formal object that singles out charity from loves ordered to other goods. -/
theorem a_special_formal_good_distinguishes_charity_as_a_special_love
    {V G : Type}
    (objectOf : V → G)
    (charity other : V)
    (beatitude proximateGood : G)
    (divineLove : objectOf charity = beatitude)
    (otherLove : objectOf other = proximateGood)
    (objects : beatitude ≠ proximateGood) :
    charity ≠ other := fun h => objects (divineLove.symm.trans ((congrArg objectOf h).trans otherLove))

/-- II-II.23.5, co.. The two proposed criteria for distinguishing kinds of friendship agree in every case of charity, so they yield one formal kind. -/
theorem a_common_end_and_fellowship_leave_one_species_of_charity
    {F E C K : Type}
    (ultimate : F → E)
    (fellowship : F → C)
    (kind : F → K)
    (first second : F)
    (oneEnd : ultimate first = ultimate second)
    (oneFellowship : fellowship first = fellowship second)
    (criteria : ∀ x y, ultimate x = ultimate y → fellowship x = fellowship y → kind x = kind y) :
    kind first = kind second := criteria first second oneEnd oneFellowship

/-- II-II.23.6, co.. If adherence to the end itself outranks adherence through a received truth or an expected help, charity outranks each of the other theological virtues. -/
theorem immediate_union_underlies_the_precedence_of_charity
    {V : Type}
    (immediate mediated : V → Prop)
    (outranks : V → V → Prop)
    (charity faith hope : V)
    (union : immediate charity)
    (testimony : mediated faith)
    (assistance : mediated hope)
    (rank : ∀ v w, immediate v → mediated w → outranks v w) :
    outranks charity faith ∧ outranks charity hope := ⟨rank charity faith union testimony, rank charity hope union assistance⟩

/-- II-II.23.7, co.. Preserving the city can be a real good even where the virtue that pursues it lacks the order to the final good required for complete virtue. -/
theorem a_genuine_particular_good_can_fall_short_of_perfection
    {V : Type}
    (attainsTrueParticularGood orderedToEnd completeVirtue : V → Prop)
    (civic : V)
    (preservation : attainsTrueParticularGood civic)
    (limit : ¬ orderedToEnd civic)
    (completeness : ∀ v, completeVirtue v → orderedToEnd v) :
    attainsTrueParticularGood civic ∧ ¬ completeVirtue civic := ⟨preservation, fun h => limit (completeness civic h)⟩

/-- II-II.23.8, co.. Aquinas identifies charity’s formal contribution by the order it gives acts of other virtues to the final end. -/
theorem the_final_end_gives_form_to_acts_of_other_virtues
    {A E : Type}
    (directs : A → E → Prop)
    (moralFormFrom : A → E → Prop)
    (act : A)
    (finalGood : E)
    (charitysOrdering : directs act finalGood)
    (specification : ∀ a e, directs a e → moralFormFrom a e) :
    ∃ e, directs act e ∧ moralFormFrom act e := ⟨finalGood, charitysOrdering, specification act finalGood charitysOrdering⟩

end Aquinas.CharityAsFriendship
