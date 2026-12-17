import Scholasticism.Aquinas.MoralSinSpecies

namespace Aquinas.MoralSinGravity

/-- I-II.73.1. The chosen ends of distinct vices can conflict, unlike the common rational measure of the virtues. -/
theorem two_vices_can_tend_to_incompatible_objects
    {A : Type}
    (pursues hoards squanders : A → Prop)
    (a : A)
    (avarice : pursues a ∧ hoards a)
    (contrary : ∀ x, hoards x → ¬ squanders x) :
    ¬ (∀ x, pursues x → squanders x) := fun h => contrary a avarice.2 (h a avarice.1)

/-- I-II.73.2. A partial privation admits differences of degree.
This numerical instance models departures from a common measure. -/
theorem partial_privation_can_differ_in_degree :
    ∃ due first second : Nat, 0 < first ∧ first < second ∧ second < due ∧ due - second < due - first := by
  exact ⟨3, 1, 2, by decide⟩

/-- I-II.73.3. A fault damaging the person directly concerns a more principal good than a fault damaging external possessions alone. -/
theorem the_goods_harmed_supply_a_primary_comparison
    {A G : Type}
    (harms : A → G)
    (morePrincipal : G → G → Prop)
    (graver : A → A → Prop)
    (bodilyInjury theft : A)
    (goods : morePrincipal (harms bodilyInjury) (harms theft))
    (measure : ∀ x y, morePrincipal (harms x) (harms y) → graver x y) :
    graver bodilyInjury theft := measure bodilyInjury theft goods

/-- I-II.73.4. A virtue that forestalls even steps toward its contrary can exclude a lesser fault without taking it as its primary contrary. -/
theorem a_greater_virtue_can_exclude_a_lesser_fault
    {V A : Type}
    (checks : V → A → Prop)
    (leadsTo : A → A → Prop)
    (forestalls : V → Prop)
    (v : V)
    (firstFault contrary : A)
    (guard : forestalls v)
    (inclination : leadsTo firstFault contrary)
    (scopeRule : ∀ h x y, forestalls h → leadsTo x y → checks h x) :
    checks v firstFault := scopeRule v firstFault contrary guard inclination

/-- I-II.73.5. A stronger antecedent bodily impulse can reduce voluntary control and so reduce imputation, other things equal. -/
theorem the_strength_of_impulse_can_mitigate_culpability
    {A : Type}
    (greaterPressure lessControl lessCulpable : A → A → Prop)
    (bodily spiritual : A)
    (impulse : greaterPressure bodily spiritual)
    (pressure : ∀ x y, greaterPressure x y → lessControl x y)
    (voluntary : ∀ x y, lessControl x y → lessCulpable x y) :
    lessCulpable bodily spiritual := voluntary bodily spiritual (pressure bodily spiritual impulse)

/-- I-II.73.6. The voluntary character of sin excludes an act wholly outside the agent’s control. -/
theorem complete_involuntariness_excludes_sin
    {A : Type}
    (culpable voluntary whollyInvoluntary : A → Prop)
    (a : A)
    (force : whollyInvoluntary a)
    (control : ∀ x, whollyInvoluntary x → ¬ voluntary x)
    (imputation : ∀ x, culpable x → voluntary x) :
    ¬ culpable a := fun h => control a force (imputation a h)

/-- I-II.73.7. The amount taken aggravates a theft through its effect on an already disordered relation to another’s property. -/
theorem quantity_can_aggravate_an_existing_wrong
    {A : Type}
    (largerLoss graverTheft : A → A → Prop)
    (theft : A → Prop)
    (large small : A)
    (matter : theft large ∧ theft small)
    (amount : largerLoss large small)
    (damage : ∀ x y, theft x → theft y → largerLoss x y → graverTheft x y) :
    graverTheft large small := damage large small matter.1 matter.2 amount

/-- I-II.73.8. An accidental consequence outside both intention and foreseeable responsibility cannot aggravate by way of voluntariness. -/
theorem a_consequence_outside_intent_and_foresight_need_not_aggravate
    {A : Type}
    (intended foreseeable imputable aggravates : A → Prop)
    (consequence : A)
    (accident : ¬ intended consequence ∧ ¬ foreseeable consequence)
    (voluntary : ∀ x, imputable x → intended x ∨ foreseeable x)
    (measure : ∀ x, aggravates x → imputable x) :
    ¬ aggravates consequence := by
  intro h
  rcases voluntary consequence (measure consequence h) with hi | hf
  · exact accident.1 hi
  · exact accident.2 hf

/-- I-II.73.9. Wrong to a public representative can aggravate through the further harm done to the community. -/
theorem an_injury_can_extend_beyond_its_immediate_recipient
    {A : Type}
    (publicInjury harmsMany aggravating : A → Prop)
    (a : A)
    (office : publicInjury a)
    (effect : ∀ x, publicInjury x → harmsMany x)
    (extent : ∀ x, harmsMany x → aggravating x) :
    aggravating a := extent a (effect a office)

/-- I-II.73.10. A judge who violates the justice entrusted to that office adds breach of duty to deliberate wrongdoing. -/
theorem responsibility_of_office_can_aggravate_deliberate_fault
    {A : Type}
    (guardsJustice violatesJustice breachesOffice aggravated : A → Prop)
    (official : A)
    (trust : guardsJustice official)
    (deliberate : violatesJustice official)
    (conflict : ∀ x, guardsJustice x → violatesJustice x → breachesOffice x)
    (obligation : ∀ x, breachesOffice x → aggravated x) :
    aggravated official := obligation official (conflict official trust deliberate)

end Aquinas.MoralSinGravity
