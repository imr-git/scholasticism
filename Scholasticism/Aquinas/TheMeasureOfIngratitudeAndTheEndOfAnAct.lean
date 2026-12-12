import Scholasticism.Aquinas.IngratitudeAndReturn
import Scholasticism.Aquinas.TheRationalPrincipleAndTheSpeciesOfTheAct
import Scholasticism.Aquinas.TheFormOfABenefitAndFourWaysOfOpposingIt

namespace Aquinas.TheMeasureOfIngratitudeAndTheEndOfAnAct

/-- III.88.3, arg. 1. The objection passes from earlier debt to the magnitude of remission, then to ingratitude and resulting liability. Representing each step by equality exposes the middle identification at issue. -/
theorem the_claim_of_equal_new_and_old_debt_requires_equality_at_every_step_from_the_size_of_the_pardon
    {W : Type}
    (former gift ingratitude present : W)
    (remission : gift = former)
    (identification : ingratitude = gift)
    (sanction : present = ingratitude) :
    present = former := sanction.trans (identification.trans remission)

/-- III.88.3, ad 1. For a pardon of fixed magnitude, differing disrespect or offenses against the benefactor can lead to different resulting aggravations. A measure determined by the gift alone cannot distinguish these cases. -/
theorem two_recipients_of_one_gift_can_incur_unequal_aggravation_if_they_show_unequal_contempt
    {R G W : Type}
    (one other : R)
    (benefit : R → G)
    (burden : R → W)
    (sameGift : benefit one = benefit other)
    (differentOffenses : burden one ≠ burden other) :
    ¬ (∃ k : G → W, ∀ p, burden p = k (benefit p)) := by
  rintro ⟨k,h⟩
  exact differentOffenses ((h one).trans ((congrArg k sameGift).trans (h other).symm))

/-- III.88.3, arg. 2. The civil example supposes some ingratitude can bring back the former servitude. The objection then transfers at least that measure to an offense against God by an additional a fortiori premise. -/
theorem the_inference_from_a_freed_servants_case_needs_a_comparison_principle_for_the_resulting_liability
    {C : Type}
    (human divine : C)
    (graver incurred former : C → Prop)
    (exampleCase : incurred human ∧ former human)
    (greater : graver divine)
    (transfer : ∀ c, incurred human → former human → graver c → former c) :
    former divine := transfer _ exampleCase.1 exampleCase.2 greater

/-- III.88.3, ad 2. Aquinas limits the civil analogy to some grave ingratitude. If a lighter wrong is possible and renewed servitude requires a grave wrong, the proposed unrestricted rule fails. -/
theorem a_gravity_condition_in_the_freed_persons_case_prevents_extending_the_example_to_every_ingratitude
    {A : Type}
    (slight : A)
    (ungrateful grave losesFreedom : A → Prop)
    (concrete : ungrateful slight ∧ ¬ grave slight)
    (restriction : ∀ a, losesFreedom a → grave a) :
    ungrateful slight ∧ ¬ losesFreedom slight ∧ ¬ (∀ a, ungrateful a → losesFreedom a) := by
  have excluded : ¬ losesFreedom slight := fun h => concrete.2 (restriction _ h)
  exact ⟨concrete.1,excluded,fun all => excluded (all _ concrete.1)⟩

/-- III.88.3, arg. 3. The demand for the entire debt in Matthew 18 yields strict equality with the old debt only if the parabolic whole is assigned that numerical meaning. -/
theorem reading_the_whole_debt_in_matthew_as_the_selfsame_measure_yields_the_objections_equality
    {W : Type}
    (demanded old newDebt : W)
    (universalDemand : newDebt = demanded)
    (literalIdentity : demanded = old) :
    newDebt = old := universalDemand.trans literalIdentity

/-- III.88.3, s. c.. Deuteronomy 25 gives proportion to the offense as the normative measure. On the supposition that a later fault is lighter and the measure preserves that comparison, its liability differs from the old one. -/
theorem proportion_to_the_current_wrong_can_yield_a_lighter_liability_than_that_of_a_former_wrong
    {A : Type}
    (later former : A)
    (lighter : A → A → Prop)
    (due : A → Nat)
    (less : lighter later former)
    (measure : ∀ a c, lighter a c → due a < due c) :
    due later ≠ due former := Aquinas.Tertia.the_measure_of_later_ingratitude_need_not_equal_the_entire_earlier_debt (due former) (due later) (measure _ _ less)

/-- III.88.3, co.. Holding the later offense fixed, a larger previous benefit intensifies ingratitude. Holding the benefit fixed, unequal offenses can produce unequal aggravations. The second comparison rules out every function of the earlier benefit alone. -/
theorem proportional_growth_with_a_larger_gift_and_variation_at_the_same_gift_exclude_an_absolute_measure_from_the_prior_debt_alone
    {G C : Type}
    (small large : G)
    (slight serious : C)
    (due : G → C → Nat)
    (greaterGift : G → G → Prop)
    (gifts : greaterGift large small)
    (fixedOffense : ∀ a c x, greaterGift a c → due c x < due a x)
    (unequal : due small slight ≠ due small serious) :
    due small slight < due large slight ∧ ¬ (∃ k : G → Nat, ∀ a x, due a x = k a) := by
  refine ⟨fixedOffense _ _ _ gifts,?_⟩
  rintro ⟨k,h⟩
  exact unequal ((h small slight).trans (h small serious).symm)

/-- III.88.3, ad 3. Matthew’s whole debt supplies the whole earlier benefit on which subsequent ingratitude bears. Its inclusion as a measure of comparison can coexist with a different present debt. -/
theorem the_whole_debt_can_enter_the_comparison_even_when_the_amount_demanded_differs_from_its_old_value
    {D : Type}
    (old : D)
    (considered : D → Prop)
    (dueBefore dueNow : D → Nat)
    (entire : considered old)
    (later : dueNow old < dueBefore old) :
    considered old ∧ ¬ (∀ d, considered d → dueNow d = dueBefore d) := ⟨entire,fun h => Nat.ne_of_lt later (h _ entire)⟩

/-- III.88.4, arg. 1. The objection locates giving thanks in reciprocity under justice. An act deliberately violating the debt of gratitude thereby opposes a virtue and is a moral fault. -/
theorem reciprocity_under_justice_can_specify_the_object_of_an_ungrateful_refusal
    {A : Type}
    (refusal : A)
    (violates opposes faulty : A → Prop)
    (neglect : violates refusal)
    (justice : ∀ a, violates a → opposes a)
    (vice : ∀ a, opposes a → faulty a) :
    violates refusal ∧ faulty refusal := ⟨neglect,Aquinas.IngratitudeAndReturn.a_violation_of_the_debt_of_gratitude_can_be_a_moral_fault violates opposes faulty justice vice _ neglect⟩

/-- III.88.4, arg. 2. The objection assigns a specific virtue to grateful return and an opposite vice to deliberate refusal. Its conclusion concerns opposition by the object proper to gratitude. -/
theorem ciceros_distinct_virtue_of_gratitude_can_specify_the_vice_which_deliberately_opposes_it
    {V : Type}
    (gratitude refusal : V)
    (specialVirtue specialVice : V → Prop)
    (opposed : V → V → Prop)
    (gratitudeIsVirtue : specialVirtue gratitude)
    (contrary : opposed refusal gratitude)
    (opposition : ∀ a v, opposed a v → specialVirtue v → specialVice a) :
    specialVice refusal := opposition _ _ contrary gratitudeIsVirtue

/-- III.88.4, arg. 3. The objection treats the special return of prior faults as an effect of ingratitude and transfers that specificity to its cause. -/
theorem reasoning_back_from_an_effect_of_ingratitude_depends_on_taking_that_effect_as_specific
    {C E : Type}
    (ingratitude : C)
    (returnOfDebt : E)
    (causes : C → E → Prop)
    (specificCause : C → Prop)
    (properEffect : E → Prop)
    (impact : causes ingratitude returnOfDebt)
    (distinctEffect : properEffect returnOfDebt)
    (principle : ∀ c e, causes c e → properEffect e → specificCause c) :
    specificCause ingratitude := principle _ _ impact distinctEffect

/-- III.88.4, s. c.. A grave act directed toward another purpose is still performed after a benefit; as III.88.4 distinguishes, general ingratitude accompanies it even where specific contempt was absent. -/
theorem ingratitude_consequent_upon_every_mortal_fault_is_more_extensive_than_intended_contempt
    {A : Type}
    (deed : A)
    (afterBenefit aimsAtContempt commonIngratitude specialIngratitude : A → Prop)
    (benefit : afterBenefit deed)
    (differentPurpose : ¬ aimsAtContempt deed)
    (commonRule : ∀ a, afterBenefit a → commonIngratitude a)
    (specialRule : ∀ a, specialIngratitude a → aimsAtContempt a) :
    commonIngratitude deed ∧ ¬ specialIngratitude deed := Aquinas.Tertia.a_general_circumstance_of_ingratitude_need_not_be_a_separately_intended_contempt A deed afterBenefit aimsAtContempt commonIngratitude specialIngratitude benefit differentPurpose commonRule specialRule

/-- III.88.4, co.. The adulterer pursuing theft illustrates the ordering by intention from I–II.18.6. The Latin distinguishes universal disregard of a precept in a fault from the false generalization that every fault proceeds from intended contempt. -/
theorem the_principal_aim_can_differ_from_the_exterior_fault_and_disregard_for_a_precept_can_accompany_an_act_without_being_its_motive
    {A F : Type}
    (deed : A)
    (outward intended : F)
    (byObject byPurpose principal : A → F)
    (sinful disregards aimsAtContempt : A → Prop)
    (means : byObject deed = outward)
    (aim : byPurpose deed = intended)
    (ordering : ∀ a, principal a = byPurpose a)
    (differs : outward ≠ intended)
    (concrete : sinful deed ∧ ¬ aimsAtContempt deed)
    (commands : ∀ a, sinful a → disregards a) :
    (principal deed = intended ∧ byObject deed ≠ principal deed) ∧ (disregards deed ∧ ¬ (∀ a, sinful a → aimsAtContempt a)) := ⟨Aquinas.TheRationalPrincipleAndTheSpeciesOfTheAct.the_outward_fault_remains_when_the_agent_is_named_principally_from_another_aim deed outward intended byObject byPurpose principal means aim ordering differs,commands _ concrete.1,fun h => concrete.2 (h _ concrete.1)⟩

/-- III.88.4, ad 1. The collective reply restricts the first three arguments to ingratitude considered in its own species and the counterauthority to the common circumstance. There can be an act in the first class and another exhibiting only the circumstance. -/
theorem the_positive_case_of_contempt_and_a_counterexample_to_its_universality_can_both_hold
    {A : Type}
    (deliberate other : A)
    (aims common specific : A → Prop)
    (cases : aims deliberate ∧ common other ∧ ¬ aims other)
    (specification : ∀ a, specific a ↔ aims a) :
    (∃ a, specific a) ∧ (∃ a, common a ∧ ¬ specific a) := ⟨⟨deliberate,(specification _).2 cases.1⟩,⟨other,cases.2.1,fun h => cases.2.2 ((specification _).1 h)⟩⟩

end Aquinas.TheMeasureOfIngratitudeAndTheEndOfAnAct
