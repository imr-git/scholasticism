import Scholasticism.Aquinas.ThePriestAndTheOffering

namespace Aquinas.ExpiationAndThePriestsPrayer

/-- III.22.3 arg. 1 and ad 1. The Ephesian premise identifies the priest with the Word. Isaiah’s restriction on principal remission leaves instrumental efficacy open. -/
theorem one_person_can_exercise_a_human_office_with_power_derived_from_the_divinity {Person : Type}
    (word priest : Person)
    (principalPower humanOffering effective : Person → Prop)
    (onePerson : priest = word)
    (isaiah : principalPower word)
    (humanity : humanOffering priest)
    (instrument : ∀ p, humanOffering p → principalPower p → effective p) :
    (principalPower priest ∧ humanOffering priest) ∧ effective priest := by
  have power : principalPower priest := onePerson ▸ isaiah
  exact ⟨⟨power, humanity⟩, instrument priest humanity power⟩

/-- III.22.3 ad 1. Augustine distinguishes recipient, offerer, gift, and beneficiaries. Numerical identity in one pair of roles does not identify the beneficiaries with the offerer. -/
theorem the_offerers_identity_with_the_victim_leaves_the_beneficiaries_united_in_the_mediator {Person : Type}
    (offerer victim recipient disciple : Person)
    (oneWith gathers : Person → Person → Prop)
    (selfGift : offerer = victim)
    (unity : oneWith offerer recipient)
    (fruit : gathers offerer disciple)
    (other : disciple ≠ offerer) :
    oneWith victim recipient ∧ gathers victim disciple ∧ disciple ≠ victim := by
  cases selfGift
  exact ⟨unity, fruit, other⟩

/-- III.22.3 arg. 2 and ad 2. Distinguish a nonparticipant needing conversion from a participant who subsequently turns aside. -/
theorem ongoing_petitions_for_participation_or_return_need_not_imply_an_insufficient_oblation {Person : Type}
    (unwilling lapsed : Person)
    (participated turnsAway needsPrayer : Person → Prop)
    (sufficient : Prop)
    (power : sufficient)
    (outside : ¬ participated unwilling)
    (later : participated lapsed ∧ turnsAway lapsed)
    (conversion : ∀ p, ¬ participated p → needsPrayer p)
    (returning : ∀ p, participated p → turnsAway p → needsPrayer p) :
    needsPrayer unwilling ∧ needsPrayer lapsed ∧ ¬ ((∃ p, needsPrayer p) → ¬ sufficient) := by
  exact ⟨conversion unwilling outside, returning lapsed later.1 later.2,
    fun exclusive => exclusive ⟨unwilling, conversion unwilling outside⟩ power⟩

/-- III.22.3 arg. 3 and ad 3. Leviticus lists offerings for particular faults. Numbers supplies a lamb for both daily times. John interprets the lamb’s signification. -/
theorem the_daily_lamb_and_the_particular_sin_offerings_have_different_liturgical_scopes {Offering Time : Type}
    (morning evening : Time)
    (lamb specified : Offering)
    (daily : Offering → Time → Prop)
    (forParticular signifiesExpiation : Offering → Prop)
    (times : morning ≠ evening)
    (numbers : daily lamb morning ∧ daily lamb evening)
    (leviticus : forParticular specified)
    (distinct : specified ≠ lamb)
    (john : signifiesExpiation lamb) :
    (∃ x, daily x morning ∧ daily x evening ∧ signifiesExpiation x) ∧ (morning ≠ evening ∧ forParticular specified) ∧ ¬ (∀ x, signifiesExpiation x → x = specified) := by
  exact ⟨⟨lamb, numbers.1, numbers.2, john⟩, ⟨times, leviticus⟩,
    fun exclusive => distinct (exclusive lamb john).symm⟩

/-- III.22.3 s.c. and co. Hebrews’ dead works are read as sins. Grace turns the heart, and satisfaction discharges what remission of guilt alone leaves open. -/
theorem cleansing_from_dead_works_and_satisfaction_for_debt_address_different_elements_of_fault {Person : Type}
    (p : Person)
    (returned guilt due requiresSatisfaction discharged cleansedOfDeadWorks : Person → Prop)
    (grace : returned p)
    (remission : ∀ x, returned x → ¬ guilt x)
    (debt : due p)
    (orderRule : ∀ x, due x → requiresSatisfaction x)
    (satisfaction : ∀ x, requiresSatisfaction x → discharged x)
    (hebrews : cleansedOfDeadWorks p) :
    cleansedOfDeadWorks p ∧ ¬ guilt p ∧ discharged p := by
  exact ⟨hebrews, Aquinas.PriesthoodOfChrist.full_expiation_addresses_both_stain_and_debt p returned guilt due requiresSatisfaction discharged grace remission debt orderRule satisfaction⟩

/-- III.22.4 arg. 1 and ad 1. James makes prayer common to the faithful. Hebrews locates this particular prayer within the priesthood and concerns deliverance from death. -/
theorem a_prayer_for_ones_own_deliverance_can_be_priestly_without_being_personal_expiation {Person : Type}
    (christ other : Person)
    (prays priestly deliverance guilty personalSatisfaction : Person → Prop)
    (commonPrayer : prays other ∧ ¬ priestly other)
    (hebrews : priestly christ ∧ prays christ ∧ deliverance christ)
    (sinless : ¬ guilty christ)
    (expiation : ∀ x, personalSatisfaction x → guilty x) :
    (¬ (∀ x, prays x → priestly x)) ∧ (priestly christ ∧ prays christ ∧ deliverance christ) ∧ ¬ personalSatisfaction christ := by
  exact ⟨fun all => commonPrayer.2 (all other commonPrayer.1), hebrews, fun h => sinless (expiation christ h)⟩

/-- III.22.4 arg. 2, s.c. and ad 2. The reward of humble charity is possible in a sinless offerer. The Ephesian premise rules out personal expiation. -/
theorem the_devotion_of_the_offerer_and_satisfaction_for_personal_fault_have_distinct_conditions {Person : Type}
    (christ : Person)
    (devout bodilyReward sinful needsExpiation : Person → Prop)
    (charity : devout christ)
    (merit : ∀ p, devout p → bodilyReward p)
    (innocent : ¬ sinful christ)
    (requiresFault : ∀ p, needsExpiation p → sinful p) :
     bodilyReward christ ∧ ¬ needsExpiation christ ∧ ¬ (∀ p, bodilyReward p → needsExpiation p) := by
  have reward := merit christ charity
  have no : ¬ needsExpiation christ := fun h => innocent (requiresFault christ h)
  exact ⟨reward, no, fun all => no (all christ reward)⟩

/-- III.22.4 arg. 3, co. and ad 3. The Levitical priest needs satisfaction; the antitype has direct access to God while interceding for others. -/
theorem the_priest_prefigured_by_the_legal_offering_can_give_what_he_does_not_himself_need {Person : Type}
    (legal christ disciple : Person)
    (direct benefits needs : Person → Prop)
    (mediates figures : Person → Person → Prop)
    (legalNeed : needs legal)
    (figure : figures legal christ)
    (access : direct christ)
    (condition : ∀ p, needs p → ¬ direct p)
    (work : mediates christ disciple)
    (fruit : ∀ p q, mediates p q → benefits q) :
    (¬ needs christ ∧ benefits disciple) ∧ ¬ (∀ x y, figures x y → needs x → needs y) := by
  obtain ⟨no, givenBenefit⟩ := Aquinas.PriesthoodOfChrist.mediating_for_another_does_not_imply_needing_a_mediator christ disciple direct benefits needs mediates access condition work fruit
  exact ⟨⟨no, givenBenefit⟩, fun transfer => no (transfer legal christ figure legalNeed)⟩

/-- III.22.4 co. First agency excludes reception within the very same order. A legal figure and an agent acting in the source’s person can both depend on this source. -/
theorem the_source_of_a_priestly_order_can_be_the_principle_of_other_priests_without_receiving_from_them {Person : Type}
    (source legal minister : Person)
    (figures inPerson receivesFrom : Person → Person → Prop)
    (figureGiven : figures legal source)
    (ministerial : inPerson minister source)
    (derivation : ∀ p q, inPerson p q → receivesFrom p q)
    (firstInOrder : ∀ p, ¬ receivesFrom source p) :
    figures legal source ∧ receivesFrom minister source ∧ ¬ receivesFrom source minister ∧ minister ≠ source := by
  have given := derivation minister source ministerial
  exact ⟨figureGiven, given, firstInOrder minister, fun eq => firstInOrder source (eq ▸ given)⟩

end Aquinas.ExpiationAndThePriestsPrayer
