import Scholasticism.Aquinas.NaturalAcknowledgmentAndDeterminateOfferingsDisputed

namespace Aquinas.OfferingFirstFruitsAndTheObligationOfWorshipDisputed

/-- II-II.85.3, arg. 1. The objector takes Augustine’s broad sacrificial description of works for divine communion as covering acts whose immediate virtues differ. -/
theorem augustines_broad_sacrifice_includes_good_works_from_more_than_one_immediate_virtue
    {A V : Type}
    (broadSacrifice : A → Prop)
    (immediateVirtue : A → V)
    (alms worship : A)
    (first : broadSacrifice alms)
    (second : broadSacrifice worship)
    (distinct : immediateVirtue alms ≠ immediateVirtue worship) :
    ¬ (∀ a b, broadSacrifice a → broadSacrifice b → immediateVirtue a = immediateVirtue b) := fun h => distinct (h alms worship first second)

/-- II-II.85.3, arg. 2. The objector places bodily abstinence and giving goods to others under scriptural language of sacrifice. The two passages extend that language to different works. -/
theorem the_body_in_romans_and_shared_goods_in_hebrews_supply_distinct_material_instances_called_sacrifice
    {A K : Type}
    (calledSacrifice : A → Prop)
    (materialKind : A → K)
    (abstinence almsgiving : A)
    (romans : calledSacrifice abstinence)
    (hebrews : calledSacrifice almsgiving)
    (difference : materialKind abstinence ≠ materialKind almsgiving) :
    ∃ a b, calledSacrifice a ∧ calledSacrifice b ∧ materialKind a ≠ materialKind b := ⟨abstinence, almsgiving, romans, hebrews, difference⟩

/-- II-II.85.3, arg. 3. The objection ranges from devotion and prayer to tithes and first fruits. Its undifferentiated description as things given cannot by itself specify the strict ritual class. -/
theorem a_list_of_things_offered_does_not_identify_every_member_as_a_sacrifice_in_the_strict_sense
    {A : Type}
    (broadlyOffered strictSacrifice : A → Prop)
    (firstFruits : A)
    (offering : broadlyOffered firstFruits)
    (distinction : ¬ strictSacrifice firstFruits) :
    ¬ (∀ a, broadlyOffered a → strictSacrifice a) := fun h => distinction (h firstFruits offering)

/-- II-II.85.3, s. c.. The contrary appeals to the instructions at the beginning of Leviticus. The cited prescription concerns a particular branch of worship. -/
theorem the_separate_precepts_in_leviticus_specify_sacrificial_acts_under_a_particular_description
    {A : Type}
    (prescribedInLeviticus specifiedWorship : A → Prop)
    (sacrificialAct : A)
    (leviticus : prescribedInLeviticus sacrificialAct)
    (specification : ∀ a, prescribedInLeviticus a → specifiedWorship a) :
    ∃ a, prescribedInLeviticus a ∧ specifiedWorship a := ⟨sacrificialAct, leviticus, specification sacrificialAct leviticus⟩

/-- II-II.85.3, ad 1. The reply applies Augustine’s account of communion to a work’s end. The almsdeed still benefits the poor under its own proper description. -/
theorem a_work_of_another_virtue_can_receive_the_broad_description_sacrifice_through_its_intended_end
    {A : Type}
    (benefitsPoor referredToWorship broadlySacrificial : A → Prop)
    (gift : A)
    (need : benefitsPoor gift)
    (dedication : referredToWorship gift)
    (extended : ∀ a, referredToWorship a → broadlySacrificial a) :
    ∃ a, benefitsPoor a ∧ broadlySacrificial a := Aquinas.SacrificeAndSigns.an_almsdeed_can_fall_under_the_extended_use_of_sacrifice benefitsPoor referredToWorship broadlySacrificial gift need dedication extended

/-- II-II.85.3, ad 2. Aquinas distinguishes goods of soul, body and external possession. In the third category one can share a material good immediately with a neighbor and refer the act to divine worship. -/
theorem an_external_good_can_be_shared_with_a_neighbor_and_offered_to_god_under_different_relations
    {A P : Type}
    (givesTo dedicatedTo : A → P → Prop)
    (alms : A)
    (neighbor god : P)
    (distribution : givesTo alms neighbor)
    (intention : dedicatedTo alms god)
    (recipients : neighbor ≠ god) :
    ∃ a, givesTo a neighbor ∧ dedicatedTo a god ∧ neighbor ≠ god := ⟨alms, distribution, intention, recipients⟩

inductive KindOfGift where
  | breadInSacrificialRite | firstFruits | ministerialTithe
  deriving DecidableEq

def oblation : KindOfGift → Bool
  | .breadInSacrificialRite | .firstFruits => true
  | .ministerialTithe => false

def sacrifice : KindOfGift → Bool
  | .breadInSacrificialRite => true
  | .firstFruits | .ministerialTithe => false

/-- II-II.85.3, ad 3. The first fruits are decisive for the failed converse. -/
theorem first_fruits_witness_that_strict_sacrifice_is_a_proper_subclass_of_oblation :
    (∀ k, sacrifice k = true → oblation k = true) ∧
    (oblation .firstFruits = true ∧ sacrifice .firstFruits = false) ∧
    (oblation .ministerialTithe = false ∧ sacrifice .ministerialTithe = false) := by
  refine ⟨?_, ⟨rfl, rfl⟩, rfl, rfl⟩
  intro k
  cases k <;> decide

/-- II-II.85.4, arg. 1. The objection cites Romans 3 and the limited address of the Mosaic ceremonial law. Someone outside that law need not be bound to its particular sacrifice. -/
theorem romans_limits_a_particular_legal_precept_to_those_to_whom_that_law_speaks
    {P : Type}
    (underMosaicLaw boundToSpecifiedRite : P → Prop)
    (outsider : P)
    (scope : ∀ p, boundToSpecifiedRite p → underMosaicLaw p)
    (outside : ¬ underMosaicLaw outsider) :
    ¬ boundToSpecifiedRite outsider := fun h => outside (scope outsider h)

/-- II-II.85.4, arg. 2. The objector reasons from some people’s inability to explain the signs. Removing their obligation requires explicit comprehension of signification as its condition. -/
theorem the_objection_from_limited_understanding_requires_explicit_comprehension_for_every_obligation
    {P : Type}
    (explicitlyUnderstands boundToOffer : P → Prop)
    (person : P)
    (limited : ¬ explicitlyUnderstands person)
    (requirement : ∀ p, boundToOffer p → explicitlyUnderstands p) :
    ¬ boundToOffer person := fun h => limited (requirement person h)

/-- II-II.85.4, arg. 3. The objection observes that some people are not priests. Only an exclusive assignment of every sort of sacrifice to priests would exempt those persons from every sacrificial duty. -/
theorem the_priestly_office_objection_depends_on_making_every_sacrificial_obligation_a_priestly_one
    {P : Type}
    (priest owesAnySacrifice : P → Prop)
    (layperson : P)
    (lay : ¬ priest layperson)
    (exclusivity : ∀ p, owesAnySacrifice p → priest p) :
    ¬ owesAnySacrifice layperson := fun h => lay (exclusivity layperson h)

/-- II-II.85.4, s. c.. The contrary refers back to natural law. For any individual under its general obligation, the earlier account derives some sensible expression from acknowledged dependence. -/
theorem the_contrary_applies_the_earlier_natural_law_argument_to_an_unspecified_person
    {P S : Type}
    (dependsOnHigher owesSign : P → Prop)
    (canOffer : P → S → Prop)
    (person : P)
    (need : dependsOnHigher person)
    (recognition : ∀ p, dependsOnHigher p → owesSign p)
    (expression : ∀ p, owesSign p → ∃ s, canOffer p s) :
    ∃ s, canOffer person s := Aquinas.SacrificeAndSigns.sensible_offering_expresses_the_subjection_natural_reason_recognizes dependsOnHigher owesSign canOffer person need recognition expression

/-- II-II.85.4, ad 1. The reply distinguishes determinate Mosaic precepts from a more general obligation. A person can have the latter while being outside the law specifying the former. -/
theorem a_general_inward_duty_can_bind_a_person_outside_the_scope_of_one_ceremonial_law
    {P : Type}
    (owesInward underMosaicLaw owesMosaicRite : P → Prop)
    (person : P)
    (general : ∀ p, owesInward p)
    (outside : ¬ underMosaicLaw person)
    (scope : ∀ p, owesMosaicRite p → underMosaicLaw p) :
    owesInward person ∧ ¬ owesMosaicRite person := ⟨general person, fun h => outside (scope person h)⟩

/-- II-II.85.4, ad 2. Aquinas invokes the distinction between implicit and explicit faith. Lack of an explicit explanation does not entail the absence of implicit acknowledgment. -/
theorem implicit_assent_to_the_meaning_of_a_rite_need_not_include_an_explicit_account_of_its_significance
    {P : Type}
    (implicitAcknowledgment explicitAccount : P → Prop)
    (worshipper : P)
    (trust : implicitAcknowledgment worshipper)
    (limited : ¬ explicitAccount worshipper) :
    ¬ (∀ p, implicitAcknowledgment p → explicitAccount p) := fun h => limited (h worshipper trust)

/-- II-II.85.4, ad 3. Aquinas assigns some rites on behalf of others to the priest while allowing individuals to offer their own religious acts. One individual’s inward offering refutes an exclusive restriction to priestly offering. -/
theorem a_priests_offering_for_the_community_and_a_laypersons_own_offering_have_different_scopes
    {P : Type}
    (priest makesOwnOffering : P → Prop)
    (layperson : P)
    (own : makesOwnOffering layperson)
    (office : ¬ priest layperson) :
    ¬ (∀ p, makesOwnOffering p → priest p) := fun h => office (h layperson own)

end Aquinas.OfferingFirstFruitsAndTheObligationOfWorshipDisputed
