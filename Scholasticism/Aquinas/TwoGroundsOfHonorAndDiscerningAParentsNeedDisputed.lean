import Scholasticism.Aquinas.TheUsesOfPietyAndTheNeedsOfParentsDisputed

namespace Aquinas.TwoGroundsOfHonorAndDiscerningAParentsNeedDisputed

/-- II-II.101.3, arg. 1. The objector moves from love’s motivation of honor and service to an identity of virtues. The conclusion requires that a virtue expressing another lack its own formal object. -/
theorem derivation_from_charity_identifies_piety_with_charity_only_on_a_stronger_premise_about_virtues
    {V : Type}
    (expresses : V → V → Prop)
    (piety charity : V)
    (love : expresses piety charity)
    (proposedIdentity : ∀ v w, expresses v w → v = w) :
    piety = charity := proposedIdentity piety charity love

/-- II-II.101.3, arg. 2. The objection cites Augustine’s usage and the proper object of religion. Its inference requires that the two virtues bear the name on the same ground merely because one recipient occurs in both descriptions. -/
theorem divine_worship_as_a_shared_usage_would_identify_religion_with_piety_only_if_one_application_fixed_the_identity_of_a_virtue
    {V R : Type}
    (namedInRelationTo : V → R → Prop)
    (piety religion : V)
    (god : R)
    (common : namedInRelationTo piety god ∧ namedInRelationTo religion god)
    (principle : ∀ v w r, namedInRelationTo v r → namedInRelationTo w r → v = w) :
    piety = religion := principle piety religion god common.1 common.2

/-- II-II.101.3, arg. 3. The objection moves from the common civic recipient to the generality of legal justice. The move requires the conclusion that duties to the same community always arise under the same description. -/
theorem the_same_country_appearing_in_two_duties_does_not_determine_their_formal_ground
    {D R G : Type}
    (recipient : D → R)
    (ground : D → G)
    (civicPiety legalJustice : D)
    (common : recipient civicPiety = recipient legalJustice)
    (sameGround : ∀ a b, recipient a = recipient b → ground a = ground b) :
    ground civicPiety = ground legalJustice := sameGround civicPiety legalJustice common

/-- II-II.101.3, s. c.. The contrary adduces a place in Cicero’s division of justice. Taken together with the classification principle being assumed, this supports a determinate place in the list of virtues. -/
theorem ciceros_enumeration_places_piety_among_the_parts_of_justice
    {V : Type}
    (listedPartOfJustice recognizedPart : V → Prop)
    (piety : V)
    (cicero : listedPartOfJustice piety)
    (classification : ∀ v, listedPartOfJustice v → recognizedPart v) :
    recognizedPart piety := classification piety cicero

/-- II-II.101.3, ad 1. Aquinas compares piety’s expression of charity with religion’s expression of faith, hope, and charity. The presence of charity in the act does not remove its distinct parental or civic ground. -/
theorem an_act_of_piety_can_express_charity_while_having_a_specific_debt_as_its_object
    {A : Type}
    (expressesCharity dischargesSpecificDebt : A → Prop)
    (filialService : A)
    (love : expressesCharity filialService)
    (debt : dischargesSpecificDebt filialService) :
    ¬ (∀ a, expressesCharity a → ¬ dischargesSpecificDebt a) := fun h => h filialService love debt

/-- II-II.101.3, ad 2. The reply invokes Dionysius on causality and preeminence. An excellence attributed to God on a higher ground need not make the worship of God and the duty to parents virtues specified by the same origin. -/
theorem divine_and_familial_origins_can_ground_different_virtues_even_where_both_are_called_piety
    {V G : Type}
    (formalGround : V → G)
    (religion piety : V)
    (transcendent proximate : G)
    (divine : formalGround religion = transcendent)
    (familial : formalGround piety = proximate)
    (difference : transcendent ≠ proximate) :
    religion ≠ piety := fun h => difference (divine.symm.trans ((congrArg formalGround h).trans familial))

/-- II-II.101.3, ad 3. For piety the country is a source of the person’s life and upbringing. Legal justice refers the good of the citizen to the common good. A shared recipient thus need not erase the distinction in grounds. -/
theorem country_as_a_principle_of_ones_life_and_country_as_common_good_supply_two_distinct_descriptions
    {D R G : Type}
    (recipient : D → R)
    (ground : D → G)
    (civicPiety legalJustice : D)
    (sameCountry : recipient civicPiety = recipient legalJustice)
    (groundDifference : ground civicPiety ≠ ground legalJustice) :
    ¬ (∀ a b, recipient a = recipient b → ground a = ground b) := fun h => groundDifference (h civicPiety legalJustice sameCountry)

/-- II-II.101.4, arg. 1. The objection joins Luke 14, the apostles’ departure in Matthew 4, and the Levitical blessing in Deuteronomy 33. Treating each as forbidding all filial duty requires generalizing beyond the particular conflict or departure. -/
theorem the_call_to_leave_ones_family_entails_abandonment_of_all_filial_duty_only_on_a_universal_reading
    {A : Type}
    (leavesFamilyCalled neglectsEveryDuty : A → Prop)
    (discipleship : A)
    (gospelCase : leavesFamilyCalled discipleship)
    (rangeAssumed : ∀ a, leavesFamilyCalled a → neglectsEveryDuty a) :
    neglectsEveryDuty discipleship := rangeAssumed discipleship gospelCase

/-- II-II.101.4, arg. 2. The objection draws on the disciple in Matthew 8 and Luke 9. That person’s redirected activity yields a particular case, while a conclusion about every burial would need a generalization. -/
theorem the_call_to_preach_in_place_of_performing_a_burial_gives_a_particular_case_of_precedence
    {A : Type}
    (filialService displacedForPreaching : A → Prop)
    (burial : A)
    (funeral : filialService burial)
    (callToPreach : displacedForPreaching burial) :
    ∃ a, filialService a ∧ displacedForPreaching a := ⟨burial, funeral, callToPreach⟩

/-- II-II.101.4, arg. 3. The objection ranks divine fatherhood above human parenthood. A principle requiring abandonment applies when the acts conflict. Their rank alone supplies only one of its two conditions. -/
theorem superior_rank_implies_abandonment_of_the_lesser_duty_only_if_the_duties_conflict
    {D : Type}
    (prior incompatible : D → D → Prop)
    (mustYield : D → Prop)
    (divine filial : D)
    (orderOfHonor : prior divine filial)
    (actualConflict : incompatible divine filial)
    (resolution : ∀ d f, prior d f → incompatible d f → mustYield f) :
    mustYield filial := resolution divine filial orderOfHonor actualConflict

/-- II-II.101.4, arg. 4. The objection cites poverty and obedience as limitations on using personal possessions or leaving the cloister without permission. Excluding these two means alone does not enumerate every means of attending to parents. -/
theorem the_objection_from_religious_vows_constrains_particular_means_a_professed_person_can_use
    {M : Type}
    (permitted : M → Prop)
    (ownProperty unauthorizedDeparture : M)
    (poverty : ¬ permitted ownProperty)
    (obedience : ¬ permitted unauthorizedDeparture) :
    ¬ (permitted ownProperty ∨ permitted unauthorizedDeparture) := fun h => h.elim poverty obedience

/-- II-II.101.4, s. c.. The contrary takes the Pharisaic case in Matthew 15 as a rebuke for withdrawing what parents are owed. One such case defeats a universal permission to do so on a religious pretext. -/
theorem the_criticism_in_matthew_excludes_using_religion_as_a_blanket_release_from_parental_honor
    {A : Type}
    (claimsReligiousPurpose permittedToWithhold : A → Prop)
    (withholding : A)
    (statedPurpose : claimsReligiousPurpose withholding)
    (rebuke : ¬ permittedToWithhold withholding) :
    ¬ (∀ a, claimsReligiousPurpose a → permittedToWithhold a) := fun h => rebuke (h withholding statedPurpose)

/-- II-II.101.4, ad 1. Aquinas reads Luke with Gregory concerning a family demand contrary to divine worship. In Matthew’s case James and John could leave on the distinct ground that their father could live without their aid. -/
theorem the_departure_of_james_and_john_does_not_require_ascribing_wrongful_pressure_to_their_father
    {A : Type}
    (departurePermitted parentUrgesWrong : A → Prop)
    (sonsOfZebedee : A)
    (canLiveWithoutAid : departurePermitted sonsOfZebedee)
    (noAdversePressure : ¬ parentUrgesWrong sonsOfZebedee) :
    ¬ (∀ a, departurePermitted a → parentUrgesWrong a) := fun h => noAdversePressure (h sonsOfZebedee canLiveWithoutAid)

/-- II-II.101.4, ad 2. Chrysostom takes a funeral with other people able to attend. Cyril takes a living father whose relatives can care for him until death. Availability of others is a shared feature despite the different time of need. -/
theorem chrysostom_and_cyril_read_the_burial_request_differently_while_both_allow_others_to_help
    {I : Type}
    (fatherAlreadyDead othersCanHelp : I → Prop)
    (chrysostom cyril : I)
    (first : fatherAlreadyDead chrysostom ∧ othersCanHelp chrysostom)
    (second : ¬ fatherAlreadyDead cyril ∧ othersCanHelp cyril) :
    (∃ i, othersCanHelp i ∧ fatherAlreadyDead i) ∧ ∃ i, othersCanHelp i ∧ ¬ fatherAlreadyDead i := ⟨⟨chrysostom, first.2, first.1⟩, cyril, second.2, second.1⟩

/-- II-II.101.4, ad 3. Aquinas applies Matthew 25 to service to one’s parents as an act of mercy. If the parent cannot be sustained without this help and there is no demand contrary to God, the alleged opposition to religion does not excuse abandonment. -/
theorem service_necessary_to_a_parent_can_itself_be_referred_to_god_under_the_reading_of_matthew_twenty_five
    {A : Type}
    (necessaryToParent contraryToGod referredToGod shouldGive : A → Prop)
    (help : A)
    (need : necessaryToParent help)
    (compatible : ¬ contraryToGod help)
    (matthew : referredToGod help)
    (scope : ∀ a, necessaryToParent a → ¬ contraryToGod a → shouldGive a) :
    referredToGod help ∧ shouldGive help := ⟨matthew, scope help need compatible⟩

/-- II-II.101.4, ad 4. Aquinas explicitly calls the pre-profession abandonment of parents who cannot survive without help a testing of God. The earlier discussion supplies a distinction between apostolic purpose and gratuitous abandonment of available means. The reply treats the already-professed person separately. -/
theorem the_prior_argument_about_testing_god_distinguishes_a_calling_from_abandonment_of_indispensable_parental_support
    {A : Type}
    (leavesResource servesUrgentCalling gratuitouslyTests : A → Prop)
    (mission abandonment : A)
    (first : leavesResource mission ∧ servesUrgentCalling mission)
    (dependentParents : leavesResource abandonment ∧ gratuitouslyTests abandonment)
    (reason : ∀ a, servesUrgentCalling a → ¬ gratuitouslyTests a) :
    (∃ a, leavesResource a ∧ ¬ gratuitouslyTests a) ∧ ∃ a, leavesResource a ∧ gratuitouslyTests a := Aquinas.AppealInNeedAndTheGroundsForAskingASignDisputed.the_purpose_of_apostolic_work_and_gratuitously_abandoning_means_set_different_conditions_for_reliance leavesResource servesUrgentCalling gratuitouslyTests mission abandonment first dependentParents reason

end Aquinas.TwoGroundsOfHonorAndDiscerningAParentsNeedDisputed
