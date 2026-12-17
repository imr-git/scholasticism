import Scholasticism.Lombard.GradesOfMinistryAndSimonyArguments
import Scholasticism.Aquinas.TertiaEucharisticCelebration
import Scholasticism.Aquinas.PassibilityTheModeOfPresenceAndTheTriduum

namespace Aquinas.WordsConferredOfficeAndTheInstantOfConcelebration

/-- III.82.1, arg. 1. The objector appeals to the power of the words and their invariance. The disputed premise makes the speaker’s standing irrelevant. -/
theorem equal_wording_in_the_mouths_of_two_speakers_entails_equal_efficacy_only_if_the_wording_exhausts_the_conditions
    {P W : Type}
    (priest other : P)
    (words : P → W)
    (consecrates : P → Prop)
    (common : words priest = words other)
    (exampleGiven : consecrates priest)
    (sufficient : ∀ p q, words p = words q → consecrates p → consecrates q) :
    consecrates other := sufficient _ _ common exampleGiven

/-- III.82.1, ad 1. Aquinas invokes the ordination formula about offering for the living and the dead. Lombard’s rite distinguishes the signs of a consecrating office and the duty of charity that the anointing signifies. -/
theorem the_ordinal_signs_of_power_to_consecrate_add_a_condition_distinct_from_merely_uttering_the_words
    {P : Type}
    (priest other : P)
    (anointed givenChalice empowered mayOffer owesCharity saysWords : P → Prop)
    (hands : anointed priest)
    (vessel : givenChalice priest)
    (meaning : ∀ p, anointed p → empowered p ∧ owesCharity p)
    (rite : ∀ p, givenChalice p → mayOffer p)
    (shared : saysWords other)
    (layStatus : ¬ empowered other) :
    (empowered priest ∧ mayOffer priest) ∧ ¬ (∀ p, saysWords p → empowered p) := by
  have office := Lombard.the_priestly_instruments_indicate_a_consecrating_power_and_a_distinct_obligation_of_charity priest anointed givenChalice empowered mayOffer owesCharity hands vessel meaning rite
  exact ⟨office.1,fun h => layStatus (h _ shared)⟩

/-- III.82.1, arg. 2. The objector equates the relevant priesthood with belonging to Christ in charity. Aquinas distinguishes spiritual sacrifice from power over the sacrament. -/
theorem holiness_would_entail_the_office_of_a_consecrator_if_union_with_christ_by_charity_constituted_power_to_speak_in_his_person
    {P : Type}
    (lay : P)
    (saint joined canConsecrate : P → Prop)
    (holiness : saint lay)
    (union : ∀ p, saint p → joined p)
    (equivalence : ∀ p, joined p → canConsecrate p) :
    canConsecrate lay := equivalence _ (union _ holiness)

/-- III.82.1, ad 2. The Psalm, Romans 12 and 1 Peter 2 use sacrificial language for the contrite spirit, a living offering and a holy priesthood. They establish a distinct sense of priestly work. -/
theorem a_spiritual_sacrifice_offered_in_charity_is_compatible_with_absence_of_the_ordained_power_to_consecrate
    {P : Type}
    (lay : P)
    (charity canOfferSpiritual ordained canConsecrate : P → Prop)
    (devotion : charity lay)
    (scripture : ∀ p, charity p → canOfferSpiritual p)
    (layStatus : ¬ ordained lay)
    (office : ∀ p, canConsecrate p → ordained p) :
    (canOfferSpiritual lay ∧ ¬ canConsecrate lay) ∧ ¬ (∀ p, canOfferSpiritual p → canConsecrate p) := by
  have yes := scripture _ devotion
  have no : ¬ canConsecrate lay := fun h => layStatus (office _ h)
  exact ⟨⟨yes,no⟩,fun h => no (h _ yes)⟩

/-- III.82.1, arg. 3. The objection appeals to the common end. The nature of the means and its necessity furnish a distinct condition in Aquinas’s reply. -/
theorem the_permission_for_emergency_baptism_would_transfer_if_a_shared_salvific_end_determined_the_same_authorized_ministers
    {R : Type}
    (baptism eucharist : R)
    (forSalvation layCanAdminister : R → Prop)
    (endGiven : forSalvation baptism ∧ forSalvation eucharist)
    (emergency : layCanAdminister baptism)
    (parity : ∀ r s, forSalvation r → forSalvation s → layCanAdminister r → layCanAdminister s) :
    layCanAdminister eucharist := parity _ _ endGiven.1 endGiven.2 emergency

/-- III.82.1, ad 3. Aquinas refers back to the difference between the necessity of baptism and that of outward Eucharistic reception. Under the stated emergency rule that distinction blocks a transfer to consecration. -/
theorem different_ministerial_permissions_can_follow_from_different_kinds_of_necessity_despite_a_common_end
    {R : Type}
    (baptism eucharist : R)
    (strictlyNecessary layPower : R → Prop)
    (difference : strictlyNecessary baptism ∧ ¬ strictlyNecessary eucharist)
    (emergency : ∀ r, layPower r ↔ strictlyNecessary r) :
    layPower baptism ∧ ¬ layPower eucharist := ⟨(emergency _).mpr difference.1,fun h => difference.2 ((emergency _).mp h)⟩

/-- III.82.1, arg. 4. The objector compares the dignity of Christ’s presence with the dignity of oils. The reply instead distinguishes functions of governance and sacramental action. -/
theorem an_episcopal_reservation_for_lesser_consecrated_materials_would_transfer_to_the_eucharist_only_under_a_rule_ordering_reservations_by_dignity
    {R : Type}
    (chrism eucharist : R)
    (superior : R → R → Prop)
    (reserved : R → Prop)
    (comparison : superior eucharist chrism)
    (original : reserved chrism)
    (transfers : ∀ a b, superior a b → reserved b → reserved a) :
    reserved eucharist := transfers _ _ comparison original

/-- III.82.1, ad 4. Aquinas assigns the preparation of materials for others’ offices to the bishop’s governance of the mystical body. The priest exercising his own office supplies a counterinstance to an undifferentiated reservation. -/
theorem power_to_supply_ministers_with_consecrated_materials_and_power_to_use_the_material_in_a_priestly_rite_need_not_have_the_same_extension
    {P : Type}
    (priest : P)
    (mayUse preparesForOthers governs : P → Prop)
    (altar : mayUse priest)
    (rank : ¬ governs priest)
    (reservation : ∀ p, preparesForOthers p → governs p) :
    mayUse priest ∧ ¬ (∀ p, mayUse p → preparesForOthers p) := ⟨altar,fun h => rank (reservation _ (h _ altar))⟩

/-- III.82.1, s. c.. The letter attributed to Isidore in Gratian D.25 and the parallel in Lombard IV.24 explicitly assign confecting the sacrament to the presbyter. The positive assignment establishes a priestly case without deciding every boundary of competence. -/
theorem the_letter_on_ecclesiastical_offices_assigns_work_at_the_altar_to_a_presbyter_without_requiring_the_full_episcopal_office
    {P : Type}
    (presbyter : P)
    (isPresbyter bishop canConsecrate : P → Prop)
    (grade : isPresbyter presbyter)
    (notBishop : ¬ bishop presbyter)
    (letter : ∀ p, isPresbyter p → canConsecrate p) :
    (canConsecrate presbyter ∧ ¬ bishop presbyter) ∧ ¬ (∀ p, canConsecrate p → bishop p) := by
  have yes := letter _ grade
  exact ⟨⟨yes,notBishop⟩,fun h => notBishop (h _ yes)⟩

/-- III.82.1, co.. Aquinas distinguishes the commission conveyed in ordination from the power to receive conveyed at baptism. The words of remembrance are addressed to the order in which the ordained stand. -/
theorem baptismal_admission_can_ground_reception_without_granting_the_power_to_consecrate_in_christs_person
    {P : Type}
    (priest lay : P)
    (consecrates speaksFor ordained baptized mayReceive : P → Prop)
    (altar : consecrates priest)
    (representation : ∀ p, consecrates p → speaksFor p)
    (commission : ∀ p, speaksFor p → ordained p)
    (member : baptized lay)
    (admission : ∀ p, baptized p → mayReceive p)
    (layStatus : ¬ ordained lay) :
    ordained priest ∧ mayReceive lay ∧ ¬ consecrates lay := ⟨Aquinas.Tertia.speaking_in_christs_person_presupposes_the_power_conferred_in_priestly_ordination P priest consecrates speaksFor ordained altar representation commission,admission _ member,fun h => layStatus (commission _ (representation _ h))⟩

/-- III.82.2, arg. 1. The objection compares the power of the ministers. The reply distinguishes the examples of institution. -/
theorem the_exclusion_of_several_baptizers_transfers_to_the_eucharist_only_if_equal_ministerial_power_fixes_the_same_mode_of_collaboration
    {R : Type}
    (baptism eucharist : R)
    (equalPower : R → R → Prop)
    (sharedAction : R → Prop)
    (comparison : equalPower eucharist baptism)
    (precedent : ¬ sharedAction baptism)
    (parity : ∀ r s, equalPower r s → sharedAction r → sharedAction s) :
    ¬ sharedAction eucharist := fun h => precedent (parity _ _ comparison h)

/-- III.82.2, ad 1. The reply says that Christ is not read to have baptized jointly with the apostles when instituting their office. Absence of a joint example there need not erase the supper precedent. -/
theorem the_apostles_association_at_the_supper_supplies_a_reported_example_different_from_the_commission_to_baptize
    {R : Type}
    (baptism supper : R)
    (jointlyExemplified : R → Prop)
    (sources : ¬ jointlyExemplified baptism ∧ jointlyExemplified supper) :
    baptism ≠ supper ∧ ¬ (∀ r, ¬ jointlyExemplified r) := ⟨fun h => sources.1 (h.symm ▸ sources.2),fun h => h _ sources.2⟩

/-- III.82.2, arg. 2. The objection invokes a prohibition of superfluity. It must treat sufficiency of one minister as making every coordinated group redundant. -/
theorem one_sufficient_minister_excludes_concelebration_only_if_every_additional_minister_would_be_superfluous_in_the_rite
    {E : Type}
    (rite : E)
    (oneSuffices redundant allowed : E → Prop)
    (capacity : oneSuffices rite)
    (inference : ∀ e, oneSuffices e → redundant e)
    (principle : ∀ e, redundant e → ¬ allowed e) :
    ¬ allowed rite := principle _ (inference _ capacity)

/-- III.82.2, ad 2. Aquinas contrasts exercising an independent power with acting in the person of Christ. The applicable ritual still determines the ministers’ coordinated acts. -/
theorem distinct_ministers_can_act_in_one_principals_person_without_multiplying_principal_agents
    {P : Type}
    (first second christ : P)
    (principal : P → P)
    (distinct : first ≠ second)
    (firstOffice : principal first = christ)
    (secondOffice : principal second = christ) :
    (first ≠ second ∧ principal first = principal second) ∧ ¬ (∀ p q, principal p = principal q → p = q) := by
  have common := firstOffice.trans secondOffice.symm
  exact ⟨⟨distinct,common⟩,fun h => distinct (h _ _ common)⟩

/-- III.82.2, arg. 3. Aquinas’s objector invokes Augustine’s description of the sign of unity. The adverse inference needs a rule identifying every genuinely unified assembly with a single minister. -/
theorem the_objection_from_unity_identifies_unity_of_the_church_with_numerical_singleness_of_all_the_ministers
    {P : Type}
    (first second : P)
    (inOneBody : P → Prop)
    (different : first ≠ second)
    (numerical : ∀ p q, inOneBody p → inOneBody q → p = q) :
    ¬ (inOneBody first ∧ inOneBody second) := fun h => different (numerical _ _ h.1 h.2)

/-- III.82.2, ad 3. The reply understands unity precisely as many persons being one in Christ. A group can thus exhibit plurality of members and unity of ecclesial membership simultaneously. -/
theorem ecclesial_unity_can_be_instantiated_by_distinct_members_belonging_to_the_same_body
    {P C : Type}
    (first second : P)
    (church : C)
    (member : P → C → Prop)
    (different : first ≠ second)
    (joint : member first church ∧ member second church) :
    ∃ c, member first c ∧ member second c ∧ first ≠ second := ⟨church,joint.1,joint.2,different⟩

/-- III.82.2, s. c.. Aquinas appeals to the custom of some churches. One case suffices against a universal impossibility. -/
theorem the_custom_of_newly_ordained_priests_celebrating_with_their_bishop_supplies_a_counterinstance_to_an_absolute_denial_of_joint_celebration
    {C : Type}
    (church : C)
    (practiced possible : C → Prop)
    (custom : practiced church)
    (actuality : ∀ c, practiced c → possible c) :
    ¬ (∀ c, ¬ possible c) := fun h => h _ (actuality _ custom)

/-- III.82.2, co.. Innocent relates different times of completing the words to the principal celebrant’s instant. Aquinas takes coordination of intention as the reason the consecration is not repeated. -/
theorem concelebrants_can_perform_distinct_acts_of_utterance_and_direct_them_to_the_same_instant_of_consecration
    {P T : Type}
    (first second : P)
    (instant : T)
    (intends pronounces : P → T)
    (distinct : first ≠ second)
    (priest : intends first = instant)
    (bishop : intends second = instant)
    (differentFinish : pronounces first ≠ pronounces second) :
    (first ≠ second ∧ intends first = intends second) ∧ ¬ (∀ p q, intends p = intends q → pronounces p = pronounces q) := by
  have coordination := Aquinas.Tertia.many_concelebrants_can_direct_their_acts_to_one_instant P T first second instant intends distinct priest bishop
  exact ⟨coordination,fun h => differentFinish (h _ _ coordination.2)⟩

end Aquinas.WordsConferredOfficeAndTheInstantOfConcelebration
