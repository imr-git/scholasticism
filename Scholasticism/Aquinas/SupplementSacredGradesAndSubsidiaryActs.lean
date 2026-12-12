import Scholasticism.Aquinas.SupplementUnityAndDivisionOfOrders

namespace Aquinas.Supplement

/-- ST Suppl. 37.3. Sacred in itself (objection 1). -/
theorem all_grades_are_sacred_when_sacred_is_predicated_of_a_sacrament_as_such
    (E : Type)
    (isGrade sacramental sacredAsSuch : E → Prop)
    (constitution : ∀ x, isGrade x → sacramental x)
    (holiness : ∀ x, sacramental x → sacredAsSuch x)
    : ∀ x, isGrade x → sacredAsSuch x := fun x hx => holiness x (constitution x hx)

/-- ST Suppl. 37.3. Sacred by service of divine things (objection 2). -/
theorem every_grade_serves_sacred_functions_without_thereby_having_the_same_object_of_ministry
    (E : Type)
    (isGrade servesDivineFunction broadlySacred : E → Prop)
    (commission : ∀ x, isGrade x → servesDivineFunction x)
    (designation : ∀ x, servesDivineFunction x → broadlySacred x)
    : ∀ x, isGrade x → broadlySacred x := fun x hx => designation x (commission x hx)

/-- ST Suppl. 37.3. A juridical difference in the medieval comparison (contrary argument 1). -/
theorem a_minor_grade_without_the_historical_marriage_impediment_fails_the_narrow_juridical_test_for_sacred_orders
    (E : Type)
    (grade : E)
    (preventsMarriage sacredStrictly : E → Prop)
    (minorOrder : ¬ preventsMarriage grade)
    (medievalRule : ∀ g, sacredStrictly g → preventsMarriage g)
    : ¬ sacredStrictly grade := fun h => minorOrder (medievalRule grade h)

def handlesConsecratedObject : EucharisticMinistryGrade → Bool
  | .priest | .deacon | .subdeacon => true
  | _ => false

theorem exactly_three_of_the_seven_grades_handle_a_consecrated_object_in_the_stated_division
    (grade : EucharisticMinistryGrade) :
    (handlesConsecratedObject grade = true ↔ grade = .priest ∨ grade = .deacon ∨ grade = .subdeacon) ∧
    (handlesConsecratedObject grade = true ↔
      principalTaskOfGrade grade = .consecrate ∨ principalTaskOfGrade grade = .assistDistribution ∨
        principalTaskOfGrade grade = .prepareVessels) := by
  cases grade <;> decide

/-- ST Suppl. 37.4. Preparing a person for communion (objection 1). -/
theorem the_inclusion_of_absolution_in_preparation_excludes_priesthood_only_if_all_preparation_is_assigned_to_lower_ministers
    (E : Type)
    (absolution : E)
    (prepares lowerOnly : E → Prop)
    (preparatoryAct : prepares absolution)
    (generalAssignment : ∀ x, prepares x → lowerOnly x)
    : lowerOnly absolution := generalAssignment absolution preparatoryAct

/-- ST Suppl. 37.4. Prayer directed to God (objection 2). -/
theorem the_right_of_baptized_people_to_pray_entails_public_prayer_for_the_church_only_if_the_two_capacities_coincide
    (E : Type)
    (person : E)
    (baptized canPrayPrivately speaksForWholeChurch : E → Prop)
    (baptism : baptized person)
    (access : ∀ x, baptized x → canPrayPrivately x)
    (identification : ∀ x, canPrayPrivately x → speaksForWholeChurch x)
    : speaksForWholeChurch person := identification person (access person baptism)

/-- ST Suppl. 37.4. The epistle, offerings and cross (objection 3). -/
theorem an_act_assigned_to_a_subdeacon_excludes_the_deacon_only_if_all_such_assignments_are_exclusive
    (E F : Type)
    (subdeacon deacon : E)
    (reading : F)
    (assigned : E → F → Prop)
    (grades : subdeacon ≠ deacon)
    (assignment : assigned subdeacon reading)
    (exclusivity : ∀ x y act, assigned x act → assigned y act → x = y)
    : ¬ assigned deacon reading := fun h => grades (exclusivity subdeacon deacon reading assignment h)

/-- ST Suppl. 37.4. One truth in two Testaments (objection 4). -/
theorem the_same_truth_in_both_testaments_implies_the_same_public_reader_only_if_offices_track_truth_content_alone
    (E F : Type)
    (oldText newText : E)
    (truthOf : E → F)
    (lectorReads : E → Prop)
    (unity : truthOf oldText = truthOf newText)
    (prior : lectorReads oldText)
    (contentRule : ∀ x y, truthOf x = truthOf y → lectorReads x → lectorReads y)
    : lectorReads newText := contentRule oldText newText unity prior

/-- ST Suppl. 37.4. The apostles’ proclamation (objection 5). -/
theorem apostolic_proclamation_of_christs_gospel_transfers_a_liturgical_assignment_only_if_witness_and_gospel_are_interchangeable
    (E : Type)
    (epistle gospel : E)
    (conveysGospel readBySubdeacon : E → Prop)
    (testimony : conveysGospel epistle ∧ conveysGospel gospel)
    (practice : readBySubdeacon epistle)
    (transfer : ∀ x y, conveysGospel x → conveysGospel y → readBySubdeacon x → readBySubdeacon y)
    : readBySubdeacon gospel := transfer epistle gospel testimony.1 testimony.2 practice

/-- ST Suppl. 37.4. Serving with the cruet (objection 6). -/
theorem a_higher_ministers_relation_to_the_cruet_excludes_the_acolyte_only_if_it_is_the_same_formal_action
    (E F : Type)
    (subdeacon acolyte : E)
    (cruet : F)
    (servesWith : E → F → Prop)
    (higherService : servesWith subdeacon cruet)
    (different : subdeacon ≠ acolyte)
    (exclusiveObject : ∀ x y o1, servesWith x o1 → servesWith y o1 → x = y)
    : ¬ servesWith acolyte cruet := fun h => different (exclusiveObject subdeacon acolyte cruet higherService h)

/-- ST Suppl. 37.4. An apparently spiritual act in a lower grade (objection 7). -/
theorem a_higher_grade_with_a_bodily_act_excludes_a_lower_spiritual_act_only_under_an_unqualified_ranking_of_act_kinds
    (E : Type)
    (acolyte exorcist : E)
    (above : E → E → Prop)
    (bodilyAct spiritualAct : E → Prop)
    (order : above acolyte exorcist)
    (service : bodilyAct acolyte)
    (criterion : ∀ x y, above x y → bodilyAct x → ¬ spiritualAct y)
    : ¬ spiritualAct exorcist := criterion acolyte exorcist order service

/-- ST Suppl. 37.4. Light and the work of teaching (objection 8). -/
theorem an_office_closer_to_upper_readers_acquires_the_older_reading_only_if_proximity_of_acts_exhausts_the_assignment_rule
    (E : Type)
    (acolyte : E)
    (closeToHigherReaders shouldReadOld : E → Prop)
    (lightAsTeaching : closeToHigherReaders acolyte)
    (proximityRule : ∀ x, closeToHigherReaders x → shouldReadOld x)
    : shouldReadOld acolyte := proximityRule acolyte lightAsTeaching

/-- ST Suppl. 37.4. What an ordained porter can do (objection 9). -/
theorem the_porters_action_fails_to_be_official_only_if_ordinary_physical_capacity_is_conclusive
    (E : Type)
    (act : E)
    (physicallyPossibleForOthers reservedAsPhysicalCapacity officialAction : E → Prop)
    (ordinaryCapacity : physicallyPossibleForOthers act)
    (incompatibility : ∀ x, physicallyPossibleForOthers x → ¬ reservedAsPhysicalCapacity x)
    (assumption : ∀ x, officialAction x → reservedAsPhysicalCapacity x)
    : ¬ officialAction act := fun h => incompatibility act ordinaryCapacity (assumption act h)

/-- ST Suppl. 37.4. The final disposition (reply 1). -/
theorem the_role_of_the_priest_in_immediate_preparation_is_compatible_with_lower_ministers_remote_preparation
    (E : Type)
    (absolution catechesis : E)
    (immediate remote priestly lowerService : E → Prop)
    (cases : immediate absolution ∧ remote catechesis)
    (priest : ∀ x, immediate x → priestly x)
    (ministers : ∀ x, remote x → lowerService x)
    : priestly absolution ∧ lowerService catechesis := ⟨priest absolution cases.1, ministers catechesis cases.2⟩

/-- ST Suppl. 37.4. The person represented (reply 2). -/
theorem private_petition_and_official_prayer_for_the_whole_church_have_distinct_requirements
    (E : Type)
    (layperson : E)
    (baptized priest privatePrayer publicRepresentation : E → Prop)
    (state : baptized layperson ∧ ¬ priest layperson)
    (common : ∀ x, baptized x → privatePrayer x)
    (publicRule : ∀ x, publicRepresentation x → priest x)
    : privatePrayer layperson ∧ ¬ publicRepresentation layperson := ⟨common layperson state.1, fun h => state.2 (publicRule layperson h)⟩

/-- ST Suppl. 37.4. The offering in two successive services (reply 3). -/
theorem the_same_offering_can_be_received_from_the_people_and_presented_to_the_priest_by_distinct_ministers
    (E F : Type)
    (deacon subdeacon : E)
    (offering : F)
    (takesFromPeople presentsToPriest : E → F → Prop)
    (distinct : subdeacon ≠ deacon)
    (first : takesFromPeople subdeacon offering)
    (second : presentsToPriest deacon offering)
    : ∃ x y item, x ≠ y ∧ takesFromPeople x item ∧ presentsToPriest y item := ⟨subdeacon, deacon, offering, distinct, first, second⟩

/-- ST Suppl. 37.4. The figures, the apostolic witness and the Gospel (reply 4). -/
theorem three_levels_of_liturgical_proclamation_can_follow_proximity_to_the_sacrament_while_preserving_one_truth
    (distanceOld distanceEpistle distanceGospel : Nat)
    (figurative : distanceEpistle < distanceOld)
    (directTeaching : distanceGospel < distanceEpistle)
    : distanceGospel < distanceOld := Nat.lt_trans directTeaching figurative

/-- ST Suppl. 37.4. The vessel and what it contains (reply 6). -/
theorem acting_on_a_vessel_and_acting_on_its_contents_can_distinguish_two_offices_using_one_cruet
    (E F : Type)
    (acolyte subdeacon : E)
    (cruet : F)
    (presentsVessel handlesContents : E → F → Prop)
    (first : presentsVessel acolyte cruet ∧ ¬ handlesContents acolyte cruet)
    (second : handlesContents subdeacon cruet)
    : acolyte ≠ subdeacon ∧ presentsVessel acolyte cruet ∧ handlesContents subdeacon cruet := ⟨fun h => first.2 (h ▸ second), first.1, second⟩

/-- ST Suppl. 37.4. Proximity under the governing criterion (reply 7). -/
theorem physicality_of_the_acolytes_act_is_compatible_with_its_greater_proximity_to_the_sacred_ministry
    (E : Type)
    (acolyte exorcist : E)
    (physical spiritual : E → Prop)
    (distance : E → Nat)
    (acts : physical acolyte ∧ spiritual exorcist)
    (proximity : distance acolyte < distance exorcist)
    : ¬ (∀ x y, physical x → spiritual y → distance y ≤ distance x) := fun h => Nat.not_le_of_gt proximity (h acolyte exorcist acts.1 acts.2)

/-- ST Suppl. 37.4. Two lines of cooperation (reply 8). -/
theorem cooperation_with_a_secondary_act_can_extend_to_ministers_outside_the_class_assisting_the_principal_act
    (E : Type)
    (lower : E)
    (assistsConsecration assistsBindingAndLoosing : E → Prop)
    (lowerService : assistsBindingAndLoosing lower)
    (restrictedPrincipal : ¬ assistsConsecration lower)
    : ¬ (∀ x, assistsBindingAndLoosing x → assistsConsecration x) := fun h => restrictedPrincipal (h lower lowerService)

/-- ST Suppl. 37.4. The power to act by office (reply 9). -/
theorem a_physical_act_permitted_to_others_can_remain_an_act_of_office_for_the_ordained_person
    (E : Type)
    (porter other : E)
    (mayOpenDoor holdsPortersOffice : E → Prop)
    (capacity : mayOpenDoor porter ∧ mayOpenDoor other)
    (office : holdsPortersOffice porter ∧ ¬ holdsPortersOffice other)
    : ¬ (∀ x, mayOpenDoor x → holdsPortersOffice x) ∧ holdsPortersOffice porter := ⟨fun h => office.2 (h other capacity.2), office.1⟩

end Aquinas.Supplement
