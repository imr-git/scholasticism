import Scholasticism.Aquinas.SupplementSignsOfThePriestlyAct

namespace Aquinas.Supplement

/-- ST Suppl. 38.1. The attending priests (objection 1). -/
theorem participating_in_the_imposition_of_hands_identifies_a_consecrator_only_if_that_action_itself_confers_the_grade
    (E : Type)
    (assistant : E)
    (laysOnHands confersGrade : E → Prop)
    (sharedGesture : laysOnHands assistant)
    (decisiveAct : ∀ x, laysOnHands x → confersGrade x)
    : confersGrade assistant := decisiveAct assistant sharedGesture

/-- ST Suppl. 38.1. What the archdeacon presents (objection 2). -/
theorem delivery_by_the_archdeacon_entails_ordaining_power_only_if_physical_delivery_alone_identifies_the_conferer
    (E F : Type)
    (archdeacon : E)
    (cruet : F)
    (delivers : E → F → Prop)
    (confersGrade : E → Prop)
    (presentation : delivers archdeacon cruet)
    (attribution : ∀ x y, delivers x y → confersGrade x)
    : confersGrade archdeacon := attribution archdeacon cruet presentation

/-- ST Suppl. 38.1. An authorized priest who is not a bishop (objection 3). -/
theorem a_priest_delegated_to_confer_a_minor_grade_is_a_counterexample_to_absolute_exclusivity
    (E : Type)
    (delegatedPriest : E)
    (bishop confersMinor : E → Prop)
    (commission : confersMinor delegatedPriest)
    (ordinaryGrade : ¬ bishop delegatedPriest)
    : ¬ (∀ x, confersMinor x → bishop x) := fun h => ordinaryGrade (h delegatedPriest commission)

/-- ST Suppl. 38.1. What follows from the principal act (objection 4). -/
theorem entrusting_eucharistic_consecration_entails_ordination_only_if_authority_over_the_principal_act_includes_assigning_all_associated_offices
    (E : Type)
    (priest : E)
    (consecratesEucharist ordains : E → Prop)
    (priestlyPower : consecratesEucharist priest)
    (accessoryRule : ∀ x, consecratesEucharist x → ordains x)
    : ordains priest := accessoryRule priest priestlyPower

/-- ST Suppl. 38.1. Distance between two grades (objection 5). -/
theorem a_bishops_power_to_consecrate_another_bishop_supports_the_priestly_case_only_under_a_distance_rule
    (E : Type)
    (bishop priest deacon : E)
    (mayConfer : E → E → Prop)
    (degreeDistance : E → E → Nat)
    (bishopCase : mayConfer bishop bishop)
    (comparison : degreeDistance bishop bishop < degreeDistance priest deacon)
    (inference : ∀ x y u v, mayConfer x y → degreeDistance x y < degreeDistance u v → mayConfer u v)
    : mayConfer priest deacon := inference bishop bishop priest deacon bishopCase comparison

/-- ST Suppl. 38.1. Consecrated persons and vessels (contrary argument 1). -/
theorem reservation_of_sacred_vessels_yields_reservation_of_ministers_only_with_a_dignity_principle
    (E : Type)
    (vessels ministers : E)
    (higher : E → E → Prop)
    (reservedToBishop : E → Prop)
    (vesselRule : reservedToBishop vessels)
    (dignity : higher ministers vessels)
    (transfer : ∀ x y, higher x y → reservedToBishop y → reservedToBishop x)
    : reservedToBishop ministers := transfer ministers vessels dignity vesselRule

/-- ST Suppl. 38.1. A comparison with confirmation (contrary argument 2). -/
theorem the_comparison_with_confirmation_uses_the_greater_excellence_of_orders_in_the_argument
    (E : Type)
    (orders confirmation : E)
    (moreExcellent : E → E → Prop)
    (episcopalMinistry : E → Prop)
    (ordinaryConfirmation : episcopalMinistry confirmation)
    (comparative : moreExcellent orders confirmation)
    (transmission : ∀ x y, moreExcellent x y → episcopalMinistry y → episcopalMinistry x)
    : episcopalMinistry orders := transmission orders confirmation comparative ordinaryConfirmation

/-- ST Suppl. 38.1. Blessing virgins and assigning a grade (contrary argument 3). -/
theorem a_blessing_without_a_grade_and_consecration_to_an_office_enter_the_contrarys_a_fortiori_rule
    (E : Type)
    (virginalBlessing orders : E)
    (episcopal : E → Prop)
    (grantsGrade : E → Prop)
    (first : episcopal virginalBlessing ∧ ¬ grantsGrade virginalBlessing)
    (second : grantsGrade orders)
    (transfer : ∀ x y, episcopal x → ¬ grantsGrade x → grantsGrade y → episcopal y)
    : episcopal orders := transfer virginalBlessing orders first.1 first.2 second

/-- ST Suppl. 38.1. A shared action for greater grace (reply 1). -/
theorem the_gesture_shared_by_the_assisting_priests_can_signify_preparation_without_making_them_the_conferers_of_the_grade
    (E : Type)
    (assistant : E)
    (joinsHands joinsPrayerForGrace confersCharacter : E → Prop)
    (assistance : joinsHands assistant ∧ joinsPrayerForGrace assistant)
    (historicalDistinction : ¬ confersCharacter assistant)
    : ¬ (∀ x, joinsHands x → confersCharacter x) ∧ joinsPrayerForGrace assistant := ⟨fun h => historicalDistinction (h assistant assistance.1), assistance.2⟩

/-- ST Suppl. 38.1. The preparatory minister and the constitutive words (reply 2). -/
theorem the_bishops_words_and_the_archdeacons_presentation_can_belong_to_distinct_agents_in_one_conferral
    (E F : Type)
    (bishop archdeacon : E)
    (implement : F)
    (presents saysConstitutiveWords : E → F → Prop)
    (distinct : bishop ≠ archdeacon)
    (roles : presents archdeacon implement ∧ saysConstitutiveWords bishop implement)
    : ∃ x y v, x ≠ y ∧ presents y v ∧ saysConstitutiveWords x v := ⟨bishop, archdeacon, implement, distinct, roles⟩

/-- ST Suppl. 38.1. The limit of the delegated faculty (reply 3). -/
theorem the_historical_grant_to_a_priest_for_minor_orders_does_not_extend_to_major_orders_under_the_stated_limit
    (E F : Type)
    (priest : E)
    (minor major : F)
    (immediateToEucharist : F → Prop)
    (delegated : E → F → Prop)
    (commission : delegated priest minor)
    (higher : immediateToEucharist major)
    (limit : ∀ x r, delegated x r → ¬ immediateToEucharist r)
    : delegated priest minor ∧ ¬ delegated priest major := ⟨commission, fun h => limit priest major h higher⟩

/-- ST Suppl. 38.1. The sacrament’s end and the assignment of office (reply 4). -/
theorem greater_dignity_and_appointment_to_office_classify_the_eucharist_and_orders_in_different_respects
    (E : Type)
    (eucharist orders : E)
    (greater : E → E → Prop)
    (installsInOffice : E → Prop)
    (dignity : greater eucharist orders)
    (difference : ¬ installsInOffice eucharist ∧ installsInOffice orders)
    : ¬ (∀ x y, greater x y → installsInOffice y → installsInOffice x) := fun h => difference.1 (h eucharist orders dignity difference.2)

/-- ST Suppl. 38.1. Proximity and fullness (reply 5). -/
theorem proximity_of_grades_does_not_supply_the_fullness_needed_to_confer_the_lower_office
    (E : Type)
    (priest deacon : E)
    (near mayConfer : E → E → Prop)
    (completeHierarchicalPower : E → Prop)
    (proximity : near priest deacon)
    (lowerMinister : ¬ completeHierarchicalPower priest)
    (requirement : ∀ x y, mayConfer x y → completeHierarchicalPower x)
    : near priest deacon ∧ ¬ mayConfer priest deacon := ⟨proximity, fun h => lowerMinister (requirement priest deacon h)⟩

end Aquinas.Supplement
