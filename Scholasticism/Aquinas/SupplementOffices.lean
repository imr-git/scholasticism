import Scholasticism.Aquinas.SupplementOrder

namespace Aquinas.Supplement

/-- ST Suppl. 39.1. The disputed premise about a recipient’s capacity to signify. -/
theorem the_medieval_exclusion_depends_on_its_premise_about_signification
    (E : Type)
    (candidate : E)
    (canSignifyRank receivesOrder : E → Prop)
    (historicalAssumption : ¬ canSignifyRank candidate)
    (sacramentalSign : ∀ x, receivesOrder x → canSignifyRank x)
    : ¬ receivesOrder candidate := fun h => historicalAssumption (sacramentalSign candidate h)

/-- ST Suppl. 39.2. Dependence on the recipient’s act. -/
theorem capacity_for_an_infused_power_differs_from_exercising_it_now
    (E : Type)
    (candidate : E)
    (receivesInfusedPower canActNow hasPower : E → Prop)
    (gift : receivesInfusedPower candidate)
    (immature : ¬ canActNow candidate)
    (reception : ∀ x, receivesInfusedPower x → hasPower x)
    : hasPower candidate ∧ ¬ canActNow candidate := ⟨reception candidate gift, immature⟩

/-- ST Suppl. 39.3. The historical restriction concerning servitude. -/
theorem lack_of_freedom_for_service_can_affect_exercise_without_destroying_capacity
    (E : Type)
    (candidate : E)
    (boundToOther freeToServe licitPromotion receivesOrder : E → Prop)
    (constraint : boundToOther candidate)
    (service : ∀ x, boundToOther x → ¬ freeToServe x)
    (discipline : ∀ x, licitPromotion x → freeToServe x)
    (conferral : receivesOrder candidate)
    : receivesOrder candidate ∧ ¬ licitPromotion candidate := ⟨conferral, fun h => service candidate constraint (discipline candidate h)⟩

/-- ST Suppl. 39.4. Homicide and the eucharistic sign of peace. -/
theorem opposition_to_a_sign_of_peace_can_ground_a_disciplinary_restriction
    (E : Type)
    (candidate : E)
    (contraryToPeace eligibleByPrecept validlyOrdained : E → Prop)
    (caseMatter : contraryToPeace candidate)
    (conformity : ∀ x, eligibleByPrecept x → ¬ contraryToPeace x)
    (valid : validlyOrdained candidate)
    : validlyOrdained candidate ∧ ¬ eligibleByPrecept candidate := ⟨valid, fun h => conformity candidate h caseMatter⟩

/-- ST Suppl. 39.5. The historical impediment of birth status. -/
theorem a_dispensable_disciplinary_impediment_can_cease_on_dispensation
    (E : Type)
    (candidate : E)
    (historicalImpediment dispensed barredOnThatGround : E → Prop)
    (ruleApplies : historicalImpediment candidate)
    (exceptionRule : dispensed candidate)
    (limit : ∀ x, barredOnThatGround x → ¬ dispensed x)
    : historicalImpediment candidate ∧ ¬ barredOnThatGround candidate := ⟨ruleApplies, fun h => limit candidate h exceptionRule⟩

/-- ST Suppl. 39.6. The conditions stated in the historical rule. -/
theorem a_bodily_difference_without_the_named_impediments_is_not_a_bar_on_that_account
    (E : Type)
    (candidate : E)
    (dangerousInExercise deemedPublicBlemish barredUnderRule : E → Prop)
    (safe : ¬ dangerousInExercise candidate)
    (noStigma : ¬ deemedPublicBlemish candidate)
    (historicalRule : ∀ x, barredUnderRule x → dangerousInExercise x ∨ deemedPublicBlemish x)
    : ¬ barredUnderRule candidate := fun h => (historicalRule candidate h).elim safe noStigma

/-- ST Suppl. 40.1. Reading the form of the tonsure. -/
theorem the_circular_crown_combines_two_symbolic_associations
    (E : Type)
    (tonsure : E)
    (resemblesCrown circular signifiesKingship signifiesPerfection : E → Prop)
    (shape : resemblesCrown tonsure ∧ circular tonsure)
    (reign : ∀ x, resemblesCrown x → signifiesKingship x)
    (wholeness : ∀ x, circular x → signifiesPerfection x)
    : signifiesKingship tonsure ∧ signifiesPerfection tonsure := ⟨reign tonsure shape.1, wholeness tonsure shape.2⟩

/-- ST Suppl. 40.2. Tonsure as a preparation for orders. -/
theorem appointment_to_common_worship_need_not_confer_a_distinct_order
    (E : Type)
    (tonsure : E)
    (designatesForPraises confersSpecificPower order : E → Prop)
    (appointment : designatesForPraises tonsure)
    (commonOffice : ¬ confersSpecificPower tonsure)
    (distinction : ∀ r, order r → confersSpecificPower r)
    : designatesForPraises tonsure ∧ ¬ order tonsure := ⟨appointment, fun h => commonOffice (distinction tonsure h)⟩

/-- ST Suppl. 40.3. Possession and preoccupation. -/
theorem possessing_a_patrimony_does_not_entail_excessive_preoccupation
    (E : Type)
    (cleric : E)
    (ownsProperty undulyAttached hinderedWorship : E → Prop)
    (patrimony : ownsProperty cleric)
    (detachment : ¬ undulyAttached cleric)
    (impediment : ∀ x, hinderedWorship x → undulyAttached x)
    : ownsProperty cleric ∧ ¬ hinderedWorship cleric := ⟨patrimony, fun h => detachment (impediment cleric h)⟩

/-- ST Suppl. 40.4. Two priestly acts in the medieval comparison. -/
theorem shared_eucharistic_power_and_different_pastoral_authority_can_coexist
    (E F : Type)
    (bishop priest : E)
    (consecratingPower governingPower : E → F)
    (commonPower : F)
    (bishopCelebrates : consecratingPower bishop = commonPower)
    (priestCelebrates : consecratingPower priest = commonPower)
    (hierarchy : governingPower bishop ≠ governingPower priest)
    : consecratingPower bishop = consecratingPower priest ∧ governingPower bishop ≠ governingPower priest := ⟨bishopCelebrates.trans priestCelebrates.symm, hierarchy⟩

/-- ST Suppl. 40.5. In what sense the episcopate is an order. -/
theorem different_definitions_produce_different_classifications_of_episcopacy
    (E : Type)
    (episcopacy : E)
    (addsEucharisticPower addsHierarchicalOffice sacramentalOrder hierarchicalOrder : E → Prop)
    (equalPower : ¬ addsEucharisticPower episcopacy)
    (diocesan : addsHierarchicalOffice episcopacy)
    (first : ∀ x, sacramentalOrder x → addsEucharisticPower x)
    (second : ∀ x, addsHierarchicalOffice x → hierarchicalOrder x)
    : ¬ sacramentalOrder episcopacy ∧ hierarchicalOrder episcopacy := ⟨fun h => equalPower (first episcopacy h), second episcopacy diocesan⟩

/-- ST Suppl. 40.6. The claim for a common government. -/
theorem particular_governments_under_a_common_end_require_coordination_in_the_proposed_model
    (E F : Type)
    (churches : E)
    (endGood : F)
    (shareEnd : E → F → Prop)
    (multiple : E → Prop)
    (needsCommonRule : E → Prop)
    (localGovernments : multiple churches)
    (unity : shareEnd churches endGood)
    (politicalPremise : ∀ x e, multiple x → shareEnd x e → needsCommonRule x)
    : needsCommonRule churches := politicalPremise churches endGood localGovernments unity

/-- ST Suppl. 40.7. Vestments and signs of pastoral duties. -/
theorem the_staff_can_signify_gathering_supporting_and_correcting
    (E F : Type)
    (crook shaft point : E)
    (gathering support correction : F)
    (signifies : E → F → Prop)
    (representsDuty : F → Prop)
    (symbols : signifies crook gathering ∧ signifies shaft support ∧ signifies point correction)
    (pastoral : ∀ x f, signifies x f → representsDuty f)
    : representsDuty gathering ∧ representsDuty support ∧ representsDuty correction := ⟨pastoral crook gathering symbols.1, pastoral shaft support symbols.2.1, pastoral point correction symbols.2.2⟩

end Aquinas.Supplement
