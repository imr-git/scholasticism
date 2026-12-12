import Scholasticism.Lombard.OrdersAndMarriage
namespace Lombard

/-- IV.31.2, pl-l4d31c2-d1e112–115. The two senses of separation have different conditions. SCTA pl-l4d31c2-d1e112, pl-l4d31c2-d1e115, pl-l4d31c2-d1e118, pl-l4d31c2-d1e121, pl-l4d31c2-d1e131, pl-l4d31c2-d1e137, pl-l4d31c2-d1e167. -/
theorem bodily_separation_need_not_terminate_the_bond {Union : Type}
    (pair : Union)
    (apart marriedBothLive bondEndures : Union → Prop)
    (apartByConsent : apart pair)
    (life : marriedBothLive pair)
    (bond : ∀ u, marriedBothLive u → bondEndures u) :
    ∃ u, apart u ∧ bondEndures u := by
  exact ⟨pair, apartByConsent, bond pair life⟩

/-- IV.32.2, pl-l4d32c2-d1e115–118. The absent assent disables the proposed inference. SCTA pl-l4d32c2-d1e115, pl-l4d32c2-d1e118, pl-l4d32c2-d1e127, pl-l4d32c2-d1e137, pl-l4d32c2-d1e158. -/
theorem one_spouses_wish_does_not_establish_mutual_consent
    (husbandWishes wifeWishes mayVow : Prop)
    (husband : husbandWishes)
    (wife : ¬ wifeWishes)
    (jointConsent : mayVow → husbandWishes ∧ wifeWishes) :
    husbandWishes ∧ ¬ mayVow := by
  exact ⟨husband, fun h => wife (jointConsent h).2⟩

/-- IV.33.1–4, pl-l4d33c4-d1e115–183. The circumstances of the precedent restrict its application. SCTA pl-l4d33c1-d1e118, pl-l4d33c1-d1e130, pl-l4d33c1-d1e170, pl-l4d33c4-d1e134, pl-l4d33c4-d1e146. -/
theorem the_patriarchal_justification_depends_on_its_historical_ground {Age : Type}
    (earlier later : Age)
    (propagationDuty patriarchalGround : Age → Prop)
    (earlierDuty : propagationDuty earlier)
    (laterChange : ¬ propagationDuty later)
    (ground : ∀ a, patriarchalGround a → propagationDuty a) :
    propagationDuty earlier ∧ ¬ patriarchalGround later := by
  exact ⟨earlierDuty, fun h => laterChange (ground later h)⟩

/-- IV.34.4, pl-l4d34c4-d1e115–124. Rules about contracting and dissolving concern different times. SCTA pl-l4d34c4-d1e115, pl-l4d34c4-d1e118, pl-l4d34c4-d1e124. -/
theorem later_incapacity_can_coexist_with_an_existing_bond {Case : Type}
    (caseAtIllness : Case)
    (existing competent canContract : Case → Prop)
    (priorBond : existing caseAtIllness)
    (illness : ¬ competent caseAtIllness)
    (requirement : ∀ c, canContract c → competent c) :
    ∃ c, existing c ∧ ¬ canContract c := by
  exact ⟨caseAtIllness, priorBond, fun h => illness (requirement caseAtIllness h)⟩

/-- IV.35.2, pl-l4d35c2-d1e115–137. The same test is applied in both directions. SCTA pl-l4d35c2-d1e115, pl-l4d35c2-d1e118, pl-l4d35c2-d1e137. -/
theorem mutual_guilt_defeats_each_spouses_accusation_on_this_ground {Person : Type}
    (husband wife : Person)
    (guilty canDismissForAdultery : Person → Prop)
    (husbandFault : guilty husband)
    (wifeFault : guilty wife)
    (equity : ∀ p, canDismissForAdultery p → ¬ guilty p) :
    ¬ canDismissForAdultery husband ∧ ¬ canDismissForAdultery wife := by
  exact ⟨fun h => equity husband h husbandFault, fun h => equity wife h wifeFault⟩

/-- IV.36.1, 3, pl-l4d36c3-d1e115–121. The original-condition allegation has a temporal premise. SCTA pl-l4d36c3-d1e115, pl-l4d36c3-d1e121. -/
theorem a_later_status_change_cannot_supply_an_original_error
    (servileAtMarriage servileLater originalError : Prop)
    (originalFreedom : ¬ servileAtMarriage)
    (laterCondition : servileLater)
    (error : originalError → servileAtMarriage) :
    servileLater ∧ ¬ originalError := by
  exact ⟨laterCondition, fun h => originalFreedom (error h)⟩

/-- IV.37.1, pl-l4d37c1-d1e118–143. The source distinguishes lower orders and other grounds. SCTA pl-l4d37c1-d1e118, pl-l4d37c1-d1e121, pl-l4d37c1-d1e128, pl-l4d37c1-d1e137, pl-l4d37c1-d1e143. -/
theorem clerical_status_exceeds_the_major_order_impediment {Person : Type}
    (minorCleric : Person)
    (cleric major barredByOrder : Person → Prop)
    (clergy : cleric minorCleric)
    (grade : ¬ major minorCleric)
    (listed : ∀ p, barredByOrder p → major p) :
    ¬ (∀ p, cleric p → barredByOrder p) := by
  intro all
  exact grade (listed minorCleric (all minorCleric clergy))

/-- IV.38.2, pl-l4d38c2-d1e115–118 and following. The disciplines of private and solemn vows are distinguished. SCTA pl-l4d38c2-d1e118, pl-l4d38c2-d1e121. -/
theorem private_vow_breach_distinguishes_fault_from_dissolution {Case : Type}
    (privateVow : Case)
    (culpable stands mustDissolve : Case → Prop)
    (breach : culpable privateVow)
    (discipline : stands privateVow)
    (incompatible : ∀ c, stands c → ¬ mustDissolve c) :
    ¬ (∀ c, culpable c → mustDissolve c) := by
  intro all
  exact incompatible privateVow discipline (all privateVow breach)

/-- IV.39.5, pl-l4d39c5-d1e155. The circumstances reconcile apparently conflicting authorities. SCTA pl-l4d39c5-d1e121, pl-l4d39c5-d1e137, pl-l4d39c5-d1e155. -/
theorem willing_cohabitation_excludes_desertion_as_this_ground {Case : Type}
    (peaceful : Case)
    (willing desertsForFaith exceptionByDesertion : Case → Prop)
    (offer : willing peaceful)
    (opposition : ∀ c, willing c → ¬ desertsForFaith c)
    (qualification : ∀ c, exceptionByDesertion c → desertsForFaith c) :
    ¬ exceptionByDesertion peaceful := by
  intro holds
  exact opposition peaceful offer (qualification peaceful holds)

/-- IV.40.2, pl-l4d40c2-d1e115–140. A change of index reconciles the two counts. SCTA pl-l4d40c2-d1e115, pl-l4d40c2-d1e121, pl-l4d40c2-d1e124, pl-l4d40c2-d1e128, pl-l4d40c2-d1e134, pl-l4d40c2-d1e140. -/
theorem including_the_trunk_reindexes_the_sixth_degree_as_seventh
    (exclusive inclusive : Nat)
    (indexing : inclusive = exclusive + 1)
    (last : exclusive = 6) :
    inclusive = 7 := by
  omega

end Lombard
