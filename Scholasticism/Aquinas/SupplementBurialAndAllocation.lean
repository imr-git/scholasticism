import Scholasticism.Aquinas.SupplementLiturgicalAndCommonGoods

namespace Aquinas.Supplement

/-- ST Suppl. 71.11. Oil and candles at the tomb (objection 1). -/
theorem a_meritorious_offering_at_a_tomb_does_not_locate_its_efficacy_in_the_burial_site_itself
    (E : Type)
    (offering : E)
    (accepted intrinsicallyEffectiveSite : E → Prop)
    (distinction : accepted offering ∧ ¬ intrinsicallyEffectiveSite offering)
    : ¬ (∀ p, accepted p → intrinsicallyEffectiveSite p) := fun h => distinction.2 (h offering distinction.1)

/-- ST Suppl. 71.11. Burial directions of the patriarchs (objection 2). -/
theorem burial_instructions_can_convey_a_belief_about_resurrection_without_presupposing_sensation_in_the_dead_body
    (E : Type)
    (arrangement : E)
    (affirmsResurrection presupposesSensation : E → Prop)
    (patriarchalCase : affirmsResurrection arrangement ∧ ¬ presupposesSensation arrangement)
    : ¬ (∀ w, affirmsResurrection w → presupposesSensation w) := fun h => patriarchalCase.2 (h arrangement patriarchalCase.1)

/-- ST Suppl. 71.11. Tobit and the works of mercy (objection 3). -/
theorem the_almsgiving_argument_can_establish_a_service_to_the_dead_without_deriving_eternal_reward_from_interment
    (E : Type)
    (burial : E)
    (workOfMercy servesPerson : E → Prop)
    (tobit : workOfMercy burial)
    (almsRule : ∀ w, workOfMercy w → servesPerson w)
    : servesPerson burial := almsRule burial tobit

/-- ST Suppl. 71.11. The intention in seeking a sacred burial (objection 4). -/
theorem a_faithful_request_for_sacred_burial_may_be_fulfilled_through_intercession_without_a_necessary_effect_of_location
    (E : Type)
    (request : E)
    (seeksIntercession grantsBySiteAlone : E → Prop)
    (distinction : seeksIntercession request ∧ ¬ grantsBySiteAlone request)
    : ¬ (∀ w, seeksIntercession w → grantsBySiteAlone w) := fun h => distinction.2 (h request distinction.1)

/-- ST Suppl. 71.11. Gregory on burial in a church (objection 5). -/
theorem a_harm_arising_from_vain_intention_does_not_show_the_location_itself_to_be_an_intrinsic_cause_of_harm
    (E : Type)
    (burial : E)
    (fromVainIntention fromSiteAlone : E → Prop)
    (replyReading : fromVainIntention burial ∧ ¬ fromSiteAlone burial)
    : ¬ (∀ w, fromVainIntention w → fromSiteAlone w) := fun h => replyReading.2 (h burial replyReading.1)

/-- ST Suppl. 71.11. Augustine on care for a body (contrary argument 1). -/
theorem a_duty_of_humanity_can_be_fulfilled_without_serving_as_a_guarantee_of_eternal_life
    (E : Type)
    (funeral : E)
    (humaneDuty eternalGuarantee : E → Prop)
    (augustine : humaneDuty funeral ∧ ¬ eternalGuarantee funeral)
    : ¬ (∀ w, humaneDuty w → eternalGuarantee w) := fun h => augustine.2 (h funeral augustine.1)

/-- ST Suppl. 71.11. A funeral maxim and its attribution (contrary argument 2). -/
theorem the_living_can_receive_consolation_from_funeral_pomp_without_its_directly_helping_the_departed
    (E : Type)
    (display : E)
    (consolesLiving directAidToDeparted : E → Prop)
    (maxim : consolesLiving display ∧ ¬ directAidToDeparted display)
    : ¬ (∀ w, consolesLiving w → directAidToDeparted w) := fun h => maxim.2 (h display maxim.1)

/-- ST Suppl. 71.11. Matthew 10 and the martyrs of Lyon (contrary argument 3). -/
theorem deprivation_of_burial_by_persecutors_cannot_imperil_eternal_life_on_the_scriptural_limit_to_their_power
    (E : Type)
    (persecution : E)
    (canDepriveOfBurial canImperilEternalLife : E → Prop)
    (lyons : canDepriveOfBurial persecution)
    (matthew : ¬ canImperilEternalLife persecution)
    : ¬ (∀ w, canDepriveOfBurial w → canImperilEternalLife w) := fun h => matthew (h persecution lyons)

/-- ST Suppl. 71.11. The mediated effects of a memorial (co.). -/
theorem a_memorial_can_help_the_departed_through_remembrance_and_prayer_without_making_burial_a_condition_of_rest
    (E : Type)
    (memorial person : E)
    (promptsRemembrance givesRestBySite : E → E → Prop)
    (remembered promptedPrayer : E → Prop)
    (monument : promptsRemembrance memorial person)
    (recall : ∀ m p, promptsRemembrance m p → remembered p)
    (intercession : ∀ p, remembered p → promptedPrayer p)
    (noIntrinsicEffect : ¬ givesRestBySite memorial person)
    : promptedPrayer person ∧ ¬ givesRestBySite memorial person := ⟨intercession person (recall memorial person monument), noIntrinsicEffect⟩

/-- ST Suppl. 71.11. The uses of the offerings (reply 1). -/
theorem offering_wax_or_oil_can_be_understood_as_worship_or_as_a_gift_to_church_or_poor
    (E : Type)
    (gift : E)
    (churchUse poorRelief worship countsAsService : E → Prop)
    (possibleUse : churchUse gift ∨ poorRelief gift ∨ worship gift)
    (first : churchUse gift → countsAsService gift)
    (second : poorRelief gift → countsAsService gift)
    (third : worship gift → countsAsService gift)
    : countsAsService gift := possibleUse.elim first (fun h => h.elim second third)

/-- ST Suppl. 71.11. Resurrection and the promised land (reply 2). -/
theorem recognition_of_divine_providence_over_the_body_is_compatible_with_denying_sensation_to_a_dead_body
    (E : Type)
    (deceasedBody : E)
    (underProvidence presentlyFeels : E → Prop)
    (augustinianReading : underProvidence deceasedBody ∧ ¬ presentlyFeels deceasedBody)
    : ¬ (∀ b, underProvidence b → presentlyFeels b) := fun h => augustinianReading.2 (h deceasedBody augustinianReading.1)

/-- ST Suppl. 71.11. Love of one’s own body and the service of burial (reply 3). -/
theorem a_persons_earlier_concern_for_the_body_can_ground_a_service_it_is_no_longer_in_their_power_to_perform
    (E : Type)
    (person burial : E)
    (desiredDuringLife canNowPerform othersFulfill : E → E → Prop)
    (naturalAffection : desiredDuringLife person burial)
    (incapacity : ¬ canNowPerform person burial)
    (careByOthers : othersFulfill person burial)
    : desiredDuringLife person burial ∧ ¬ canNowPerform person burial ∧ othersFulfill person burial := ⟨naturalAffection, incapacity, careByOthers⟩

/-- ST Suppl. 71.11. Devotion to a saint and the place of burial (reply 4). -/
theorem an_intention_to_commend_a_person_to_a_saint_can_be_realized_without_an_automatic_benefit_from_the_site
    (E : Type)
    (burial : E)
    (commendsToSaint automaticAtSite : E → Prop)
    (intercession : commendsToSaint burial ∧ ¬ automaticAtSite burial)
    : commendsToSaint burial ∧ ¬ (commendsToSaint burial → automaticAtSite burial) := ⟨intercession.1, fun h => intercession.2 (h intercession.1)⟩

/-- ST Suppl. 71.11. The intention that made the choice harmful (reply 5). -/
theorem the_article_restricts_the_alleged_harm_of_sacred_burial_to_the_decedents_vain_arrangement
    (E : Type)
    (person : E)
    (vainlySought harmedByChoice : E → Prop)
    (condition : ∀ p, harmedByChoice p → vainlySought p)
    (withoutVanity : ¬ vainlySought person)
    : ¬ harmedByChoice person := fun h => withoutVanity (condition person h)

/-- ST Suppl. 71.12. The shared light of a candle (objection 1). -/
theorem public_illumination_does_not_model_a_payment_assigned_to_one_named_debtor
    (E : Type)
    (named bystander : E)
    (illuminated credited : E → Prop)
    (light : illuminated named ∧ illuminated bystander)
    (directed : credited named ∧ ¬ credited bystander)
    : ¬ (∀ x, illuminated x → credited x) ∧ named ≠ bystander := ⟨fun h => directed.2 (h bystander light.2), fun e => directed.2 (e ▸ directed.1)⟩

/-- ST Suppl. 71.12. Prior merit and a particular present gift (objection 2). -/
theorem a_recipients_greater_capacity_for_a_gift_does_not_by_itself_establish_actual_designation_of_that_gift
    (E : Type)
    (worthy : E)
    (eligible explicitlyNamed : E → Prop)
    (unoffered : eligible worthy ∧ ¬ explicitlyNamed worthy)
    : ¬ (∀ p, eligible p → explicitlyNamed p) := fun h => unoffered.2 (h worthy unoffered.1)

/-- ST Suppl. 71.12. The poor in Luke 6:20 (objection 3). -/
theorem different_access_to_means_of_relief_does_not_determine_the_order_of_the_final_goods_compared_in_the_beatitude
    (temporalPoor temporalRich finalPoor finalRich : Nat)
    (unequalMeans : temporalPoor < temporalRich)
    (beatitude : finalRich < finalPoor)
    : temporalPoor < temporalRich ∧ ¬ finalPoor ≤ finalRich := by omega

/-- ST Suppl. 71.12. Justice and a named account (contrary argument 1). -/
theorem a_debt_payment_to_a_named_account_can_leave_a_bystanders_separate_debt_undischarged
    (E : Type)
    (named bystander : E)
    (credited : E → Prop)
    (payment : credited named ∧ ¬ credited bystander)
    : named ≠ bystander := fun h => payment.2 (h ▸ payment.1)

/-- ST Suppl. 71.12. Satisfaction for a living person (contrary argument 2). -/
theorem on_the_transferred_satisfaction_rule_the_designation_condition_survives_extension_from_the_living_to_the_dead
    (E : Type)
    (work dead : E)
    (credited named : E → E → Prop)
    (byIntention : ∀ w p, credited w p → named w p)
    (unnamed : ¬ named work dead)
    : ¬ credited work dead := fun h => unnamed (byIntention work dead h)

def paymentByDesignation (amount beneficiary reader : Nat) : Nat :=
  if beneficiary = reader then amount else 0
theorem a_fixed_payment_to_a_named_person_is_exclusive_even_when_charity_allows_a_bystander_to_share_consolation
    (amount named other : Nat) (different : named ≠ other)
    (consolation : Nat → Prop) (shared : consolation named ∧ consolation other) :
    paymentByDesignation amount named named = amount ∧
    paymentByDesignation amount named other = 0 ∧ consolation other := by
  simp [paymentByDesignation, different, shared.2]

/-- ST Suppl. 71.12. The two analogies apply to different effects (reply 1). -/
theorem common_light_and_exclusive_payment_can_both_be_true_of_the_same_situation_under_different_descriptions
    (amount named other : Nat)
    (distinction : named ≠ other)
    (positive : 0 < amount)
    : paymentByDesignation amount named named ≠ paymentByDesignation amount named other := by simp [paymentByDesignation, distinction, Nat.ne_of_gt positive]

/-- ST Suppl. 71.12. Conditional merit (reply 2). -/
theorem a_conditional_qualification_to_receive_does_not_force_an_offering_to_be_made
    (E : Type)
    (person : E)
    (eligible receivedOffering : E → Prop)
    (conditionalCapacity : eligible person)
    (noOffering : ¬ receivedOffering person)
    : ¬ (∀ p, eligible p → receivedOffering p) := fun h => noOffering (h person conditionalCapacity)

/-- ST Suppl. 71.12. Two kinds of advantage (reply 3). -/
theorem priority_in_one_temporary_respect_is_compatible_with_a_different_order_in_relation_to_the_kingdom
    (reliefRich reliefPoor kingdomRich kingdomPoor : Nat)
    (relative : reliefPoor < reliefRich ∧ kingdomRich < kingdomPoor)
    : ¬ (reliefPoor < reliefRich → kingdomPoor < kingdomRich) := fun h => Nat.lt_asymm relative.2 (h relative.1)

end Aquinas.Supplement
