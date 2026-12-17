import Scholasticism.Aquinas.PriorClaimsAndTheMeasuresOfFirstFruitsDisputed
import Scholasticism.Aquinas.TithesAndSupport

namespace Aquinas.SustainingTheMinistryAndSpecifyingARateDisputed

/-- II-II.87.1, arg. 1. The objection grants that natural reason does not distinguish a tenth from a ninth or eleventh. To exclude a later obligation it must exclude every fresh legal determination of the amount. -/
theorem the_objection_from_leviticus_needs_the_source_of_an_exact_proportion_to_exhaust_the_sources_of_obligation
    {R : Type}
    (onlyOldJudicialOrCeremonial bindingUnderNewRule : R → Prop)
    (rate : R)
    (classification : onlyOldJudicialOrCeremonial rate)
    (cessation : ∀ r, onlyOldJudicialOrCeremonial r → ¬ bindingUnderNewRule r) :
    ¬ bindingUnderNewRule rate := cessation rate classification

/-- II-II.87.1, arg. 2. The objection reads Matthew 23 with Hilary as referring to earlier observance, then appeals to the absence of a new exact rate. Its inference presupposes that any subsequently binding rate must have been express in apostolic teaching. -/
theorem the_objection_from_apostolic_teaching_excludes_the_exact_tenth_only_under_a_requirement_of_express_promulgation
    {R : Type}
    (apostolicallySpecified bindingRate : R → Prop)
    (tenth : R)
    (silence : ¬ apostolicallySpecified tenth)
    (authorityTest : ∀ r, bindingRate r → apostolicallySpecified r) :
    ¬ bindingRate tenth := fun h => silence (authorityTest tenth h)

/-- II-II.87.1, arg. 3. The objection adduces Jacob’s vow in Genesis 28. Its distinct source of obligation can be identified without deciding the institution of any later general obligation. -/
theorem jacobs_vow_supplies_an_example_of_a_personal_promise_before_the_written_law
    {A : Type}
    (promisedByJacob dueFromPromise generalWrittenPrecept : A → Prop)
    (tenth : A)
    (genesis : promisedByJacob tenth)
    (vow : ∀ a, promisedByJacob a → dueFromPromise a)
    (beforeLaw : ¬ generalWrittenPrecept tenth) :
    dueFromPromise tenth ∧ ¬ generalWrittenPrecept tenth := ⟨vow tenth genesis, beforeLaw⟩

/-- II-II.87.1, arg. 4. The objector compares tithes for Levites, the festive meal and the poor. The end of the second obligation would settle the first only if their current status had to coincide. -/
theorem the_objection_from_three_tithes_requires_a_uniform_rule_of_cessation_across_different_uses
    {R : Type}
    (currentlyBinding : R → Prop)
    (levitical festival : R)
    (festalCessation : ¬ currentlyBinding festival)
    (assumedParity : currentlyBinding levitical → currentlyBinding festival) :
    ¬ currentlyBinding levitical := fun h => festalCessation (assumedParity h)

/-- II-II.87.1, arg. 5. The objection infers universal mortal fault from nonpayment where tithes are not collected. It depends on whether a present demand and a culpable refusal are already in place. -/
theorem the_objection_from_nonpayment_presumes_that_undemanded_payment_is_due_immediately_in_every_locality
    {P : Type}
    (atOnceDue unpaid culpablyRefuses : P → Prop)
    (resident : P)
    (immediacy : atOnceDue resident)
    (omission : unpaid resident)
    (assumption : ∀ p, atOnceDue p → unpaid p → culpablyRefuses p) :
    culpablyRefuses resident := assumption resident immediacy omission

/-- II-II.87.1, s. c.. The contrary cites the canonical attribution to Augustine. If the good already bears another’s claim, retaining it incurs the defect the citation identifies. -/
theorem the_authority_ascribed_to_augustine_treats_a_tithe_already_due_as_anothers_claim
    {G : Type}
    (dueTithe anotherHasClaim : G → Prop)
    (good : G)
    (due : dueTithe good)
    (augustine : ∀ g, dueTithe g → anotherHasClaim g) :
    anotherHasClaim good := augustine good due

/-- II-II.87.1, ad 1. Aquinas refers the first objection to the preceding argument. -/
theorem the_respondeos_two_sufficient_rates_supply_the_first_objections_cross_referenced_answer :
    ∃ r s : Nat, r ≠ s ∧ 10 ≤ 100 / r ∧ 10 ≤ 100 / s :=
  Aquinas.TithesAndSupport.two_rates_can_meet_one_maintenance_requirement

/-- II-II.87.1, ad 2. The reply reads Matthew 10 and 1 Corinthians 9 as imposing support for ministry. The amount is assigned to a further ecclesiastical determination. -/
theorem the_matthean_wage_and_pauline_support_principles_supply_entitlement_before_any_exact_rate_is_fixed
    {P : Type}
    (ministers owedSupport exactFractionSpecifiedByGospel : P → Prop)
    (worker : P)
    (service : ministers worker)
    (gospel : ∀ p, ministers p → owedSupport p)
    (rate : ¬ exactFractionSpecifiedByGospel worker) :
    owedSupport worker ∧ ¬ exactFractionSpecifiedByGospel worker := ⟨gospel worker service, rate⟩

/-- II-II.87.1, ad 3. The reply distinguishes a gift to Melchizedek from the words of Jacob’s promise to God for worship. The two tithes can differ in their immediate destination. -/
theorem abrahams_gift_to_melchizedek_and_jacobs_vow_do_not_name_the_same_immediate_recipient
    {G P : Type}
    (immediateDestination : G → P)
    (abrahamsGift jacobsGift : G)
    (melchizedek divineWorship : P)
    (genesisFourteen : immediateDestination abrahamsGift = melchizedek)
    (genesisTwentyEight : immediateDestination jacobsGift = divineWorship)
    (grounds : melchizedek ≠ divineWorship) :
    immediateDestination abrahamsGift ≠ immediateDestination jacobsGift := fun h => grounds (genesisFourteen.symm.trans (h.trans genesisTwentyEight))

/-- II-II.87.1, ad 4. Aquinas distinguishes cessation of a former sacrificial provision from a wider duty to give surplus for the poor under his reading of Luke 11. Identity of the old nominal rate does not identify the new obligation. -/
theorem a_festive_observance_and_a_provision_for_the_poor_can_have_different_successors_in_aquinass_account
    {R : Type}
    (calledTithe continuesAsDuty : R → Prop)
    (festive charitable : R)
    (first : calledTithe festive)
    (second : calledTithe charitable)
    (cessation : ¬ continuesAsDuty festive)
    (ongoing : continuesAsDuty charitable) :
    ∃ a b, calledTithe a ∧ calledTithe b ∧ ¬ continuesAsDuty a ∧ continuesAsDuty b := ⟨festive, charitable, first, second, cessation, ongoing⟩

/-- II-II.87.1, ad 5. Aquinas adduces Paul’s refusal to exercise his right to material support when collection would impede the Gospel. The right and its immediate exercise can therefore differ. -/
theorem declining_to_press_a_claim_can_be_consistent_with_holding_that_claim
    {P : Type}
    (holdsSupportRight exercisesRightNow : P → Prop)
    (paul : P)
    (title : holdsSupportRight paul)
    (forbearance : ¬ exercisesRightNow paul) :
    ¬ (∀ p, holdsSupportRight p → exercisesRightNow p) := fun h => forbearance (h paul title)

/-- II-II.87.2, arg. 1. The objector notes the absence of a specified personal tithe in the old law. Carrying that absence into a later institution requires the two scopes to coincide. -/
theorem the_objection_about_income_from_work_treats_the_scope_of_the_old_agricultural_precept_as_exhaustive
    {G : Type}
    (oldSpecified newerLiability : G → Prop)
    (earnings : G)
    (earlierScope : ¬ oldSpecified earnings)
    (identityAssumed : ∀ g, newerLiability g → oldSpecified g) :
    ¬ newerLiability earnings := fun h => earlierScope (identityAssumed earnings h)

/-- II-II.87.2, arg. 2. The objection uses the exclusion of wrongful goods from offerings and argues to the lesser case of tithes for ministers. The transfer needs a comparison between those normative classes. -/
theorem the_objection_from_wrongful_gains_extends_a_rule_of_offerings_to_the_whole_field_of_tithes
    {G : Type}
    (eligibleForOffering liableForTithe : G → Prop)
    (wrongfulGain : G)
    (offering : ¬ eligibleForOffering wrongfulGain)
    (transfer : ∀ g, liableForTithe g → eligibleForOffering g) :
    ¬ liableForTithe wrongfulGain := fun h => offering (transfer wrongfulGain h)

/-- II-II.87.2, arg. 3. The objection distinguishes crops, fruits and animals from minor garden produce. A negative conclusion for the latter requires exclusivity of the explicit list. -/
theorem the_enumerated_goods_in_leviticus_exclude_garden_herbs_only_if_the_list_is_exhaustive
    {G : Type}
    (explicitlyListed underFixedPrecept : G → Prop)
    (herb : G)
    (unlisted : ¬ explicitlyListed herb)
    (exhaustive : ∀ g, underFixedPrecept g → explicitlyListed g) :
    ¬ underFixedPrecept herb := fun h => unlisted (exhaustive herb h)

/-- II-II.87.2, arg. 4. The objector distinguishes what first accrued to a person from what remains in that person’s power after loss, transfer or another claim. -/
theorem a_loss_before_payment_distinguishes_goods_ever_received_from_goods_currently_at_ones_disposal
    {G : Type}
    (onceReceived presentlyDisposable : G → Prop)
    (lostGood : G)
    (accrual : onceReceived lostGood)
    (loss : ¬ presentlyDisposable lostGood) :
    ¬ (∀ g, onceReceived g → presentlyDisposable g) := fun h => loss (h lostGood accrual)

/-- II-II.87.2, s. c.. The contrary takes Genesis 28’s universal expression over goods given by God and applies the theological premise that possessions are received as gifts. -/
theorem the_scope_of_jacobs_vow_extends_to_each_good_within_the_class_of_divine_gifts
    {G : Type}
    (possessed divineGift withinVow : G → Prop)
    (gift : ∀ g, possessed g → divineGift g)
    (genesis : ∀ g, divineGift g → withinVow g) :
    ∀ g, possessed g → withinVow g := fun g h => genesis g (gift g h)

/-- II-II.87.2, ad 1. Aquinas contrasts an agrarian allocation to the Levites with communities including people who live by trade. His argument for the later historical institution depends on this change in the sources of support. -/
theorem landless_earners_would_make_no_contribution_under_a_rule_that_reached_only_agricultural_yield
    {P : Type}
    (hasLandIncome earnsByTrade contributesByLandRule : P → Prop)
    (artisan : P)
    (trade : earnsByTrade artisan)
    (landless : ¬ hasLandIncome artisan)
    (scope : ∀ p, contributesByLandRule p → hasLandIncome p) :
    earnsByTrade artisan ∧ ¬ contributesByLandRule artisan := ⟨trade, fun h => landless (scope artisan h)⟩

/-- II-II.87.2, ad 2. The reply distinguishes an unjust acquisition owed back from other disputed sources of income for which restitution is not due. In the former case the recipient cannot count the good as his own tithe base. -/
theorem goods_that_remain_anothers_by_injustice_have_a_claim_of_restitution_before_they_can_be_counted_as_ones_own
    {G : Type}
    (owedBack retainedAsOwn inOwnTitheBase : G → Prop)
    (good : G)
    (claim : owedBack good)
    (restitution : ∀ g, owedBack g → ¬ retainedAsOwn g)
    (ownGoods : ∀ g, inOwnTitheBase g → retainedAsOwn g) :
    ¬ inOwnTitheBase good := fun h => restitution good claim (ownGoods good h)

/-- II-II.87.2, ad 3. The reply distinguishes voluntarily tithing small herbs from disregarding weightier obligations. Aquinas reads the rebuke as directed at the latter. -/
theorem matthews_rebuke_can_target_neglect_of_weightier_precepts_while_leaving_a_minor_gift_commendable
    {A : Type}
    (commendable censuredForNeglect : A → Prop)
    (smallGift neglect : A)
    (minor : commendable smallGift)
    (failure : censuredForNeglect neglect)
    (distinction : smallGift ≠ neglect) :
    ∃ a b, commendable a ∧ censuredForNeglect b ∧ a ≠ b := ⟨smallGift, neglect, minor, failure, distinction⟩

/-- II-II.87.2, ad 4. In the sale of untithed grain Aquinas allows a claim directed to either party but says payment by one ends the other’s duty. A single outstanding balance represents the common claim. -/
theorem a_single_debt_payable_by_either_party_is_discharged_once_either_has_paid
    {P : Type}
    (owesThisBalance : P → Prop)
    (balanceOpen : Prop)
    (buyer seller : P)
    (singleClaim : ∀ p, owesThisBalance p → balanceOpen)
    (paidOnce : ¬ balanceOpen) :
    ¬ owesThisBalance buyer ∧ ¬ owesThisBalance seller := ⟨fun h => paidOnce (singleClaim buyer h), fun h => paidOnce (singleClaim seller h)⟩

end Aquinas.SustainingTheMinistryAndSpecifyingARateDisputed
