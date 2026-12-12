import Scholasticism.Aquinas.PublicObligationTheConscienceOfTheRulerAndEquitableJudgment
import Scholasticism.Aquinas.ChangingConditionsCustomAndEntrustedDispensation

namespace Aquinas.ImprovingTemporalLawCustomAndTheChargeOfASteward

/-- I-II.97.1, arg. 2. Aristotle applies the demand for stability to money in exchange. He expressly allows its value to vary while it is comparatively steady. Two positive changes of unequal size give a counterexample to an inference from smaller variation to complete immutability. -/
theorem money_can_provide_a_steadier_measure_of_exchange_while_its_own_value_still_changes
    (moneyChange goodsChange : Nat)
    (moves : 0 < moneyChange)
    (steadier : moneyChange < goodsChange) :
    (moneyChange < goodsChange ∧ moneyChange ≠ 0) ∧ 0 < goodsChange := by omega

/-- I-II.97.1, s. c.. In the dialogue Augustine returns from the example of popular elections to the one norm according to which things ought to be well ordered. The just withdrawal of an electoral power after corruption, with that unchanged norm at both times, is incompatible with identifying the content of every temporal rule across both occasions. -/
theorem augustines_single_unchanging_norm_for_order_can_authorize_temporal_rules_that_assign_the_same_people_opposite_electoral_powers_at_different_times
    {T : Type}
    (earlier later : T)
    (trustworthy sellsVotes entitled ordered : T → Prop)
    (before : trustworthy earlier)
    (after : sellsVotes later)
    (permission : ∀ t, trustworthy t → entitled t)
    (disqualification : ∀ t, sellsVotes t → ¬ entitled t)
    (aim : ordered earlier ∧ ordered later) :
    (ordered earlier ∧ ordered later ∧ entitled earlier ∧ ¬ entitled later) ∧ ¬ (∀ s t, ordered s → ordered t → (entitled s ↔ entitled t)) := by
  have h := Aquinas.ChangingConditionsCustomAndEntrustedDispensation.augustines_contrast_between_a_temperate_electorate_and_sale_of_votes_exhibits_a_just_change_in_a_temporal_law earlier later trustworthy sellsVotes entitled before after permission disqualification
  exact ⟨⟨aim.1,aim.2,h.1.1,h.1.2⟩,fun all => h.1.2 ((all _ _ aim.1 aim.2).1 h.1.1)⟩

/-- I-II.97.1, co.. Aquinas’s first ground for change is growth in human practical judgment. A later law can correct some cases where the earlier one failed while leaving a different case unresolved. Strict reduction in the range of failures therefore does not require universal perfection or a simultaneous change in the people. -/
theorem a_revised_statute_can_remove_one_known_failure_without_eliminating_every_failure_under_unchanged_public_conditions
    {C : Type}
    (repaired outstanding : C)
    (formerlyFails stillFails : C → Prop)
    (gain : formerlyFails repaired ∧ ¬ stillFails repaired)
    (residual : stillFails outstanding)
    (noNew : ∀ c, stillFails c → formerlyFails c) :
    (formerlyFails outstanding ∧ stillFails outstanding ∧ ¬ stillFails repaired) ∧ ¬ (∀ c, formerlyFails c → stillFails c) ∧ repaired ≠ outstanding := by
  exact ⟨⟨noNew _ residual,residual,gain.2⟩,fun all => gain.2 (all _ gain.1),fun eq => gain.2 (eq ▸ residual)⟩

/-- I-II.97.1, co.. The fuller dialogue expressly permits the alternative of one good governor after the exclusion of the corrupted electorate. Aquinas gives the few. The moral contrast with the selling of votes may be maintained by both alternative arrangements without a single number following from the contrast. -/
theorem the_restoration_of_authority_to_a_few_or_even_to_one_in_augustines_example_does_not_make_the_number_of_the_new_holders_part_of_his_argument_against_the_sale_of_votes
    {R : Type}
    (council sole : R)
    (count : R → Nat)
    (chosenForCommonGood excludesSale : R → Prop)
    (arrangements : chosenForCommonGood council ∧ chosenForCommonGood sole)
    (difference : 1 < count council ∧ count sole = 1)
    (remedy : ∀ r, chosenForCommonGood r → excludesSale r) :
    (excludesSale council ∧ excludesSale sole) ∧ ¬ (∀ r, excludesSale r → 1 < count r) := by
  have one := remedy _ arrangements.2
  refine ⟨⟨remedy _ arrangements.1,one⟩,?_⟩
  intro all
  have h := all _ one
  omega

/-- I-II.97.2, s. c.. Gratian D.12 puts the rebuke attributed to Nicholas next to a Jerome letter expressly resisting the imposition of one locality’s contrary custom on another. Modeling distinct inherited usages avoids converting the rebuke into a demand for identical practices everywhere. -/
theorem the_protection_of_inherited_custom_in_gratian_can_hold_together_with_different_legitimate_practices_in_different_churches
    {C U : Type}
    (churchA churchB : C)
    (customA customB : U)
    (usage : C → U)
    (preserved : C → Prop)
    (localUses : usage churchA = customA ∧ usage churchB = customB)
    (differ : customA ≠ customB)
    (observance : preserved churchA ∧ preserved churchB) :
    (preserved churchA ∧ preserved churchB ∧ usage churchA ≠ usage churchB) ∧ ¬ (∀ c d, preserved c → preserved d → usage c = usage d) := by
  have n : usage churchA ≠ usage churchB := fun h => differ (localUses.1.symm.trans (h.trans localUses.2))
  exact ⟨⟨observance.1,observance.2,n⟩,fun all => n (all _ _ observance.1 observance.2)⟩

/-- I-II.97.2, co.. Cajetan says to weigh necessity or utility over the lasting period for which a law is made. An example with one unit of benefit per period and a single two-unit disruption distinguishes the present and the longer horizon. The quantities illustrate his point without asserting that Aquinas prescribes a numerical decision procedure. -/
theorem one_time_cost_and_recurring_benefit_can_produce_different_comparisons_at_the_date_of_reform_and_over_a_longer_interval
    (unit : Nat)
    (positive : 0 < unit) :
    unit < 2 * unit ∧ 2 * unit < 3 * unit := by omega

/-- I-II.97.2, ad 1. Aristotle challenges extending the analogy of technical improvement to statutes. Apply the established gain-and-loss test and compare the same positive improvement in a craft where merit of design alone suffices. This separates the analogy’s relevant missing premise from the existence of a genuine better design. -/
theorem a_technical_gain_that_improves_a_design_can_still_leave_a_law_change_inadmissible_because_obedience_depends_upon_habit
    (legal : Nat → Nat → Prop)
    (technical : Nat → Prop)
    (criterion : ∀ gain loss, legal gain loss → loss ≤ gain)
    (art : ∀ gain, 0 < gain → technical gain) :
    ∃ gain loss, technical gain ∧ 0 < gain ∧ ¬ legal gain loss := by
  obtain ⟨gain,loss,pos,n⟩ := Aquinas.ChangingConditionsCustomAndEntrustedDispensation.a_reform_with_positive_gain_can_still_fail_a_common_good_test_that_counts_the_cost_of_breaking_custom legal criterion
  exact ⟨gain,loss,art _ pos,pos,n⟩

/-- I-II.97.2, co.. The printed apparatus reports omission of the adjective in the quotation attributed to the jurist. Ulpian’s text includes it and Aquinas’s own preceding test includes conspicuous benefit. Actual benefit and manifest benefit can thus distinguish two readings of the citation even when both require some utility. -/
theorem the_omission_of_evident_in_one_legal_quotation_leaves_a_greater_benefit_distinct_from_a_benefit_already_established_as_evident
    {R : Type}
    (proved plausible : R)
    (beneficial manifest : R → Prop)
    (works : beneficial proved ∧ beneficial plausible)
    (evidence : manifest proved ∧ ¬ manifest plausible) :
    ((beneficial proved ∧ manifest proved) ∧ beneficial plausible ∧ ¬ (beneficial plausible ∧ manifest plausible)) ∧ ¬ (∀ r, beneficial r → manifest r) := by
  exact ⟨⟨⟨works.1,evidence.1⟩,works.2,fun h => evidence.2 h.2⟩,fun all => evidence.2 (all _ works.2)⟩

/-- I-II.97.3, s. c.. Augustine reports that Ambrose abstains at Rome but eats at Milan and counsels local observance where Scripture fixes no day. The common rule of following a legitimate usage therefore does not fix the same action in both churches. -/
theorem ambroses_advice_to_monica_yields_different_saturday_practices_at_rome_and_milan_under_one_rule_of_local_observance
    {C : Type}
    (rome milan : C)
    (fasts localFast follows : C → Prop)
    (practices : localFast rome ∧ ¬ localFast milan)
    (observance : follows rome ∧ follows milan)
    (conforms : ∀ c, follows c → (fasts c ↔ localFast c)) :
    (fasts rome ∧ ¬ fasts milan) ∧ ¬ (∀ c d, follows c → follows d → (fasts c ↔ fasts d)) := by
  have r := (conforms _ observance.1).2 practices.1
  have n := fun h => practices.2 ((conforms _ observance.2).1 h)
  exact ⟨⟨r,n⟩,fun all => n ((all _ _ observance.1 observance.2).1 r)⟩

/-- I-II.97.3, co.. Aquinas names three legal effects of custom. The interpretive use clarifies a continuing norm while the abrogative use witnesses replacement when its original reason fails and the requisite public authority is present. A settled practice therefore cannot be inferred to repeal every rule whose application it clarifies. -/
theorem the_same_repeated_practice_can_interpret_a_rule_in_force_while_a_contrary_authorized_practice_can_displace_a_rule_whose_ground_has_failed
    {R : Type}
    (interpreted replaced : R)
    (practice clarifies groundFails repealed : R → Prop)
    (established : practice interpreted ∧ practice replaced)
    (distinction : clarifies interpreted ∧ ¬ groundFails interpreted)
    (lost : groundFails replaced)
    (authority : ∀ r, repealed r ↔ practice r ∧ groundFails r) :
    (clarifies interpreted ∧ ¬ repealed interpreted ∧ repealed replaced) ∧ ¬ (∀ r, practice r → repealed r) := by
  have n := fun h => distinction.2 ((authority _).1 h).2
  exact ⟨⟨distinction.1,n,(authority _).2 ⟨established.2,lost⟩⟩,fun all => n (all _ established.1)⟩

/-- I-II.97.3, ad 2. Cajetan explains that even where the first instances were wrong, the later question concerns a practice once it has consolidated and acquired legal force. Distinguishing the occasions shows why a permitted act after that change does not make the initial breach innocent. -/
theorem cajetans_distinction_of_the_first_unlawful_breach_from_the_later_established_custom_keeps_later_authority_from_retroactively_justifying_the_first_breach
    {T : Type}
    (first late : T)
    (established forbidden licit : T → Prop)
    (initial : forbidden first ∧ ¬ established first)
    (later : established late ∧ ¬ forbidden late)
    (standard : ∀ t, licit t ↔ ¬ forbidden t) :
    (¬ licit first ∧ licit late) ∧ first ≠ late ∧ ¬ (∀ s t, licit t → licit s) := by
  have n := fun h => (standard _).1 h initial.1
  have l := (standard _).2 later.2
  exact ⟨⟨n,l⟩,fun eq => initial.2 (eq ▸ later.1),fun all => n (all _ _ l)⟩

/-- I-II.97.3, ad 1. Isidore Synonyma II.80 explicitly speaks of practices corrupted by habit before giving the maxim. The two local fasts that Augustine treats as admissible give an independent witness for the limited scope. An entrenched corrupt practice and an admissible one can both be customs. -/
theorem isidores_rejection_of_a_corrupt_usage_does_not_condemn_a_different_custom_as_soon_as_it_too_has_been_habitually_observed
    {U : Type}
    (fasting corruption : U)
    (openInScripture inherited bindingUsage overrulesScripture corrupt prohibited : U → Prop)
    (scripture : openInScripture fasting)
    (custom : inherited fasting)
    (ruleForUsage : ∀ u, openInScripture u → inherited u → bindingUsage u)
    (scope : ∀ u, openInScripture u → ¬ overrulesScripture u)
    (abuse : inherited corruption ∧ corrupt corruption)
    (limits : ∀ u, corrupt u → prohibited u)
    (admissibility : ∀ u, bindingUsage u → ¬ prohibited u) :
    (inherited corruption ∧ prohibited corruption ∧ inherited fasting ∧ ¬ prohibited fasting) ∧ ¬ (∀ u, inherited u → prohibited u) := by
  have h := Aquinas.ChangingConditionsCustomAndEntrustedDispensation.augustines_fasting_example_qualifies_customary_discipline_by_the_absence_of_a_determinate_scriptural_settlement fasting openInScripture inherited bindingUsage overrulesScripture scripture custom ruleForUsage scope
  have n := admissibility _ h.1.1
  exact ⟨⟨abuse.1,limits _ abuse.2,custom,n⟩,fun all => n (all _ custom)⟩

/-- I-II.97.4, arg. 2. The same verse which forbids personal favoritism requires a difficult matter to be brought to Moses. Two parties may receive an equal hearing while the cases are processed differently on a ground that does not depend on a person’s rank. -/
theorem deuteronomys_equal_hearing_of_great_and_small_is_consistent_with_referring_the_difficult_case_to_moses
    {C : Type}
    (simple hard : C)
    (heard difficult referred : C → Prop)
    (hearing : heard simple ∧ heard hard)
    (cases : ¬ difficult simple ∧ difficult hard)
    (referral : ∀ c, referred c ↔ difficult c) :
    (heard simple ∧ heard hard ∧ ¬ referred simple ∧ referred hard) ∧ ¬ (∀ c d, heard c → heard d → (referred c ↔ referred d)) := by
  have n := fun h => cases.1 ((referral _).1 h)
  have r := (referral _).2 cases.2
  exact ⟨⟨hearing.1,hearing.2,n,r⟩,fun all => n ((all _ _ hearing.1 hearing.2).2 r)⟩

/-- I-II.97.4, s. c.. First Corinthians 9 distinguishes the necessity of preaching from Paul’s decision to preach without charging the hearers. His right to support is therefore distinguishable from his office. Aquinas applies the term stewardship to a governor only by the further argument in the answer. -/
theorem pauls_entrusted_task_of_preaching_can_remain_binding_while_he_waives_a_right_to_support_in_carrying_it_out
    {P : Type}
    (paul : P)
    (entrusted mustPreach hasRight exercisesRight preachesFreely : P → Prop)
    (commission : entrusted paul)
    (necessity : ∀ p, entrusted p → mustPreach p)
    (right : hasRight paul)
    (withoutCharge : preachesFreely paul)
    (restraint : ∀ p, preachesFreely p → ¬ exercisesRight p) :
    (mustPreach paul ∧ hasRight paul ∧ ¬ exercisesRight paul) ∧ ¬ (∀ p, mustPreach p → exercisesRight p) := by
  have o := necessity _ commission
  have n := restraint _ withoutCharge
  exact ⟨⟨o,right,n⟩,fun all => n (all _ o)⟩

/-- I-II.97.4, co.. Luke 12:42–43 asks which steward is faithful and prudent, specifies the food allowance and its time, then blesses the servant found doing it. Office, the amount distributed and the time of distribution are distinguishable conditions. -/
theorem lukes_steward_must_give_the_measured_food_at_the_due_time_so_an_appointment_is_not_alone_fulfillment_of_the_office
    {P : Type}
    (diligent tardy : P)
    (appointed servesPortion onTime fulfills : P → Prop)
    (offices : appointed diligent ∧ appointed tardy)
    (allowance : servesPortion diligent ∧ servesPortion tardy)
    (timing : onTime diligent ∧ ¬ onTime tardy)
    (work : ∀ p, fulfills p ↔ appointed p ∧ servesPortion p ∧ onTime p) :
    (fulfills diligent ∧ ¬ fulfills tardy) ∧ ¬ (∀ p, appointed p → servesPortion p → fulfills p) := by
  have n := fun h => timing.2 ((work _).1 h).2.2
  exact ⟨⟨(work _).2 ⟨offices.1,allowance.1,timing.1⟩,n⟩,fun all => n (all _ offices.2 allowance.2)⟩

/-- I-II.97.4, ad 2. The earlier proportional-burden example gives different amounts for shares of different magnitudes. With both shares assessed at the same rate, a test equating every difference with personal favoritism would misclassify the pair. -/
theorem different_allocations_assessed_at_an_equal_rate_show_why_disparity_of_outcome_does_not_itself_prove_partiality
    (rate : Nat)
    (showsFavor : Nat → Nat → Prop)
    (positive : 0 < rate)
    (impartialRate : ¬ showsFavor rate (2 * rate)) :
    (rate ≠ 2 * rate ∧ ¬ showsFavor rate (2 * rate)) ∧ ¬ (∀ a b, a ≠ b → showsFavor a b) := by
  have h := Aquinas.PublicObligationTheConscienceOfTheRulerAndEquitableJudgment.equal_rates_can_distribute_a_common_burden_proportionately_even_when_the_two_contributions_are_unequal_in_amount rate positive
  exact ⟨⟨h.2,impartialRate⟩,fun all => impartialRate (all _ _ h.2)⟩

/-- I-II.97.4, ad 3. Aquinas uses the loan owed to someone acting against the community as an instance of a secondary norm whose ordinary application can fail. Delegation concerning the human rule, even if established, does not of itself give a divine commission. The rule requiring the return of a loan here is distinct in example from the deposited property at I–II.94.4. -/
theorem a_stewards_civil_jurisdiction_over_a_loan_exception_does_not_confer_a_commission_to_dispense_every_divine_precept
    {P : Type}
    (officer : P)
    (civilCharge mayPermit civilException divineCommission mayDispenseDivine : P → Prop)
    (civil : civilCharge officer ∧ civilException officer)
    (ordinaryOffice : ∀ p, civilCharge p → civilException p → mayPermit p)
    (reserved : ∀ p, mayDispenseDivine p → divineCommission p)
    (noCommission : ¬ divineCommission officer) :
    (mayPermit officer ∧ ¬ mayDispenseDivine officer) ∧ ¬ (∀ p, mayPermit p → mayDispenseDivine p) := by
  have c := ordinaryOffice _ civil.1 civil.2
  have n := fun h => noCommission (reserved _ h)
  exact ⟨⟨c,n⟩,fun all => n (all _ c)⟩

/-- I-II.97.4, co.. Immediately after the two occasions for relief Aquinas distinguishes fidelity of intention from prudence of diagnosis. One steward may know the reason and intend only a private advantage, while another seeks the public benefit but mistakes the reason for giving relief. -/
theorem the_failure_to_aim_at_the_common_good_and_the_failure_to_recognize_the_reason_for_a_dispensation_are_separable_faults
    {P : Type}
    (interested mistaken : P)
    (intendsCommon knowsReason faithful prudent : P → Prop)
    (first : ¬ intendsCommon interested ∧ knowsReason interested)
    (second : intendsCommon mistaken ∧ ¬ knowsReason mistaken)
    (loyalty : ∀ p, faithful p ↔ intendsCommon p)
    (judgment : ∀ p, prudent p ↔ knowsReason p) :
    (¬ faithful interested ∧ prudent interested) ∧ (faithful mistaken ∧ ¬ prudent mistaken) ∧ interested ≠ mistaken := by
  exact ⟨⟨fun h => first.1 ((loyalty _).1 h),(judgment _).2 first.2⟩,⟨(loyalty _).2 second.1,fun h => second.2 ((judgment _).1 h)⟩,fun eq => first.1 (eq ▸ second.1)⟩

end Aquinas.ImprovingTemporalLawCustomAndTheChargeOfASteward
