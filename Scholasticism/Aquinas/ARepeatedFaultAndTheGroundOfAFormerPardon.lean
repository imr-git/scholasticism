import Scholasticism.Lombard.ForgivenSinsAndAnointingArguments
import Scholasticism.Aquinas.ThePracticesOfDailyPenanceAndTheScopeOfRitualCleansing

namespace Aquinas.ARepeatedFaultAndTheGroundOfAFormerPardon

/-- III.88.1, arg. 1. Matthew 18 supplies the first school with a remitted debt demanded again. The objection extends the parable through the loss of charity in mortal sin. This formal reading establishes what the servant himself witnesses. -/
theorem the_unmerciful_servants_second_summons_supports_literal_return_under_the_first_reading_reported_by_lombard
    {D : Type}
    (servantsDebt : D)
    (formerlyRemitted recalled : D → Prop)
    (refusesMercy : Prop)
    (pardon : formerlyRemitted servantsDebt)
    (refusal : refusesMercy)
    (parable : ∀ d, formerlyRemitted d → refusesMercy → recalled d) :
    (∃ d, formerlyRemitted d ∧ recalled d) ∧ ¬ (∀ d, formerlyRemitted d → ¬ recalled d) := Lombard.the_unmerciful_servant_is_an_argument_for_return_of_the_forgiven_debt_on_the_first_reading servantsDebt formerlyRemitted recalled refusesMercy pardon refusal parable

/-- III.88.1, ad 1. Aquinas interprets Augustine by the same kind of eternal consequence and a different ground. Prosper speaks explicitly of the last offenses. The measure here codes the kind of liability. Its equality leaves the causes distinct. -/
theorem sameness_in_the_kind_of_eternal_loss_does_not_identify_the_old_and_new_offenses_as_its_ground
    {F : Type}
    (old recent : F)
    (kind : F → Nat)
    (chargedNow : F → Prop)
    (distinctActs : old ≠ recent)
    (consequence : kind old = kind recent)
    (grounds : ¬ chargedNow old ∧ chargedNow recent) :
    (kind old = kind recent ∧ ¬ chargedNow old ∧ chargedNow recent) ∧ ¬ (∀ x y, kind x = kind y → x = y) := ⟨⟨consequence,grounds⟩,Lombard.a_later_equal_liability_does_not_by_itself_identify_the_fault_for_which_it_is_owed old recent kind distinctActs consequence⟩

/-- III.88.1, arg. 2. The objection appeals to Bede’s warning on Luke 11. A prior conviction of recovery and present relapse support its temporal description. Inferring reimputation of an earlier fault needs a further identification. -/
theorem the_empty_house_can_witness_oppression_after_an_apparent_recovery_without_already_identifying_its_causal_origin
    {P : Type}
    (person : P)
    (thoughtClear negligent exposed oppressed : P → Prop)
    (history : thoughtClear person ∧ negligent person)
    (risk : ∀ p, negligent p → exposed p)
    (outcome : ∀ p, exposed p → oppressed p) :
    thoughtClear person ∧ oppressed person := ⟨history.1,outcome _ (risk _ history.2)⟩

/-- III.88.1, ad 2. Lombard IV.22 c.1 gives the same warning. Aquinas reads it as repetition of the act. Under that interpretation the later occurrence is a fresh fault even where the earlier offense stays forgiven. -/
theorem bedes_unguarded_house_can_represent_a_fresh_offense_after_baptism_without_reinstating_the_ground_of_a_past_debt
    {P : Type}
    (unguarded : P)
    (baptized careless seized vulnerable fallen oldReimputed : P → Prop)
    (washing : baptized unguarded)
    (neglect : careless unguarded)
    (capture : seized unguarded)
    (warning : ∀ p, careless p → vulnerable p)
    (afterward : ∀ p, baptized p → seized p → fallen p)
    (priorPardon : ¬ oldReimputed unguarded) :
    (vulnerable unguarded ∧ fallen unguarded ∧ ¬ oldReimputed unguarded) ∧ ¬ (∀ p, baptized p → ¬ fallen p) := by
  have h := Lombard.bedes_warning_about_the_empty_house_supplies_a_risk_of_moral_relapse_without_identifying_the_old_debt unguarded baptized careless seized vulnerable fallen washing neglect capture warning afterward
  exact ⟨⟨h.1.1,h.1.2,priorPardon⟩,h.2⟩

/-- III.88.1, arg. 3. The argument invokes III.85.3 to place a penitential action among the works named in Ezekiel 18. What it means to forget that action remains the point in dispute. -/
theorem the_classification_of_penance_under_justice_brings_it_within_the_scope_of_ezekiels_warning_on_former_just_works
    {A : Type}
    (penance : A)
    (redresses reckons justice counted : A → Prop)
    (repair : redresses penance)
    (requital : ∀ a, redresses a → reckons a)
    (ciceronian : ∀ a, reckons a → justice a)
    (ezekiel : ∀ a, justice a → ¬ counted a) :
    justice penance ∧ ¬ counted penance := by
  have h := Aquinas.ReparationBetweenPersonsAndTheWillThatChoosesIt.a_penitents_voluntary_requital_of_the_fault_can_fall_under_the_general_heading_of_justice penance redresses reckons justice repair requital ciceronian
  exact ⟨h,ezekiel _ h⟩

/-- III.88.1, ad 3. The recipient can lose the merit of an earlier act for eternal life. Aquinas tests the inference to its other effects by a debt already repaid. A subsequent fault cannot make the payment never have occurred. -/
theorem losing_the_meritorious_fruit_of_a_prior_restitution_does_not_make_its_already_repaid_debt_unpaid
    {A : Type}
    (payment : A)
    (paid recordedForReward unpaid : A → Prop)
    (history : paid payment)
    (lapse : ¬ recordedForReward payment)
    (effect : ∀ a, paid a → ¬ unpaid a) :
    (¬ recordedForReward payment ∧ ¬ unpaid payment) ∧ ¬ (∀ a, ¬ recordedForReward a → unpaid a) := by
  have n := effect _ history
  exact ⟨⟨lapse,n⟩,fun all => n (all _ lapse)⟩

/-- III.88.1, arg. 4. Psalm 31 as quoted in Romans 4 supplies the covering image. The argument tacitly takes the continuance of the currently possessed grace to be a necessary condition for the continued covering of an old act. -/
theorem the_image_of_a_removed_cover_suggests_redisclosure_if_the_effect_on_every_old_act_depends_on_an_ever_present_cover
    {F : Type}
    (past : F)
    (covered : F → Prop)
    (currentGrace : Prop)
    (loss : ¬ currentGrace)
    (interpretation : ∀ f, covered f → currentGrace) :
    ¬ covered past := fun h => loss (interpretation _ h)

/-- III.88.1, ad 4. Grace removes the stain and liability of the former sin and covers the past act in the sense that it will no longer be charged as cause of exclusion. The historical act remains something that happened. -/
theorem continued_historical_existence_of_the_past_act_is_compatible_with_permanent_exclusion_of_that_act_as_a_ground_of_liability
    {F : Type}
    (past : F)
    (occurred covered charged : F → Prop)
    (pastAct : occurred past)
    (pardon : covered past)
    (meaning : ∀ f, covered f → ¬ charged f) :
    (occurred past ∧ ¬ charged past) ∧ ¬ (∀ f, occurred f → charged f) := by
  have n := meaning _ pardon
  exact ⟨⟨pastAct,n⟩,fun all => n (all _ pastAct)⟩

/-- III.88.1, s. c. 1. Romans 11:29 gives a premise about the giver. Classifying a pardon as that divine gift rules out its revocation by a change of mind in the giver. -/
theorem the_irrevocability_of_the_divine_gift_excludes_reversal_by_the_giver_of_the_previous_pardon
    {G : Type}
    (pardon : G)
    (divineGift revokedByGiver : G → Prop)
    (mercy : divineGift pardon)
    (romans : ∀ g, divineGift g → ¬ revokedByGiver g) :
    ¬ revokedByGiver pardon := romans _ mercy

/-- III.88.1, s. c. 2. The second counterauthority is Prosper’s response to the Gauls, defending Augustine. One who ends life alienated from grace can be condemned for later crimes despite the real remission of original sin at baptism. -/
theorem prosper_distinguishes_final_loss_for_later_offenses_from_condemnation_for_original_fault_already_remitted
    {F : Type}
    (original lastFault : F)
    (pardonedAtBaptism groundOfLastLoss : F → Prop)
    (baptism : pardonedAtBaptism original)
    (remission : ∀ f, pardonedAtBaptism f → ¬ groundOfLastLoss f)
    (relapse : groundOfLastLoss lastFault) :
    (¬ groundOfLastLoss original ∧ groundOfLastLoss lastFault) ∧ original ≠ lastFault := by
  have n := remission _ baptism
  exact ⟨⟨n,relapse⟩,fun eq => n (eq ▸ relapse)⟩

/-- III.88.1, co.. The determination rejects the hypothesis that God restores present justice while real pardon remains conditional on the foreseen future. A sufficient cause, actually present in someone who later falls, excludes that condition. The new act can still aggravate liability by despising the benefit. -/
theorem an_efficacious_pardon_before_a_later_fall_refutes_the_view_that_no_future_fall_was_a_necessary_condition_of_that_pardon
    {P : Type}
    (person : P)
    (sufficientGrace historicalPardon laterFalls incursDebt : P → Prop)
    (gift : sufficientGrace person)
    (efficacy : ∀ p, sufficientGrace p → historicalPardon p)
    (foreseen : laterFalls person)
    (ingratitude : ∀ p, historicalPardon p → laterFalls p → incursDebt p) :
    (historicalPardon person ∧ incursDebt person) ∧ ¬ (∀ p, historicalPardon p → ¬ laterFalls p) := by
  have p := efficacy _ gift
  exact ⟨⟨p,ingratitude _ p foreseen⟩,fun all => all _ p foreseen⟩

end Aquinas.ARepeatedFaultAndTheGroundOfAFormerPardon
