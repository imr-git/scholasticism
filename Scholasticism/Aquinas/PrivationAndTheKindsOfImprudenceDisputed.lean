import Scholasticism.Aquinas.DivineCounselAndTheBeatitudeOfMercyDisputed
import Scholasticism.Aquinas.PrudenceAndImprudence
import Scholasticism.Aquinas.TertiaRestorationAndParts

namespace Aquinas.PrivationAndTheKindsOfImprudenceDisputed

/-- II-II.53.1, arg. 1. Accepting Augustine’s requirement of voluntariness, the objection excludes moral fault for an act it has taken to be unwilled. -/
theorem the_objection_from_unwanted_imprudence_moves_from_the_unwanted_defect_to_involuntariness_of_the_deed
    {A : Type}
    (voluntary fault : A → Prop)
    (deed : A)
    (unwanted : ¬ voluntary deed)
    (augustine : ∀ a, fault a → voluntary a) :
    ¬ fault deed := fun h => unwanted (augustine deed h)

/-- II-II.53.1, arg. 2. The objection treats being born with a lack of prudence as sufficient to rule out a moral fault other than original sin. -/
theorem the_objection_from_immaturity_classifies_the_childs_initial_lack_as_a_congenital_defect_distinct_from_original_sin
    {D : Type}
    (congenital moralFault originalSin : D → Prop)
    (immaturity : D)
    (initial : congenital immaturity)
    (distinction : ¬ originalSin immaturity)
    (ruleGiven : ∀ d, congenital d → moralFault d → originalSin d) :
    ¬ moralFault immaturity := fun h => distinction (ruleGiven immaturity initial h)

/-- II-II.53.1, arg. 3. The objector points to lack of prudence after repentance and applies the principle of removal of sin by repentance. -/
theorem the_objection_from_penance_requires_the_same_imprudence_to_persist_as_that_to_which_pardon_applies
    {D : Type}
    (remainsAfterPenance fault : D → Prop)
    (defect : D)
    (persistence : remainsAfterPenance defect)
    (remission : ∀ d, fault d → ¬ remainsAfterPenance d) :
    ¬ fault defect := fun h => remission defect h persistence

/-- II-II.53.1, s. c.. The contrary construes the treasure dissipated in Proverbs 21 as grace and uses the stated theological premise about its loss. -/
theorem the_reading_of_proverbs_as_loss_of_grace_connects_imprudent_dissipation_to_fault
    {A : Type}
    (squandersTreasure losesGrace fault : A → Prop)
    (act : A)
    (proverb : squandersTreasure act)
    (spiritualReading : ∀ a, squandersTreasure a → losesGrace a)
    (condition : ∀ a, losesGrace a → fault a) :
    fault act := condition act (spiritualReading act proverb)

/-- II-II.53.1, ad 1. Aquinas distinguishes willing the imprudent act from willing its moral deformity. This separates the descriptions needed for the objection from voluntariness. -/
theorem choosing_a_rash_deed_and_not_choosing_its_deformity_can_be_true_together
    {P O : Type}
    (chooses : P → O → Prop)
    (agent : P)
    (rashAct deformity : O)
    (deed : chooses agent rashAct)
    (defect : ¬ chooses agent deformity) :
    chooses agent rashAct ∧ rashAct ≠ deformity := ⟨deed, fun h => defect (h ▸ deed)⟩

/-- II-II.53.1, ad 2. The reply identifies the negative sense of lack. The body’s proof distinguishes the child’s lack before the exercise is due from personal moral fault. -/
theorem the_childs_bare_absence_of_prudence_does_not_establish_the_culpable_privation_due_to_negligence
    {P : Type}
    (lacksPrudence dueToExercise culpablyImprudent : P → Prop)
    (child : P)
    (absence : lacksPrudence child)
    (notYetDue : ¬ dueToExercise child)
    (deprivation : ∀ p, culpablyImprudent p → dueToExercise p) :
    lacksPrudence child ∧ ¬ culpablyImprudent child := Aquinas.PrudenceAndImprudence.a_bare_absence_of_prudence_can_lack_the_conditions_of_fault lacksPrudence dueToExercise culpablyImprudent child absence notYetDue deprivation

/-- II-II.53.1, ad 3. The sacramental account of penance restores the infused virtues through grace. Its universal result yields the instance of prudence while leaving an independently missing acquired capacity possible. -/
theorem restoration_of_infused_prudence_by_penance_does_not_require_restoration_of_the_acquired_habit
    {P H : Type}
    (person : P)
    (restoredByPenance grace : P → Prop)
    (infusedVirtue : H → Prop)
    (possesses : P → H → Prop)
    (infusedPrudence acquiredPrudence : H)
    (restoration : restoredByPenance person)
    (pardon : ∀ x, restoredByPenance x → grace x)
    (commonRoot : ∀ x v, grace x → infusedVirtue v → possesses x v)
    (infused : infusedVirtue infusedPrudence)
    (acquiredStillMissing : ¬ possesses person acquiredPrudence) :
    possesses person infusedPrudence ∧ ¬ possesses person acquiredPrudence := ⟨Aquinas.Tertia.the_common_root_of_infused_virtues_explains_why_they_are_restored_together P H person restoredByPenance grace infusedVirtue possesses restoration pardon commonRoot infusedPrudence infused, acquiredStillMissing⟩

/-- II-II.53.2, arg. 1. The objector moves from the presence of some disorder of direction in every fault to calling every fault essentially imprudence. -/
theorem universal_participation_in_a_defect_of_reason_entails_a_universal_species_only_under_an_extra_essential_predication
    {A : Type}
    (fault sharesDisorder essentiallyImprudent : A → Prop)
    (participation : ∀ a, fault a → sharesDisorder a)
    (transfer : ∀ a, sharesDisorder a → essentiallyImprudent a) :
    ∀ a, fault a → essentiallyImprudent a := fun a h => transfer a (participation a h)

/-- II-II.53.2, arg. 2. The objection reasons from ignorance as a general source of fault to greater generality for imprudence via an asserted relation of proximity. -/
theorem the_argument_from_ignorance_treats_proximity_to_moral_action_as_transferring_the_same_causal_classification
    {V : Type}
    (closerToAction : V → V → Prop)
    (generalCause : V → Prop)
    (imprudence ignorance : V)
    (comparison : closerToAction imprudence ignorance)
    (ignoranceClass : generalCause ignorance)
    (transfer : ∀ x y, closerToAction x y → generalCause y → generalCause x) :
    generalCause imprudence := transfer imprudence ignorance comparison ignoranceClass

/-- II-II.53.2, arg. 3. The objection infers distinct species from many required circumstances. It needs the additional premise that distinct conditions determine distinct fault species. -/
theorem different_missing_conditions_yield_different_kinds_of_fault_only_if_the_condition_suffices_to_determine_the_kind
    {C V : Type}
    (resultingKind : C → V)
    (first second : C)
    (conditionsDiffer : first ≠ second)
    (diversityRule : ∀ x y, resultingKind x = resultingKind y → x = y) :
    resultingKind first ≠ resultingKind second := fun h => conditionsDiffer (diversityRule first second h)

/-- II-II.53.2, s. c.. The contrary applies the asserted principle about the specific opposition of habits to imprudence and prudence. -/
theorem the_contrary_matches_a_specific_disorder_to_the_specific_virtue_whose_work_it_opposes
    {H : Type}
    (special : H → Prop)
    (opposed : H → H → Prop)
    (prudence imprudence : H)
    (specificVirtue : special prudence)
    (contrariety : opposed imprudence prudence)
    (correspondence : ∀ x y, opposed x y → special y → special x) :
    special imprudence := correspondence imprudence prudence contrariety specificVirtue

/-- II-II.53.2, ad 1. Aquinas accepts the objection’s universality as one of participation. One fault with its own proper object is enough to distinguish participation from essential predication. -/
theorem a_feature_present_in_every_fault_by_participation_can_still_fail_to_define_the_species_of_every_fault
    {A : Type}
    (fault sharesDisorder essentiallyImprudent : A → Prop)
    (otherFault : A)
    (participation : ∀ a, fault a → sharesDisorder a)
    (caseGiven : fault otherFault ∧ ¬ essentiallyImprudent otherFault) :
    sharesDisorder otherFault ∧ ¬ (∀ a, fault a → essentiallyImprudent a) := ⟨participation otherFault caseGiven.1, fun h => caseGiven.2 (h otherFault caseGiven.1)⟩

/-- II-II.53.2, ad 2. The reply ascribes moral fault in ignorance to an associated negligence or effect. The earlier discussion supplies the instance excluding negligence when learning was impossible. -/
theorem ignorance_outside_a_persons_power_is_distinguishable_from_the_negligence_that_can_make_ignorance_culpable
    {A : Type}
    (invincible canLearn duty negligent : A → Prop)
    (act : A)
    (limit : invincible act)
    (ability : ∀ x, invincible x → ¬ canLearn x)
    (responsibility : ∀ x, negligent x → duty x ∧ canLearn x) :
    ¬ negligent act := Aquinas.MoralIgnorance.invincible_ignorance_is_not_negligence invincible canLearn duty negligent act limit ability responsibility

inductive PrudentialStage where
  | counsel | judgment | command
  deriving DecidableEq

def impairedStage : Aquinas.PrudenceAndItsParts.Part → Option PrudentialStage
  | .memory | .teachableness | .reasoning => some .counsel
  | .circumspection | .caution => some .judgment
  | .foresight | .understanding | .quickDiscovery => some .command
  | _ => none

/-- II-II.53.2, ad 3. Aquinas reduces the defects of the eight integral parts to the three practical acts. -/
theorem every_integral_condition_of_prudence_is_assigned_to_one_of_the_three_acts_whose_disorder_explains_imprudence :
    (∀ p, (impairedStage p).isSome = true ↔ Aquinas.PrudenceAndItsParts.kind p = .integral) ∧
    (∀ k, ∃ p, impairedStage p = some k) := by
  constructor
  · intro p
    cases p <;> decide
  · intro k
    cases k with
    | counsel => exact ⟨.memory, rfl⟩
    | judgment => exact ⟨.circumspection, rfl⟩
    | command => exact ⟨.foresight, rfl⟩

/-- II-II.53.3, arg. 1. The objection uses Gregory’s naming of the gift as a remedy for haste and treats the two virtues as mutually exclusive possible opposites. -/
theorem opposition_to_the_gift_of_counsel_excludes_opposition_to_prudence_only_if_every_disorder_has_one_opposed_habit
    {V : Type}
    (opposedToRashness : V → Prop)
    (counsel prudence : V)
    (gregory : opposedToRashness counsel)
    (unique : ∀ x y, opposedToRashness x → opposedToRashness y → x = y)
    (distinct : counsel ≠ prudence) :
    ¬ opposedToRashness prudence := fun h => distinct (unique counsel prudence gregory h)

/-- II-II.53.3, arg. 2. The objection moves through temerity and presumption to pride then assumes that this origin excludes imprudence. -/
theorem deriving_temerity_from_pride_excludes_it_from_imprudence_only_if_causal_origin_settles_classification
    {V : Type}
    (fromPride underImprudence : V → Prop)
    (rashness : V)
    (genealogy : fromPride rashness)
    (exclusion : ∀ v, fromPride v → ¬ underImprudence v) :
    ¬ underImprudence rashness := exclusion rashness genealogy

/-- II-II.53.3, arg. 3. The objection observes an opportunity lost through delay and challenges a one-sided description of practical disorder through haste. -/
theorem excessive_slowness_also_supplies_a_counterexample_to_counsel_that_fits_its_time
    {A : Type}
    (missedOpportunity timely dulyCounselled : A → Prop)
    (delayed : A)
    (delay : missedOpportunity delayed)
    (timing : ∀ a, missedOpportunity a → ¬ timely a)
    (condition : ∀ a, dulyCounselled a → timely a) :
    ¬ dulyCounselled delayed := fun h => timing delayed delay (condition delayed h)

/-- II-II.53.3, s. c.. The contrary reads the imagery of Proverbs 4 as a failure in guidance. The inference depends on the allegorical assignment of darkness to imprudence. -/
theorem the_proverbial_image_of_stumbling_in_darkness_links_failure_to_see_the_way_with_a_defect_in_guidance
    {A : Type}
    (stumblesInDarkness lacksGuidance underImprudence : A → Prop)
    (act : A)
    (proverbs : stumblesInDarkness act)
    (gloss : ∀ a, stumblesInDarkness a → lacksGuidance a)
    (relation : ∀ a, lacksGuidance a → underImprudence a) :
    underImprudence act := relation act (gloss act proverbs)

/-- II-II.53.3, ad 1. Aquinas relates right counsel to both gift and virtue, thereby rejecting the uniqueness premise of the first objection. -/
theorem a_failure_of_right_counsel_can_oppose_the_virtue_and_the_gift_under_different_roles
    {H : Type}
    (fostersRightCounsel opposedByRashness : H → Prop)
    (prudence gift : H)
    (roles : fostersRightCounsel prudence ∧ fostersRightCounsel gift)
    (disorder : ∀ h, fostersRightCounsel h → opposedByRashness h) :
    opposedByRashness prudence ∧ opposedByRashness gift := ⟨disorder prudence roles.1, disorder gift roles.2⟩

/-- II-II.53.3, ad 2. The reply distinguishes a proud rejection of guidance from an impulsive rush. Both can bypass ordered consideration. -/
theorem despising_a_rule_and_being_swept_along_by_passion_can_be_distinct_routes_to_precipitate_action
    {A : Type}
    (despisesRule drivenByImpulse bypassesCounsel : A → Prop)
    (first second : A)
    (differentSources : despisesRule first ∧ drivenByImpulse second ∧ ¬ despisesRule second)
    (contemptRoute : ∀ a, despisesRule a → bypassesCounsel a)
    (impulseRoute : ∀ a, drivenByImpulse a → bypassesCounsel a) :
    bypassesCounsel first ∧ bypassesCounsel second ∧ first ≠ second := ⟨contemptRoute first differentSources.1, impulseRoute second differentSources.2.1, fun h => differentSources.2.2 (h ▸ differentSources.1)⟩

/-- II-II.53.3, ad 3. The reply contrasts excessive delay with rushing through the particulars needed in inquiry. The article’s earlier proof supplies the direct defect when a required step is omitted. -/
theorem skipping_a_required_consideration_is_a_direct_failure_of_due_counsel
    {A S : Type}
    (needed examined : A → S → Prop)
    (dulyCounselled : A → Prop)
    (act : A)
    (step : S)
    (relevance : needed act step)
    (skipped : ¬ examined act step)
    (dueProcess : ∀ a s, dulyCounselled a → needed a s → examined a s) :
    ¬ dulyCounselled act := Aquinas.PrudenceAndImprudence.rushing_past_a_required_stage_defeats_due_counsel needed examined dulyCounselled act step relevance skipped dueProcess

end Aquinas.PrivationAndTheKindsOfImprudenceDisputed
