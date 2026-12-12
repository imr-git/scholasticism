import Scholasticism.Aquinas.NeglectedConsiderationAndAbandonedResolutionsDisputed
import Scholasticism.Aquinas.PrudenceAndNegligence

namespace Aquinas.SolicitudeOmissionAndTheGravityOfNegligenceDisputed

/-- II-II.54.1, arg. 1. The objection makes each virtue’s need of due diligence exclude a particular office for the diligence involved. -/
theorem the_objection_from_diligence_treats_a_requirement_across_virtues_as_incompatible_with_a_special_act_of_reason
    {V : Type}
    (virtue needsDiligence : V → Prop)
    (specialOffice : Prop)
    (universality : ∀ v, virtue v → needsDiligence v)
    (criterion : specialOffice → ∃ v, virtue v ∧ ¬ needsDiligence v) :
    ¬ specialOffice := fun h => let ⟨v, hv, hn⟩ := criterion h; hn (universality v hv)

/-- II-II.54.1, arg. 2. The objector notes neglect of restraints or of contrition and invokes a requirement that a special fault must be absent from some sins. -/
theorem the_objection_from_failure_to_repent_generalizes_a_kind_of_neglect_across_every_fault
    {A : Type}
    (sinful involvesNeglect : A → Prop)
    (specialFault : Prop)
    (generalClaim : ∀ a, sinful a → involvesNeglect a)
    (definitionGiven : specialFault → ∃ a, sinful a ∧ ¬ involvesNeglect a) :
    ¬ specialFault := fun h => let ⟨a, hs, hn⟩ := definitionGiven h; hn (generalClaim a hs)

/-- II-II.54.1, arg. 3. The objector sets aside evil and indifferent things and excludes good through its loss in negligent performance. The proof isolates that latter identification. -/
theorem the_objection_from_matter_assumes_a_good_due_to_be_done_must_already_be_good_in_its_defective_performance
    {A : Type}
    (dueGood actuallyGood negligentlyPerformed : A → Prop)
    (act : A)
    (performance : negligentlyPerformed act)
    (defect : ∀ a, negligentlyPerformed a → ¬ actuallyGood a)
    (identification : ∀ a, dueGood a → actuallyGood a) :
    ¬ dueGood act := fun h => defect act performance (identification act h)

/-- II-II.54.1, s. c.. The contrary distinguishes two sources of fault. An instance of negligence without contempt suffices to show that classifying by negligence is not equivalent to classifying by contempt. -/
theorem the_distinction_of_faults_by_negligence_and_by_contempt_can_be_instantiated_without_identifying_these_descriptions
    {A : Type}
    (negligent contemptuous : A → Prop)
    (lapse : A)
    (distinction : negligent lapse ∧ ¬ contemptuous lapse) :
    ¬ (∀ a, negligent a ↔ contemptuous a) := fun h => distinction.2 ((h lapse).1 distinction.1)

/-- II-II.54.1, ad 1. The reply connects solicitude or diligence with due rational acts throughout moral conduct and does not infer an identity among the virtues. -/
theorem the_widespread_need_for_diligence_follows_from_the_need_for_due_acts_of_reason_in_each_virtue
    {V : Type}
    (virtue needsDueReason needsDiligence : V → Prop)
    (direction : ∀ v, virtue v → needsDueReason v)
    (solicitude : ∀ v, needsDueReason v → needsDiligence v) :
    ∀ v, virtue v → needsDiligence v := fun v h => solicitude v (direction v h)

/-- II-II.54.1, ad 2. The reply compares precipitate omission of counsel with negligent omission of solicitude. An identical omitted act can recur under different specific objects. -/
theorem neglect_of_solicitude_can_recur_in_different_kinds_of_fault_without_exhausting_what_specifies_them
    {A K : Type}
    (faultKind : A → K)
    (omitsSolicitude : A → Prop)
    (first second : A)
    (omissions : omitsSolicitude first ∧ omitsSolicitude second)
    (kinds : faultKind first ≠ faultKind second) :
    ¬ (∀ x y, omitsSolicitude x → omitsSolicitude y → faultKind x = faultKind y) := fun h => kinds (h first second omissions.1 omissions.2)

/-- II-II.54.1, ad 3. Aquinas includes either total omission or failure of a due circumstance. Under the latter description the act can be performed while its goodness is impaired. -/
theorem the_object_of_negligence_can_be_due_even_when_its_performance_omits_a_required_circumstance
    {A : Type}
    (due performed fitsCircumstances completelyGood : A → Prop)
    (task : A)
    (obligation : due task)
    (outwardAct : performed task)
    (omission : ¬ fitsCircumstances task)
    (condition : ∀ a, completelyGood a → fitsCircumstances a) :
    due task ∧ performed task ∧ ¬ completelyGood task := ⟨obligation, outwardAct, fun h => omission (condition task h)⟩

/-- II-II.54.2, arg. 1. The objection takes negligence to be the very torpor which Gregory relates to acedia and transfers its opposition to charity. -/
theorem the_objection_from_acedia_identifies_an_inward_omission_of_care_with_sluggish_execution
    {V : Type}
    (opposesPrudence : V → Prop)
    (negligence torpor : V)
    (identification : negligence = torpor)
    (assignedElsewhere : ¬ opposesPrudence torpor) :
    ¬ opposesPrudence negligence := identification ▸ assignedElsewhere

/-- II-II.54.2, arg. 2. The objector treats the external omission and the inward fault as the same defect and thereby transfers an exclusion. -/
theorem the_objection_about_omission_transfers_its_executive_classification_to_negligence_as_though_effect_and_cause_were_identical
    {V : Type}
    (concernsPrudence : V → Prop)
    (negligence outwardOmission : V)
    (identityReading : negligence = outwardOmission)
    (executiveReading : ¬ concernsPrudence outwardOmission) :
    ¬ concernsPrudence negligence := identityReading ▸ executiveReading

/-- II-II.54.2, arg. 3. The objection denies a defect at counsel, judgment and command. Only with all three exclusions and the exhaustive division does the negative verdict follow. -/
theorem the_threefold_division_excludes_negligence_only_if_its_failure_of_command_has_already_been_ruled_out
    {A : Type}
    (failureOfPrudence inCounsel inJudgment inCommand : A → Prop)
    (negligence : A)
    (division : ∀ a, failureOfPrudence a → inCounsel a ∨ inJudgment a ∨ inCommand a)
    (exclusions : ¬ inCounsel negligence ∧ ¬ inJudgment negligence ∧ ¬ inCommand negligence) :
    ¬ failureOfPrudence negligence := fun h => (division negligence h).elim exclusions.1 (fun hd => hd.elim exclusions.2.1 exclusions.2.2)

/-- II-II.54.2, arg. 4. The objection takes Ecclesiastes as making fear prevent negligence and then infers the identity of its opposed virtue by an exclusivity rule. -/
theorem the_objection_from_fear_of_god_identifies_any_power_preventing_a_fault_with_its_direct_opposite
    {V : Type}
    (preventsNegligence directOpposite : V → Prop)
    (fear prudence : V)
    (ecclesiastes : preventsNegligence fear)
    (transfer : ∀ v, preventsNegligence v → directOpposite v)
    (uniqueness : ∀ x y, directOpposite x → directOpposite y → x = y)
    (distinction : fear ≠ prudence) :
    ¬ directOpposite prudence := fun h => distinction (uniqueness fear prudence (transfer fear ecclesiastes) h)

/-- II-II.54.2, s. c.. The contrary reads Sirach as indexing a failure to keep due time to imprudence. That same practical defect can also be considered under negligence. -/
theorem sirachs_description_of_missing_the_proper_time_connects_negligence_with_a_defect_in_prudent_attention
    {A : Type}
    (missesDueTime imprudent negligent : A → Prop)
    (lapse : A)
    (sirach : missesDueTime lapse ∧ imprudent lapse)
    (classification : ∀ a, missesDueTime a → negligent a) :
    ∃ a, imprudent a ∧ negligent a := ⟨lapse, sirach.2, classification lapse sirach.1⟩

/-- II-II.54.2, ad 1. The reply distinguishes interior election from delay in beginning or slackening in execution. An instance of a delayed performance can be compared with a completed interior act. -/
theorem slowness_or_lack_of_energy_in_execution_is_distinguishable_from_the_individuals_inward_care
    {A : Type}
    (consideredPromptly executedPromptly : A → Prop)
    (task : A)
    (interior : consideredPromptly task)
    (exteriorDelay : ¬ executedPromptly task) :
    ¬ (∀ a, consideredPromptly a → executedPromptly a) := fun h => exteriorDelay (h task interior)

/-- II-II.54.2, ad 2. The reply explicitly distinguishes the outward omission from its inner cause and compares a just work with the ordering of right reason. -/
theorem negligence_can_be_an_inner_cause_of_an_outward_omission_while_the_omitted_work_itself_belongs_to_justice
    {A : Type}
    (causes : A → A → Prop)
    (inward opposedToJustice : A → Prop)
    (neglect omission : A)
    (causation : causes neglect omission)
    (distinction : inward neglect ∧ ¬ inward omission)
    (justice : opposedToJustice omission) :
    causes neglect omission ∧ opposedToJustice omission ∧ neglect ≠ omission := ⟨causation, justice, fun h => distinction.2 (h ▸ distinction.1)⟩

/-- II-II.54.2, ad 3. Aquinas locates inconstancy and negligence at command while distinguishing an obstacle to a prior resolution from the lack of a prompt will. -/
theorem two_distinct_failures_can_belong_to_command_through_impeding_a_resolution_or_lacking_prompt_will
    {V : Type}
    (failureAtCommand abandonsResolution lacksPromptWill : V → Prop)
    (inconstancy negligence : V)
    (first : failureAtCommand inconstancy ∧ abandonsResolution inconstancy)
    (second : failureAtCommand negligence ∧ lacksPromptWill negligence)
    (differentCause : ¬ abandonsResolution negligence) :
    failureAtCommand inconstancy ∧ failureAtCommand negligence ∧ inconstancy ≠ negligence := ⟨first.1, second.1, fun h => differentCause (h ▸ first.2)⟩

/-- II-II.54.2, ad 4. The reply invokes Proverbs 15 and the earlier passions discussion. A chain from fear through consideration to care explains an indirect preventive relation. -/
theorem fear_can_help_avoid_negligence_by_prompting_a_rational_act_before_the_omission
    {P : Type}
    (fearsGod considers exercisesCare negligent : P → Prop)
    (person : P)
    (fear : fearsGod person)
    (arousal : ∀ p, fearsGod p → considers p)
    (solicitude : ∀ p, considers p → exercisesCare p)
    (prevention : ∀ p, exercisesCare p → ¬ negligent p) :
    ¬ negligent person := prevention person (solicitude person (arousal person fear))

/-- II-II.54.3, arg. 1. The objection construes Gregory’s lesser love as a diminution within charity and uses the stated exclusion of charity by mortal sin. -/
theorem the_gloss_on_job_excludes_mortal_negligence_only_if_lesser_love_always_means_charity_still_present
    {A : Type}
    (lesserLove charityPresent mortal : A → Prop)
    (lapse : A)
    (gloss : lesserLove lapse)
    (reading : ∀ a, lesserLove a → charityPresent a)
    (loss : ∀ a, mortal a → ¬ charityPresent a) :
    ¬ mortal lapse := fun h => loss lapse h (reading lapse gloss)

/-- II-II.54.3, arg. 2. The objector reads the gloss on Sirach as assigning the remission of negligence to a small offering and assumes that this excludes mortal fault. -/
theorem the_objection_from_a_small_offering_assumes_its_external_size_governs_which_faults_it_can_accompany_in_remission
    {A : Type}
    (cleansedWithSmallOffering mortal : A → Prop)
    (negligence : A)
    (gloss : cleansedWithSmallOffering negligence)
    (exclusion : ∀ a, mortal a → ¬ cleansedWithSmallOffering a) :
    ¬ mortal negligence := fun h => exclusion negligence h gloss

/-- II-II.54.3, arg. 3. The objection argues from the lack of a dedicated sacrifice for negligence to its exclusion from mortal faults. -/
theorem the_argument_from_the_sacrificial_list_needs_a_named_public_sacrifice_for_every_mortal_fault
    {F : Type}
    (mortal listedSacrifice : F → Prop)
    (negligence : F)
    (silence : ¬ listedSacrifice negligence)
    (completeness : ∀ f, mortal f → listedSacrifice f) :
    ¬ mortal negligence := fun h => silence (completeness negligence h)

/-- II-II.54.3, s. c.. The contrary’s inference depends on taking the death named in Proverbs in the relevant moral sense. -/
theorem the_reading_of_proverbs_nineteen_takes_the_loss_of_life_as_an_instance_of_grave_negligence
    {A : Type}
    (carelessOfLife readAsMortal : A → Prop)
    (lapse : A)
    (proverbs : carelessOfLife lapse)
    (interpretation : ∀ a, carelessOfLife a → readAsMortal a) :
    ∃ a, carelessOfLife a ∧ readAsMortal a := ⟨lapse, proverbs, interpretation lapse proverbs⟩

/-- Hold culpable negligence fixed. The two criteria are the omission of what is necessary and failure of charity at the source. -/
def gravelyNegligent (necessaryMatter charityLost : Bool) : Bool := necessaryMatter || charityLost

/-- II-II.54.3, ad 1. If the matter is not necessary, diminished fervor without loss of charity falls outside the grave cases. -/
theorem the_gravity_of_negligence_depends_on_the_matter_omitted_or_loss_of_charity_in_the_will :
    (∀ m c, gravelyNegligent m c = false ↔ m = false ∧ c = false) ∧
    (∀ c, gravelyNegligent true c = true) ∧ (∀ m, gravelyNegligent m true = true) := by
  constructor
  · intro m c
    cases m <;> cases c <;> decide
  · constructor
    · intro _c
      rfl
    · intro m
      cases m <;> rfl

/-- II-II.54.3, ad 2. Aquinas reads the offering together with the disposition of the giver. Under that theological premise its smallness does not settle the gravity of the fault remitted. -/
theorem the_small_offering_in_the_gloss_may_be_joined_to_humility_and_charity
    {A : Type}
    (smallOffering humbleCharity accompaniesRemissionOfGrave : A → Prop)
    (gift : A)
    (description : smallOffering gift ∧ humbleCharity gift)
    (theologicalReading : ∀ a, humbleCharity a → accompaniesRemissionOfGrave a) :
    ¬ (∀ a, smallOffering a → ¬ accompaniesRemissionOfGrave a) := fun h => h gift description.1 (theologicalReading gift description.2)

/-- II-II.54.3, ad 3. The reply distinguishes a publicly acknowledged fault and its hidden source, which explains why absence of a separately prescribed public confession need not settle the source’s gravity. -/
theorem a_public_list_of_sacrifices_for_manifest_faults_need_not_identify_the_hidden_inward_fault_separately
    {F : Type}
    (manifested publiclyNamed grave : F → Prop)
    (hiddenLapse : F)
    (hidden : ¬ manifested hiddenLapse)
    (publicSign : ∀ f, publiclyNamed f → manifested f)
    (graveCase : grave hiddenLapse) :
    grave hiddenLapse ∧ ¬ publiclyNamed hiddenLapse := ⟨graveCase, fun h => hidden (publicSign hiddenLapse h)⟩

end Aquinas.SolicitudeOmissionAndTheGravityOfNegligenceDisputed
