import Scholasticism.Aquinas.SubstantialBearersAndDimensiveQuantity

namespace Aquinas.ActingUnderANewConditionAndTheLossOfTheSign

/-- III.77.3, arg. 1. The objection reads the likeness of agent and generated form as requiring an agent now in matter. Aquinas locates the relevant likeness instead in the quality’s preserved manner of being. -/
theorem a_separated_quality_could_not_affect_matter_if_the_required_likeness_consisted_in_having_matter_now
    {F : Type}
    (agent : F)
    (nowInMatter producesMaterialForm : F → Prop)
    (separated : ¬ nowInMatter agent)
    (likeness : ∀ x, producesMaterialForm x → nowInMatter x) :
    ¬ producesMaterialForm agent := fun h => separated (likeness _ h)

/-- III.77.3, ad 1. The reply compares how two forms exist as distinct from where each currently inheres. A preserved mode shared with a form in matter witnesses likeness in that respect. -/
theorem preservation_of_the_previous_manner_of_being_allows_likeness_to_a_material_form_without_current_inherence
    {F M : Type}
    (species natural : F)
    (mode : F → M)
    (inMatter : F → Prop)
    (similarity : mode species = mode natural)
    (naturalCase : inMatter natural)
    (exceptionCase : ¬ inMatter species) :
    (∃ f, inMatter f ∧ mode species = mode f) ∧ ¬ inMatter species := ⟨⟨natural,naturalCase,similarity⟩,exceptionCase⟩

/-- III.77.3, arg. 2. The argument from the resting smith and hammer requires the natural substantial form to exhaust the causes sustaining the activity of the instrument. -/
theorem a_hammers_dependence_on_a_smith_would_rule_out_the_qualities_activity_if_its_only_principal_were_the_departed_substantial_form
    {F : Type}
    (quality : F)
    (naturalPrincipalActive instrumentActs : F → Prop)
    (departed : ¬ naturalPrincipalActive quality)
    (exhausts : ∀ f, instrumentActs f → naturalPrincipalActive f) :
    ¬ instrumentActs quality := fun h => departed (exhausts _ h)

/-- III.77.3, ad 2. Aquinas explicitly extends the relation of being to its causes to the activity of a quality. The first-cause argument at III.75.5 applies with activity as its effect. -/
theorem instrumental_activity_can_remain_under_a_first_agent_after_removal_of_the_usual_created_principal
    {T : Type}
    (after : T)
    (firstAgent naturalForm works : T → Prop)
    (principal : firstAgent after)
    (loss : ¬ naturalForm after)
    (power : ∀ t, firstAgent t → works t) :
    (works after ∧ ¬ naturalForm after) ∧ ¬ (∀ t, works t → naturalForm t) := Aquinas.AppearancesTheObjectOfSightAndTheSubstantialForm.the_first_cause_can_sustain_the_effect_after_a_secondary_prerequisite_is_removed_on_the_premises_of_the_book_of_causes after firstAgent naturalForm works principal loss power

/-- III.77.3, arg. 3. The objection takes the cause’s own species to bound every effect. The reply distinguishes its own power from that of a principal cause. -/
theorem an_accidents_inability_to_give_substantial_form_by_its_own_power_rules_out_all_such_action_only_if_instrumental_action_is_excluded
    {E : Type}
    (quality : E)
    (hasSubstantialPower producesSubstantialEffect : E → Prop)
    (limited : ¬ hasSubstantialPower quality)
    (autonomous : ∀ x, producesSubstantialEffect x → hasSubstantialPower x) :
    ¬ producesSubstantialEffect quality := fun h => limited (autonomous _ h)

/-- III.77.3, ad 3. Active and passive qualities mediate the change in Aquinas’s account. He posits that instrumental power persists. The resulting attribution of causal activity need not attribute an independent sufficient power to the quality. -/
theorem an_instrument_disposing_matter_for_substantial_change_can_share_in_a_principals_power_that_exceeds_its_own
    {E : Type}
    (quality principal : E)
    (actsThrough : E → E → Prop)
    (ableInOwnRight contributes : E → Prop)
    (commission : actsThrough quality principal)
    (principalPower : ableInOwnRight principal)
    (instrument : ∀ x y, actsThrough x y → ableInOwnRight y → contributes x)
    (finitePower : ¬ ableInOwnRight quality) :
    contributes quality ∧ ¬ (∀ e, contributes e → ableInOwnRight e) := by
  have action := instrument _ _ commission principalPower
  exact ⟨action,fun h => finitePower (h _ action)⟩

/-- III.77.3, s. c.. Aquinas invokes De anima II on sensation as a change in a sense faculty. Given an actual perception by a recipient other than the species, there is already a witness of external action. -/
theorem sensation_itself_supplies_an_external_patient_of_the_remaining_qualities
    {E : Type}
    (species senseOrgan : E)
    (sensedBy affects : E → E → Prop)
    (perceived : sensedBy species senseOrgan)
    (distinct : species ≠ senseOrgan)
    (sensoryChange : ∀ x y, sensedBy x y → affects x y) :
    ∃ y, species ≠ y ∧ affects species y := ⟨senseOrgan,distinct,sensoryChange _ _ perceived⟩

/-- III.77.3, co.. The argument needs a bridge from being to the capacity for action. Representing that capacity as dependent on the mode of actuality shows why actions previously within range remain possible, without asserting exercise on every occasion. -/
theorem preservation_of_a_qualities_actual_mode_of_being_preserves_its_prior_range_of_actions_on_aquinas_principle
    {T M A : Type}
    (before after : T)
    (mode : T → M)
    (power : M → A → Prop)
    (continuity : mode before = mode after) :
    ∀ action, power (mode before) action ↔ power (mode after) action := fun _ => continuity ▸ Iff.rfl

/-- III.77.4, arg. 1. The objector requires an underlying material subject in every instance of corruption. The reply treats separation as a consequence in ordinary material cases. -/
theorem requiring_every_corruption_to_separate_form_from_present_matter_would_exclude_corruption_of_the_species
    {E : Type}
    (species : E)
    (hasMatter corruptible : E → Prop)
    (absent : ¬ hasMatter species)
    (materialRule : ∀ x, corruptible x → hasMatter x) :
    ¬ corruptible species := fun h => absent (materialRule _ h)

/-- III.77.4, ad 1. Aquinas identifies the loss of that being as the primary content of corruption. Given a preserved former mode and a contrary able to end it, that concept applies without a material subject. -/
theorem a_corruption_that_removes_a_material_mode_of_being_can_be_described_even_when_the_form_has_lost_its_material_bearer
    {E : Type}
    (species : E)
    (materialMode canLoseMode corruptible inheres : E → Prop)
    (mode : materialMode species)
    (contrariety : ∀ x, materialMode x → canLoseMode x)
    (destruction : ∀ x, canLoseMode x → corruptible x)
    (separation : ¬ inheres species) :
    corruptible species ∧ ¬ inheres species := ⟨destruction _ (contrariety _ mode),separation⟩

/-- III.77.4, arg. 2. The objector generalizes from forms naturally subsistent to all forms now without a subject. -/
theorem the_argument_from_spiritual_substances_requires_every_form_without_a_subject_to_have_their_intrinsic_incorruptibility
    {E : Type}
    (quality : E)
    (presentlySeparate naturallySubsisting corruptible : E → Prop)
    (caseGiven : presentlySeparate quality)
    (equation : ∀ x, presentlySeparate x → naturallySubsisting x)
    (spiritual : ∀ x, naturallySubsisting x → ¬ corruptible x) :
    ¬ corruptible quality := spiritual _ (equation _ caseGiven)

/-- III.77.4, ad 2. The response preserves the earlier manner of being in matter. III.77.1’s distinction between an accident’s natural aptitude and current subjectlessness blocks the generalization to spiritual substances. -/
theorem an_accident_can_be_currently_subjectless_and_still_lack_the_natural_independence_invoked_for_spiritual_substances
    {E : Type}
    (quality : E)
    (apt inheres subsistsNaturally substance : E → Prop)
    (nature : apt quality)
    (presentCondition : ¬ inheres quality)
    (kinds : ∀ x, apt x → ¬ subsistsNaturally x)
    (criterion : ∀ x, substance x → subsistsNaturally x) :
    (apt quality ∧ ¬ inheres quality) ∧ ¬ substance quality := Aquinas.SubstantialBearersAndDimensiveQuantity.preserving_an_accidents_aptitude_for_inherence_need_not_preserve_actual_inherence_or_make_it_a_substance quality apt inheres subsistsNaturally substance nature presentCondition kinds criterion

/-- III.77.4, arg. 3. The objector alleges that natural corruption needs an abiding subject while consecration preserves the species. It assigns both exclusions to the same event. -/
theorem excluding_natural_and_miraculous_corruption_separately_would_exclude_all_corruption_on_the_proposed_exhaustive_division
    {C : Type}
    (species : C)
    (natural miraculous corrupts : C → Prop)
    (casesGiven : ∀ x, corrupts x → natural x ∨ miraculous x)
    (noSubject : ¬ natural species)
    (preservation : ¬ miraculous species) :
    ¬ corrupts species := fun h => (casesGiven _ h).elim noSubject preservation

/-- III.77.4, ad 3. Aquinas illustrates the distinction with the exercise of sight after restoration of sight. The causal order of the condition need not determine the causal order of every later exercise. -/
theorem a_miraculous_origin_of_a_power_and_its_natural_subsequent_exercise_can_have_different_causes
    {E : Type}
    (gift operation : E)
    (miraculous natural : E → Prop)
    (depends : E → E → Prop)
    (prior : miraculous gift)
    (subsequent : natural operation ∧ ¬ miraculous operation)
    (sequence : depends operation gift) :
    (∃ e, depends operation e ∧ miraculous e) ∧ natural operation ∧ ¬ (∀ x y, depends x y → miraculous y → miraculous x) := ⟨⟨gift,sequence,prior⟩,subsequent.1,fun h => subsequent.2 (h _ _ sequence prior)⟩

/-- III.77.4, s. c.. Aquinas adduces observed deterioration as evidence that at least one instance is corruptible. It leaves the classification and theological consequences of the change to the determination. -/
theorem an_observed_instance_of_spoilage_refutes_an_unqualified_claim_that_no_consecrated_species_can_spoil
    {E : Type}
    (host : E)
    (consecrated spoils corruptible : E → Prop)
    (instanceGiven : consecrated host)
    (observed : spoils host)
    (actuality : ∀ x, spoils x → corruptible x) :
    ¬ (∀ x, consecrated x → ¬ corruptible x) := fun h => h _ instanceGiven (actuality _ observed)

/-- III.77.4, co.. Aquinas compares what would have happened to ordinary bread or wine. Changes of color or amount that would leave its kind intact are distinct from changes sufficient to destroy it. A different outcome under two changes rules out cessation upon every alteration. -/
theorem slight_and_kind_destroying_changes_yield_different_verdicts_under_the_prior_substances_counterfactual_threshold
    {C : Type}
    (slight destructive : C)
    (altered wouldPreserveBread presenceRemains : C → Prop)
    (changes : altered slight ∧ altered destructive)
    (threshold : wouldPreserveBread slight ∧ ¬ wouldPreserveBread destructive)
    (criterion : ∀ c, presenceRemains c ↔ wouldPreserveBread c) :
    (presenceRemains slight ∧ ¬ presenceRemains destructive) ∧ ¬ (∀ c, altered c → ¬ presenceRemains c) := by
  have first := (criterion _).2 threshold.1
  exact ⟨⟨first,fun h => threshold.2 ((criterion _).1 h)⟩,fun h => h _ changes.1 first⟩

end Aquinas.ActingUnderANewConditionAndTheLossOfTheSign
