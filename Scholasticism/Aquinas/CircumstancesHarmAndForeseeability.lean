import Scholasticism.Aquinas.TheObjectOfFaultAndTheFreedomOfItsCause

namespace Aquinas.CircumstancesHarmAndForeseeability

/-- I-II.73.7, arg. 1. The objection takes the primary measure from the species as the exhaustive measure of the act. -/
theorem excluding_accidental_circumstances_from_specific_form_would_fix_gravity_only_if_gravity_were_entirely_constant_within_a_species
    {A K : Type}
    (x y : A)
    (species : A → K)
    (gravity : A → Nat)
    (commonKind : species x = species y)
    (presumedExhaustive : ∀ a b, species a = species b → gravity a = gravity b) :
    gravity x = gravity y := presumedExhaustive _ _ commonKind

/-- I-II.73.7, ad 1. The reply distinguishes grading of an individual from classification into species. Some circumstances also enter the species. -/
theorem a_circumstance_that_leaves_specific_kind_unchanged_can_still_affect_the_gravity_of_this_particular_act
    {A K : Type}
    (x y : A)
    (species : A → K)
    (gravity : A → Nat)
    (same : species x = species y)
    (greater : gravity x < gravity y) :
    ¬ (∀ a b, species a = species b → gravity a = gravity b) := fun all => Nat.ne_of_lt greater (all x y same)

/-- I-II.73.7, arg. 2. The objection takes a bad circumstance to constitute a new species and a neutral circumstance to lack any aggravating relation. -/
theorem the_objectors_dilemma_would_exclude_aggravating_circumstances_only_if_both_horns_truly_excluded_them
    {C : Type}
    (circumstance : C)
    (bad newKind aggravates : C → Prop)
    (sides : bad circumstance ∨ ¬ bad circumstance)
    (first : ∀ c, bad c → newKind c)
    (noNew : ∀ c, newKind c → ¬ aggravates c)
    (other : ∀ c, ¬ bad c → ¬ aggravates c) :
    ¬ aggravates circumstance := sides.elim (fun h => noNew _ (first _ h)) (other _)

/-- I-II.73.7, ad 2. Aquinas rejects the second horn by attending to what the quantity qualifies. It magnifies the loss in an already undue taking. -/
theorem the_quantity_taken_can_intensify_a_prior_injustice_even_when_quantity_alone_has_no_intrinsic_moral_polarity
    {A : Type}
    (large small : A)
    (neutralQuantity theft : A → Prop)
    (largerLoss graver : A → A → Prop)
    (quantities : neutralQuantity large ∧ neutralQuantity small)
    (cases : theft large ∧ theft small)
    (loss : largerLoss large small)
    (measure : ∀ x y, theft x → theft y → largerLoss x y → graver x y) :
    (neutralQuantity large ∧ neutralQuantity small) ∧ graver large small := ⟨quantities,Aquinas.MoralSinGravity.quantity_can_aggravate_an_existing_wrong largerLoss graver theft large small cases loss measure⟩

/-- I-II.73.7, arg. 3. The objection separates the chosen act from the disorder of its relation to reason. Its conclusion relies on a separation of causal influence as well. -/
theorem assigning_circumstances_to_conversion_excludes_their_effect_on_malice_only_if_conversion_cannot_affect_aversion
    {C : Type}
    (time : C)
    (pertainsToChoice affectsAversion affectsMalice : C → Prop)
    (choice : pertainsToChoice time)
    (separation : ∀ c, pertainsToChoice c → ¬ affectsAversion c)
    (requiresDisorder : ∀ c, affectsMalice c → affectsAversion c) :
    ¬ affectsMalice time := fun h => separation _ choice (requiresDisorder _ h)

/-- I-II.73.7, ad 3. Reason governs the circumstances as well as the principal object. The relation to God follows the loss of due rational order. -/
theorem failure_to_observe_due_time_can_be_a_departure_from_reason_in_the_action_and_therefore_from_the_further_divine_order
    {A : Type}
    (act : A)
    (dueTime reasonOrdered divineOrderPreserved : A → Prop)
    (wrongTime : ¬ dueTime act)
    (rationalRule : ∀ a, reasonOrdered a → dueTime a)
    (divineRelation : ∀ a, divineOrderPreserved a → reasonOrdered a) :
    ¬ reasonOrdered act ∧ ¬ divineOrderPreserved act := ⟨fun h => wrongTime (rationalRule _ h),fun h => wrongTime (rationalRule _ (divineRelation _ h))⟩

/-- I-II.73.7, s. c.. Aristotle on pardon through ignorance concerns a relevant circumstance. Invariance of blame would conflict with the mitigating difference. -/
theorem a_difference_in_blame_when_a_circumstance_is_unknowingly_missed_shows_that_it_can_enter_the_comparison_of_gravity
    {A : Type}
    (knowing unaware : A)
    (blame : A → Nat)
    (sameBasicAct : A → A → Prop)
    (same : sameBasicAct knowing unaware)
    (mitigation : blame unaware < blame knowing) :
    ¬ (∀ x y, sameBasicAct x y → blame x = blame y) := fun all => Nat.ne_of_lt mitigation (all _ _ same).symm

/-- I-II.73.7, co.. The prodigal can give both to the wrong recipient and at the wrong time. This is Aquinas’s second mode, between a change of genus and an increase in the weight of a prior wrong. -/
theorem two_disorders_of_a_gift_can_multiply_grounds_of_fault_without_creating_a_second_specific_kind
    {A K : Type}
    (one two : A)
    (wrongRecipient wrongTime : A → Prop)
    (kind : A → K)
    (firstGift : wrongRecipient one ∧ ¬ wrongTime one)
    (secondGift : wrongRecipient two ∧ wrongTime two)
    (commonKind : kind one = kind two) :
    (kind one = kind two ∧ one ≠ two) ∧ ¬ (∀ a b, kind a = kind b → wrongTime b → wrongTime a) := ⟨⟨commonKind,fun eq => firstGift.2 (eq ▸ secondGift.2)⟩,fun all => firstGift.2 (all one two commonKind secondGift.2)⟩

/-- I-II.73.8, arg. 1. The objection invokes an earlier rule about later events and applies it to any consequent loss. The chronology alone would then decide relevance. -/
theorem a_rule_excluding_every_consequence_later_than_the_act_would_exclude_even_a_greater_intended_harm
    {H : Type}
    (intendedHarm : H)
    (subsequent intended aggravates : H → Prop)
    (caseOfHarm : intended intendedHarm ∧ subsequent intendedHarm)
    (universal : ∀ h, subsequent h → ¬ aggravates h) :
    intended intendedHarm ∧ ¬ aggravates intendedHarm := ⟨caseOfHarm.1,universal _ caseOfHarm.2⟩

/-- I-II.73.8, ad 1. Aquinas refers back to the account of exterior acts. Such a result enters the agent’s end and its quantity enters the direct measure. -/
theorem an_intended_and_foreseen_harm_can_be_the_object_of_choice_even_though_its_occurrence_is_later
    {H : Type}
    (harm : H)
    (later intended foreseen chosen direct : H → Prop)
    (caseOfHarm : later harm ∧ intended harm ∧ foreseen harm)
    (endRule : ∀ h, intended h → foreseen h → chosen h)
    (grading : ∀ h, chosen h → direct h) :
    (later harm ∧ direct harm) ∧ ¬ (∀ h, later h → ¬ direct h) := by
  have g := grading harm (endRule harm caseOfHarm.2.1 caseOfHarm.2.2)
  exact ⟨⟨caseOfHarm.1,g⟩,fun all => all harm caseOfHarm.1 g⟩

/-- I-II.73.8, arg. 2. Job 35 contrasts harm to one’s fellow with an effect on God. The objection transfers the comparison of damage between recipients to overall guilt. -/
theorem job_on_the_inability_to_injure_god_would_rank_every_human_injury_above_a_wrong_in_worship_only_if_harm_were_the_only_measure
    {A : Type}
    (againstNeighbor againstGod : A)
    (damage blame : A → Nat)
    (job : damage againstGod < damage againstNeighbor)
    (exclusive : ∀ x y, damage x < damage y → blame x < blame y) :
    blame againstGod < blame againstNeighbor := exclusive _ _ job

/-- I-II.73.8, ad 2. Aquinas distinguishes God’s substance and things devoted to God, and proposes disorder as the prior measure. This preserves the truth of the Job citation. -/
theorem an_act_can_assail_something_dedicated_to_god_without_damaging_the_divine_substance_and_so_harm_alone_does_not_measure_its_disorder
    {A : Type}
    (profanation injury : A)
    (harmsDivineSubstance violatesSacred : A → Prop)
    (physicalDamage disorder : A → Nat)
    (sacred : violatesSacred profanation ∧ ¬ harmsDivineSubstance profanation)
    (damage : physicalDamage profanation < physicalDamage injury)
    (priority : disorder injury < disorder profanation) :
    (violatesSacred profanation ∧ ¬ harmsDivineSubstance profanation) ∧ ¬ (∀ x y, physicalDamage x < physicalDamage y → disorder x < disorder y) := ⟨sacred,fun all => Nat.lt_asymm priority (all _ _ damage)⟩

/-- I-II.73.8, arg. 3. The objection compares the good of grace with natural life and moves from that priority to a ranking of the agents’ culpability. -/
theorem a_higher_rank_of_the_good_lost_would_settle_relative_gravity_only_if_the_two_agents_bore_comparable_responsibility_for_the_losses
    {A G : Type}
    (temptation injury : A)
    (lost : A → G)
    (higher : G → G → Prop)
    (worse : A → A → Prop)
    (goods : higher (lost temptation) (lost injury))
    (transfer : ∀ a b, higher (lost a) (lost b) → worse a b) :
    worse temptation injury := transfer _ _ goods

/-- I-II.73.8, ad 3. The reply distinguishes the ends of the compared acts and the sufficiency of their causes. The recipient’s culpable choice is necessary in the spiritual case. -/
theorem another_persons_loss_of_grace_requires_that_persons_own_will_and_is_not_sufficiently_caused_by_someone_elses_suggestion
    {P : Type}
    (person : P)
    (solicited consents losesGrace : P → Prop)
    (approached : solicited person)
    (resistance : ¬ consents person)
    (necessary : ∀ p, losesGrace p → consents p) :
    (solicited person ∧ ¬ losesGrace person) ∧ ¬ (∀ p, solicited p → losesGrace p) := by
  have n : ¬ losesGrace person := fun h => resistance (necessary _ h)
  exact ⟨⟨approached,n⟩,fun all => n (all _ approached)⟩

/-- I-II.73.8, s. c.. On Free Choice III links vice to what is contrary to nature and grades the evil by the amount of integrity lost. -/
theorem augustines_measure_by_loss_of_natural_integrity_compares_vices_in_the_respect_in_which_they_impair_nature
    {A : Type}
    (greater lesser : A)
    (lostIntegrity naturalMalice : A → Nat)
    (loss : lostIntegrity lesser < lostIntegrity greater)
    (measure : ∀ a, naturalMalice a = lostIntegrity a) :
    naturalMalice lesser < naturalMalice greater ∧ greater ≠ lesser := by
  have m : naturalMalice lesser < naturalMalice greater := by simpa only [measure] using loss
  exact ⟨m,fun eq => (Nat.ne_of_lt loss) (congrArg lostIntegrity eq.symm)⟩

/-- I-II.73.8, co.. Aquinas separates per se harm belonging to the kind from an accidental, unintended and unforeseeable harm. Unexpected accidental self-injury is the clearest example. The argument uses restricted imputability in the accidental class while preserving the intrinsic case. -/
theorem a_necessary_unforeseen_effect_and_a_merely_accidental_unforeseeable_injury_do_not_have_one_rule_of_direct_aggravation
    {H : Type}
    (accidental intrinsic : H)
    (perSe direct intended foreseen foreseeable accidentalImputation accidentalAggravation : H → Prop)
    (outside : ¬ intended accidental ∧ ¬ foreseeable accidental)
    (limited : ∀ h, accidentalImputation h → intended h ∨ foreseeable h)
    (due : ∀ h, accidentalAggravation h → accidentalImputation h)
    (specification : perSe intrinsic)
    (essential : ∀ h, perSe h → direct h)
    (noExpectation : ¬ intended intrinsic ∧ ¬ foreseen intrinsic) :
    (¬ accidentalAggravation accidental ∧ direct intrinsic) ∧ ¬ (∀ h, ¬ intended h → ¬ foreseen h → ¬ direct h) := by
  have acc := Aquinas.MoralSinGravity.a_consequence_outside_intent_and_foresight_need_not_aggravate intended foreseeable accidentalImputation accidentalAggravation accidental outside limited due
  have i := essential _ specification
  exact ⟨⟨acc,i⟩,fun all => all intrinsic noExpectation.1 noExpectation.2 i⟩

end Aquinas.CircumstancesHarmAndForeseeability
