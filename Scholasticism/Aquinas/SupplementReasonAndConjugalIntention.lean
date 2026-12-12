import Scholasticism.Aquinas.SupplementMarriageAndCommonEnds

namespace Aquinas.Supplement

/-- ST Suppl. 41.3. The force of Paul’s comparison (objection 1). -/
theorem pauls_simile_requires_abstinence_on_the_assumption_that_the_comparison_preserves_the_particular_omission
    (E : Type)
    (unmarried married : E)
    (abstains : E → Prop)
    (resembles : E → E → Prop)
    (earlierState : abstains unmarried)
    (comparison : resembles married unmarried)
    (literalTransfer : ∀ x y, resembles x y → abstains y → abstains x)
    : abstains married := literalTransfer married unmarried comparison earlierState

/-- ST Suppl. 41.3. Exodus, Isaiah and prophetic contemplation (objection 2). -/
theorem a_temporary_preclusion_of_revelation_proves_fault_only_if_every_such_preclusion_breaks_union_with_god_in_grace
    (E : Type)
    (marriageAct : E)
    (precludesPresentContemplation breaksUnionWithGod fault : E → Prop)
    (restricted : precludesPresentContemplation marriageAct)
    (identification : ∀ x, precludesPresentContemplation x → breaksUnionWithGod x)
    (moralRule : ∀ x, breaksUnionWithGod x → fault x)
    : fault marriageAct := moralRule marriageAct (identification marriageAct restricted)

/-- ST Suppl. 41.3. Concupiscence accompanying an act (objection 3). -/
theorem the_universal_fault_claim_requires_the_disorder_accompanying_an_act_to_constitute_an_intrinsic_fault_of_that_act
    (E : Type)
    (marital hasConcupiscence intrinsicallyWrong fault : E → Prop)
    (accompaniment : ∀ x, marital x → hasConcupiscence x)
    (transfer : ∀ x, hasConcupiscence x → intrinsicallyWrong x)
    (moralRule : ∀ x, intrinsicallyWrong x → fault x)
    : ∀ x, marital x → fault x := fun x h => moralRule x (transfer x (accompaniment x h))

/-- ST Suppl. 41.3. Lombard on excusing goods (objection 4). -/
theorem the_need_for_an_excusing_good_would_prove_fault_if_every_excused_act_remained_faulty
    (E : Type)
    (maritalAct : E)
    (needsExcusingGood faulty : E → Prop)
    (lombard : needsExcusingGood maritalAct)
    (interpretation : ∀ x, needsExcusingGood x → faulty x)
    : faulty maritalAct := interpretation maritalAct lombard

/-- ST Suppl. 41.3. Natural and moral species (objection 5). -/
theorem a_shared_natural_end_transfers_the_judgment_of_adultery_only_if_natural_kind_determines_moral_kind
    (E F G : Type)
    (adultery marriageAct : E)
    (naturalKind : E → F)
    (moralKind : E → G)
    (wrongful : G → Prop)
    (commonEnd : naturalKind adultery = naturalKind marriageAct)
    (determination : ∀ x y, naturalKind x = naturalKind y → moralKind x = moralKind y)
    (fault : wrongful (moralKind adultery))
    : wrongful (moralKind marriageAct) := (determination adultery marriageAct commonEnd) ▸ fault

/-- ST Suppl. 41.3. Pleasure and the exercise of reason (objection 6). -/
theorem absorption_of_present_attention_excludes_virtue_only_if_it_removes_rational_order
    (E : Type)
    (act : E)
    (absorbsAttention removesRationalOrder contraryToVirtue : E → Prop)
    (intensity : absorbsAttention act)
    (identification : ∀ x, absorbsAttention x → removesRationalOrder x)
    (excess : ∀ x, removesRationalOrder x → contraryToVirtue x)
    : contraryToVirtue act := excess act (identification act intensity)

/-- ST Suppl. 41.3. Apostolic counsel on marriage and offspring (contrary argument 1). -/
theorem apostolic_approval_of_procreation_supplies_a_permitted_marital_act_when_the_approved_end_requires_it
    (E : Type)
    (couple : E)
    (approvedProcreation hasPermittedMaritalAct : E → Prop)
    (pastoralInstruction : approvedProcreation couple)
    (requiredMeans : ∀ x, approvedProcreation x → hasPermittedMaritalAct x)
    : ∃ x, hasPermittedMaritalAct x := ⟨couple, requiredMeans couple pastoralInstruction⟩

/-- ST Suppl. 41.3. A duty in 1 Corinthians 7 (contrary argument 2). -/
theorem the_pauline_precept_gives_an_instance_in_which_a_conjugal_act_is_not_a_sin
    (E : Type)
    (dueAct : E)
    (marital commanded sinful : E → Prop)
    (exampleOfMarriage : marital dueAct)
    (paul : commanded dueAct)
    (commandRule : ∀ x, commanded x → ¬ sinful x)
    : ∃ x, marital x ∧ ¬ sinful x := ⟨dueAct, exampleOfMarriage, commandRule dueAct paul⟩

/-- ST Suppl. 41.3. Reading the qualifier in Paul (reply 1). -/
theorem a_qualified_comparison_can_preserve_detachment_while_permitting_the_use_to_which_it_applies
    (E : Type)
    (marriage worldlyGoods : E)
    (usePermitted enjoymentAsFinalEndForbidden : E → Prop)
    (useOfGoods : usePermitted worldlyGoods)
    (paulOnGoods : enjoymentAsFinalEndForbidden worldlyGoods)
    (parallel : usePermitted worldlyGoods ∧ enjoymentAsFinalEndForbidden worldlyGoods → usePermitted marriage ∧ enjoymentAsFinalEndForbidden marriage)
    : usePermitted marriage ∧ enjoymentAsFinalEndForbidden marriage := parallel ⟨useOfGoods, paulOnGoods⟩

/-- ST Suppl. 41.3. Habitual union and actual contemplation (reply 2). -/
theorem a_lawful_occupation_may_interrupt_contemplation_without_breaking_the_habit_of_grace
    (E : Type)
    (ordinaryOccupation maritalAct : E)
    (lawful precludesContemplation destroysHabit : E → Prop)
    (exampleOfWork : lawful ordinaryOccupation ∧ precludesContemplation ordinaryOccupation)
    (habit : ∀ x, lawful x → ¬ destroysHabit x)
    (distraction : precludesContemplation maritalAct)
    : ¬ (∀ x, precludesContemplation x → destroysHabit x) ∧ precludesContemplation maritalAct := ⟨fun h => habit ordinaryOccupation exampleOfWork.1 (h ordinaryOccupation exampleOfWork.2), distraction⟩

/-- ST Suppl. 41.3. Penalty and fault (reply 3). -/
theorem a_penal_impairment_in_a_power_does_not_imply_present_fault_without_consent_to_disorder
    (E : Type)
    (act : E)
    (penalImpairment presentFault consentsToDisorder : E → Prop)
    (penalty : penalImpairment act)
    (orderedAct : ¬ consentsToDisorder act)
    (culpability : ∀ x, presentFault x → consentsToDisorder x)
    : penalImpairment act ∧ ¬ presentFault act := ⟨penalty, fun h => orderedAct (culpability act h)⟩

/-- ST Suppl. 41.3. Full and partial excuse (reply 4). -/
theorem full_excuse_can_remove_all_fault_even_when_an_act_has_an_outward_likeness_to_disorder
    (E : Type)
    (act : E)
    (resemblesDisorder fullyExcused remainsAtFault : E → Prop)
    (likeness : resemblesDisorder act)
    (marriageGoods : fullyExcused act)
    (full : ∀ x, fullyExcused x → ¬ remainsAtFault x)
    : ∃ x, resemblesDisorder x ∧ ¬ remainsAtFault x := ⟨act, likeness, full act marriageGoods⟩

/-- ST Suppl. 41.3. A circumstance determining moral species (reply 5). -/
theorem a_circumstance_can_distinguish_the_moral_species_of_acts_with_one_natural_endpoint
    (E F G : Type)
    (marriageAct adultery : E)
    (naturalKind : E → F)
    (moralKind : E → G)
    (withSpouse : E → Prop)
    (sameNature : naturalKind marriageAct = naturalKind adultery)
    (circumstance : withSpouse marriageAct ∧ ¬ withSpouse adultery)
    (moralDistinction : ∀ x y, withSpouse x → ¬ withSpouse y → moralKind x ≠ moralKind y)
    : naturalKind marriageAct = naturalKind adultery ∧ moralKind marriageAct ≠ moralKind adultery := ⟨sameNature, moralDistinction marriageAct adultery circumstance.1 circumstance.2⟩

/-- ST Suppl. 41.3. The time at which reason orders an act (reply 6). -/
theorem a_prior_rational_choice_can_order_an_act_during_which_reason_is_not_currently_deliberating
    (E : Type)
    (act : E)
    (previouslyOrdered currentlyDeliberating morallyDisordered : E → Prop)
    (previous : previouslyOrdered act)
    (absorption : ¬ currentlyDeliberating act)
    (rule : ∀ x, previouslyOrdered x → ¬ morallyDisordered x)
    : ¬ (∀ x, ¬ currentlyDeliberating x → morallyDisordered x) := fun h => rule act previous (h act absorption)

/-- ST Suppl. 41.4. The denial of reward in the cited homily (objection 1). -/
theorem denial_of_every_reward_would_exclude_merit_under_the_reward_relation
    (E : Type)
    (act : E)
    (earnsReward meritorious : E → Prop)
    (attributedText : ¬ earnsReward act)
    (meritRule : ∀ x, meritorious x → earnsReward x)
    : ¬ meritorious act := fun h => attributedText (meritRule act h)

/-- ST Suppl. 41.4. Praise of virginity (objection 2). -/
theorem praise_for_renunciation_excludes_merit_only_if_no_meritorious_act_may_be_set_aside_for_a_greater_good
    (E : Type)
    (conjugalAct : E)
    (praisedToForego meritorious : E → Prop)
    (virginity : praisedToForego conjugalAct)
    (exclusive : ∀ x, meritorious x → ¬ praisedToForego x)
    : ¬ meritorious conjugalAct := fun h => exclusive conjugalAct h virginity

/-- ST Suppl. 41.4. What follows from a concession (objection 3). -/
theorem receiving_a_concession_excludes_merit_only_if_merit_cannot_attach_to_the_use_of_a_benefit
    (E : Type)
    (act : E)
    (usesConcession receivesBenefit meritorious : E → Prop)
    (indulgence : usesConcession act)
    (benefit : ∀ x, usesConcession x → receivesBenefit x)
    (prohibition : ∀ x, receivesBenefit x → ¬ meritorious x)
    : ¬ meritorious act := prohibition act (benefit act indulgence)

/-- ST Suppl. 41.4. Difficulty and pleasure (objection 4). -/
theorem a_pleasurable_act_excludes_merit_only_if_pleasure_precludes_every_kind_of_difficulty_required_for_merit
    (E : Type)
    (act : E)
    (pleasurable difficult meritorious : E → Prop)
    (pleasure : pleasurable act)
    (exclusion : ∀ x, pleasurable x → ¬ difficult x)
    (requirement : ∀ x, meritorious x → difficult x)
    : ¬ meritorious act := fun h => exclusion act pleasure (requirement act h)

/-- ST Suppl. 41.4. The first movement of desire (objection 5). -/
theorem the_first_movement_excludes_merit_if_it_is_always_venially_disordered_in_the_act
    (E : Type)
    (act : E)
    (firstMovement veniallyDisordered meritorious : E → Prop)
    (movement : firstMovement act)
    (universalFault : ∀ x, firstMovement x → veniallyDisordered x)
    (opposed : ∀ x, veniallyDisordered x → ¬ meritorious x)
    : ¬ meritorious act := opposed act (universalFault act movement)

/-- ST Suppl. 41.4. Fulfilling a precept through charity (contrary argument 1). -/
theorem charity_and_fulfillment_of_the_command_supply_a_case_of_merit
    (E : Type)
    (dueAct : E)
    (fulfillsPrecept fromCharity meritorious : E → Prop)
    (paul : fulfillsPrecept dueAct)
    (motive : fromCharity dueAct)
    (meritRule : ∀ x, fulfillsPrecept x → fromCharity x → meritorious x)
    : meritorious dueAct := meritRule dueAct paul motive

/-- ST Suppl. 41.4. Justice in rendering what is due (contrary argument 2). -/
theorem rendering_a_due_can_merit_through_the_virtue_of_justice
    (E : Type)
    (dueAct : E)
    (rendersDue actOfJustice meritorious : E → Prop)
    (payment : rendersDue dueAct)
    (justice : ∀ x, rendersDue x → actOfJustice x)
    (virtueRule : ∀ x, actOfJustice x → meritorious x)
    : meritorious dueAct := virtueRule dueAct (justice dueAct payment)

inductive ConjugalIntention where
  | justice | religion | boundedDesire | unboundedDesire
  deriving DecidableEq

inductive ConjugalAssessment where
  | meritorious | venial | mortal
  deriving DecidableEq

def assessConjugalIntention : ConjugalIntention → ConjugalAssessment
  | .justice | .religion => .meritorious
  | .boundedDesire => .venial
  | .unboundedDesire => .mortal

/-- ST Suppl. 41.4. The assessment presupposes deliberate will in a person in grace. -/
theorem the_assessment_of_a_deliberate_act_in_grace_distinguishes_two_virtuous_intentions_and_two_extents_of_desire
    (motive : ConjugalIntention) :
    (assessConjugalIntention motive = .meritorious ↔ motive = .justice ∨ motive = .religion) ∧
    (assessConjugalIntention motive = .venial ↔ motive = .boundedDesire) ∧
    (assessConjugalIntention motive = .mortal ↔ motive = .unboundedDesire) := by
  cases motive <;> decide

/-- ST Suppl. 41.4. Substantial and accidental reward (reply 1). -/
theorem the_absence_of_an_accidental_reward_for_labor_can_coexist_with_substantial_merit_from_charity
    (E : Type)
    (act : E)
    (hasCharity hasLabor substantialMerit laborReward : E → Prop)
    (motive : hasCharity act)
    (ease : ¬ hasLabor act)
    (charityRule : ∀ x, hasCharity x → substantialMerit x)
    (laborRule : ∀ x, laborReward x → hasLabor x)
    : substantialMerit act ∧ ¬ laborReward act := ⟨charityRule act motive, fun h => ease (laborRule act h)⟩

/-- ST Suppl. 41.4. Two meritorious goods (reply 2). -/
theorem choosing_a_higher_positive_merit_is_compatible_with_the_merit_of_the_lower_good
    (E : Type)
    (lesser greater : E)
    (merit : E → Nat)
    (valueOfLesser : 0 < merit lesser)
    (ordering : merit lesser < merit greater)
    : 0 < merit lesser ∧ 0 < merit greater ∧ merit lesser ≠ merit greater := ⟨valueOfLesser, Nat.lt_trans valueOfLesser ordering, Nat.ne_of_lt ordering⟩

/-- ST Suppl. 41.4. Two senses of indulgence (reply 3). -/
theorem a_good_use_of_a_granted_benefit_can_merit_even_when_a_tolerated_fault_cannot
    (E : Type)
    (permittedGood toleratedFault : E)
    (granted wellUsed meritorious venial : E → Prop)
    (concession : granted permittedGood ∧ wellUsed permittedGood)
    (goodUse : ∀ x, granted x → wellUsed x → meritorious x)
    (tolerated : venial toleratedFault)
    (faultRule : ∀ x, venial x → ¬ meritorious x)
    : meritorious permittedGood ∧ ¬ meritorious toleratedFault := ⟨goodUse permittedGood concession.1 concession.2, faultRule toleratedFault tolerated⟩

/-- ST Suppl. 41.4. Two respects in which an act can be difficult (reply 4). -/
theorem difficulty_in_ordering_the_mean_can_be_present_without_laborious_effort
    (E : Type)
    (act : E)
    (difficultyOfMean laborious eligibleEssential eligibleAccidental : E → Prop)
    (mean : difficultyOfMean act)
    (ease : ¬ laborious act)
    (essentialCondition : ∀ x, difficultyOfMean x → eligibleEssential x)
    (accidentalCondition : ∀ x, eligibleAccidental x → laborious x)
    : eligibleEssential act ∧ ¬ eligibleAccidental act := ⟨essentialCondition act mean, fun h => ease (accidentalCondition act h)⟩

/-- ST Suppl. 41.4. The object of the first movement (reply 5). -/
theorem a_first_movement_toward_an_ordered_good_fails_the_authors_condition_for_venial_fault_as_a_first_movement
    (E F : Type)
    (movement : E)
    (target : E → F)
    (disordered : F → Prop)
    (veniallyFaultyFirstMovement : E → Prop)
    (orderedTarget : ¬ disordered (target movement))
    (domain : ∀ x, veniallyFaultyFirstMovement x → disordered (target x))
    : ¬ veniallyFaultyFirstMovement movement := fun h => orderedTarget (domain movement h)

end Aquinas.Supplement
