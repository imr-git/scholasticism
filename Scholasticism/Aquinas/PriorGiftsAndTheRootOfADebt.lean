import Scholasticism.Aquinas.CompassionReliefAndTheForgivenessOfAnOffense

namespace Aquinas.Prima

/-- ST I. 21.4, arg. 1 Judgment without mercy. -/
theorem judgment_without_mercy_is_a_counterexample_if_the_absence_of_release_excludes_every_kind_of_mercy
    (Kind : Type)
    (sentence : Kind)
    (divineWork unreleased mercy : Kind → Prop)
    (warning : divineWork sentence ∧ unreleased sentence)
    (exclusive : ∀ w, unreleased w → ¬ mercy w)
    : ¬ (∀ w, divineWork w → mercy w) := fun r => exclusive _ warning.2 (r _ warning.1)

/-- ST I. 21.4, arg. 2 Paul’s two peoples. -/
theorem emphasizing_truth_for_israel_and_mercy_for_the_gentiles_yields_exclusion_only_with_an_exclusivity_premise
    (Kind : Type)
    (jews gentiles : Kind)
    (attributedTruth attributedMercy just recipient : Kind → Prop)
    (paul : attributedTruth jews ∧ attributedMercy gentiles)
    (caseData : recipient gentiles)
    (exclusion : ∀ x, attributedMercy x → ¬ just x)
    : attributedTruth jews ∧ ¬ (∀ x, recipient x → just x) := ⟨paul.1,fun h => exclusion _ paul.2 (h _ caseData)⟩

/-- ST I. 21.4, arg. 3 A just person undergoes affliction. -/
theorem suffering_of_a_just_person_would_refute_universal_justice_if_every_such_affliction_were_unjust
    (Kind : Type)
    (affliction : Kind)
    (divineWork affectsJust just : Kind → Prop)
    (occurrence : divineWork affliction ∧ affectsJust affliction)
    (exclusion : ∀ x, affectsJust x → ¬ just x)
    : ¬ (∀ x, divineWork x → just x) := fun h => exclusion _ occurrence.2 (h _ occurrence.1)

/-- ST I. 21.4, arg. 4 Creation and the absent claimant. -/
theorem creation_ex_nihilo_would_exclude_both_justice_and_mercy_if_both_required_an_existing_subject_with_a_claim
    (Kind : Type)
    (creation : Kind)
    (hasPriorSubject just merciful : Kind → Prop)
    (novelty : ¬ hasPriorSubject creation)
    (debt : ∀ a, just a → hasPriorSubject a)
    (distress : ∀ a, merciful a → hasPriorSubject a)
    : ¬ just creation ∧ ¬ merciful creation := ⟨fun h => novelty (debt _ h),fun h => novelty (distress _ h)⟩

/-- ST I. 21.4, s. c. The paths of the Lord. -/
theorem the_psalms_all_paths_formula_reaches_all_divine_works_given_the_relevant_scope_of_path
    (Kind : Type)
    (divineWork path mercy truth just : Kind → Prop)
    (scope : ∀ x, divineWork x → path x)
    (psalm : ∀ x, path x → mercy x ∧ truth x)
    (reading : ∀ x, truth x → just x)
    : ∀ x, divineWork x → mercy x ∧ just x := by
  intro x h
  have p := psalm _ (scope _ h)
  exact ⟨p.1,reading _ p.2⟩

/-- ST I. 21.4, co. The regress from hands to a freely given nature. -/
theorem a_claim_to_a_human_perfection_requires_an_unowed_ground_if_the_order_of_debts_is_well_founded
    (Kind : Type)
    (claim : Kind)
    (prior : Kind → Kind → Prop)
    (gratuitous fromMercy : Kind → Prop)
    (terminates : WellFounded prior)
    (first : ∀ x, (¬ (∃ p, prior p x)) → gratuitous x)
    (source : ∀ x, gratuitous x → fromMercy x)
    : ∃ r, InSeries prior r claim ∧ gratuitous r ∧ fromMercy r := by
  obtain ⟨r,chain,free⟩ := a_claim_upon_a_gift_ultimately_has_a_free_ground Kind claim prior gratuitous terminates first
  exact ⟨r,chain,free,source _ free⟩

/-- ST I. 21.4, co. A blessed creature without prior misery. -/
theorem the_wide_use_of_mercy_in_every_work_cannot_be_replaced_by_the_relief_of_preexisting_misery
    (Kind : Type)
    (blessed : Kind)
    (benefits miserable relieved governed : Kind → Prop)
    (given : benefits blessed)
    (state : ¬ miserable blessed)
    (strict : ∀ p, relieved p → miserable p)
    (government : governed blessed)
    : governed blessed ∧ ¬ (∀ p, benefits p → relieved p) := by
  have h := Lombard.the_heavens_depend_on_divine_governance_in_the_absence_of_misery_in_the_strict_sense_of_mercy blessed benefits miserable relieved governed given state strict government
  obtain ⟨p,g,n⟩ := h.2
  exact ⟨h.1.1,fun all => n (all _ g)⟩

/-- ST I. 21.4, co. The abundance of the primary cause. -/
theorem a_gift_can_exceed_the_measure_required_for_due_order_while_preserving_that_order
    (minimum extra actual : Nat)
    (overflow : 0 < extra)
    (grant : actual = minimum + extra)
    : minimum ≤ actual ∧ minimum < actual := by omega

/-- ST I. 21.4, ad 1 Mercy in the unremitted verdict. -/
theorem a_true_verdict_and_a_penalty_below_desert_satisfy_justice_and_mercy_without_requiring_release
    (Kind : Type)
    (day : Kind)
    (penalty : Kind → Nat)
    (desert : Nat)
    (released relief trueVerdict : Kind → Prop)
    (endures : ∀ t, 0 < penalty t)
    (lighter : ∀ t, penalty t < desert)
    (release : ∀ t, released t → penalty t = 0)
    (mercy : ∀ t, penalty t < desert → relief t)
    (verdict : trueVerdict day)
    : ∃ t, trueVerdict t ∧ relief t ∧ ¬ released t := by
  have h := Lombard.the_truth_of_the_verdict_and_the_absence_of_release_do_not_exclude_mitigating_mercy day penalty desert released relief trueVerdict endures lighter release mercy verdict
  exact ⟨day,h.1,h.2.2.1,h.2.1⟩

/-- ST I. 21.4, ad 1 The woman in Luke 7. -/
theorem charity_grounding_forgiveness_can_itself_be_a_gift_of_mercy
    (Kind : Type)
    (woman : Kind)
    (infusedCharity loves pardoned : Kind → Prop)
    (independentOfGift : Kind → Prop)
    (gift : infusedCharity woman)
    (charity : ∀ p, infusedCharity p → loves p)
    (remission : ∀ p, loves p → pardoned p)
    (dependence : ∀ p, infusedCharity p → ¬ independentOfGift p)
    : pardoned woman ∧ ¬ independentOfGift woman := ⟨remission _ (charity _ gift),dependence _ gift⟩

/-- ST I. 21.4, ad 1 Two debts and their cancellation. -/
theorem the_two_debtors_supply_a_different_direction_of_explanation_for_the_womans_manifest_love
    (Kind : Type)
    (greaterDebtor smallerDebtor : Kind)
    (forgiven love : Kind → Nat)
    (greaterDebt : forgiven greaterDebtor = 500)
    (smallerDebt : forgiven smallerDebtor = 50)
    (response : ∀ x y, forgiven x < forgiven y → love x < love y)
    : forgiven smallerDebtor < forgiven greaterDebtor ∧ love smallerDebtor < love greaterDebtor := by
  have lt : forgiven smallerDebtor < forgiven greaterDebtor := by omega
  exact ⟨lt,response _ _ lt⟩

/-- ST I. 21.4, ad 2 The promises made to Israel. -/
theorem a_promise_to_the_patriarchs_can_supply_a_specific_ground_of_justice_without_exhausting_justice_in_conversion
    (Kind : Type)
    (israel gentiles : Kind)
    (promiseToAncestors receivesMercy just : Kind → Prop)
    (covenant : promiseToAncestors israel ∧ ¬ promiseToAncestors gentiles)
    (orderOfGifts : just israel ∧ just gentiles)
    (mercy : receivesMercy israel ∧ receivesMercy gentiles)
    : (just israel ∧ receivesMercy israel) ∧ (just gentiles ∧ receivesMercy gentiles) ∧ ¬ (∀ p, just p → promiseToAncestors p) := ⟨⟨orderOfGifts.1,mercy.1⟩,⟨orderOfGifts.2,mercy.2⟩,fun h => covenant.2 (h _ orderOfGifts.2)⟩

/-- ST I. 21.4, ad 3 Affliction with a further end. -/
theorem a_corrective_and_directive_affliction_is_a_counterexample_to_the_exclusion_used_in_the_third_objection
    (Kind : Type)
    (trial : Kind)
    (befallsJust purges directs correctiveGood : Kind → Prop)
    (present : befallsJust trial)
    (purpose : purges trial ∧ directs trial)
    (remedy : ∀ a, purges a → directs a → correctiveGood a)
    : correctiveGood trial ∧ ¬ (∀ a, befallsJust a → ¬ correctiveGood a) := by
  have good := remedy _ purpose.1 purpose.2
  exact ⟨good,fun ex => ex _ present good⟩

/-- ST I. 21.4, ad 4 The prior order in knowledge. -/
theorem creation_can_agree_with_known_wisdom_when_no_created_subject_preexists
    (Kind : Type)
    (work : Kind)
    (intended known existed made conforms receivesBeing : Kind → Prop)
    (plan : intended work)
    (knowledge : ∀ x, intended x → known x)
    (newness : ∀ x, intended x → ¬ existed x)
    (creation : made work)
    (wisdom : ∀ x, known x → made x → conforms x)
    (gift : ∀ x, made x → receivesBeing x)
    : conforms work ∧ receivesBeing work ∧ ¬ existed work := by
  have h := Lombard.a_created_thing_is_known_before_its_natural_existence work intended known existed plan knowledge newness
  exact ⟨wisdom _ h.1 creation,gift _ creation,h.2⟩

end Aquinas.Prima
