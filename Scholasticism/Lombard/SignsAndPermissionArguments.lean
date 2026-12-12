import Scholasticism.Lombard.ActivePowerArguments
namespace Lombard

/-- I.45.2–3. The essential act and the created object of that act need not denote the same reality. -/
theorem a_work_can_be_willed_without_being_identical_to_the_will_that_wills_it {Thing : Type}
    (god work : Thing)
    (willed created : Thing → Prop)
    (intended : willed work)
    (temporal : created work)
    (uncreated : ¬ created god) :
    willed work ∧ work ≠ god := by
  exact ⟨intended, fun same => uncreated (same ▸ temporal)⟩

/-- I.45.4 §§1–3. In the order of efficient causal superiority specified by Augustine, the supreme will cannot itself have such a cause. -/
theorem a_supreme_will_has_no_prior_efficient_cause_under_the_priority_principle {Being : Type}
    (will : Being)
    (causes greater : Being → Being → Prop)
    (priority : ∀ a b, causes a b → greater a b)
    (supreme : ∀ a, ¬ greater a will) :
    ¬ (∃ a, causes a will) := by
  rintro ⟨a, causal⟩
  exact supreme a (priority a will causal)

/-- I.45.5–7. A sign arising in time cannot be identified with the eternal good pleasure it signifies. -/
theorem a_temporal_sign_of_the_will_and_the_eternal_good_pleasure_are_distinct {Reality : Type}
    (sign goodPleasure : Reality)
    (eternal : Reality → Prop)
    (signifies : Reality → Reality → Prop)
    (reference : signifies sign goodPleasure)
    (temporal : ¬ eternal sign)
    (lasting : eternal goodPleasure) :
    signifies sign goodPleasure ∧ sign ≠ goodPleasure := by
  exact ⟨reference, fun same => temporal (same ▸ lasting)⟩

/-- I.46.2 §§2–3. Augustine construes the universal in terms of the source of anyone’s salvation. -/
theorem every_salvation_requires_the_divine_will_without_every_person_being_saved {Person : Type}
    (unsaved : Person)
    (saved willed : Person → Prop)
    (dependence : ∀ p, saved p → willed p)
    (efficacy : ∀ p, willed p → saved p)
    (loss : ¬ saved unsaved) :
    (∀ p, saved p → willed p) ∧ ¬ (∀ p, willed p) := by
  exact ⟨dependence, fun everyone => loss (efficacy unsaved (everyone unsaved))⟩

/-- I.46.3 §§7–11. The positive willingness to permit is compatible with rejecting authorship and effective prevention. -/
theorem a_will_to_permit_an_event_need_not_be_a_will_to_cause_it {Action : Type}
    (evil : Action)
    (occurs positiveWill prevents authors permits : Action → Prop)
    (actual : occurs evil)
    (notAuthor : ¬ authors evil)
    (creation : ∀ a, positiveWill a → authors a)
    (prevention : ∀ a, prevents a → ¬ occurs a)
    (permission : permits evil) :
    permits evil ∧ ¬ positiveWill evil ∧ ¬ prevents evil := by
  exact ⟨permission, permission_excludes_authorship_and_effective_prevention evil occurs positiveWill prevents authors actual notAuthor creation prevention⟩

/-- I.46.4–6. The good use of a fault or benefit to another does not confer intrinsic goodness on the fault. -/
theorem a_benefit_from_an_evil_does_not_make_the_fault_good_in_itself {Act Benefit : Type}
    (fault : Act)
    (fruit : Benefit)
    (occasions : Act → Benefit → Prop)
    (goodFruit : Benefit → Prop)
    (goodInItself : Act → Prop)
    (occasion : occasions fault fruit)
    (profit : goodFruit fruit)
    (evil : ¬ goodInItself fault) :
    (∃ benefit, occasions fault benefit ∧ goodFruit benefit) ∧ ¬ goodInItself fault := by
  exact ⟨⟨fruit, occasion, profit⟩, evil⟩

/-- I.46.7 §§3–4. Source of truth about a fault and source of the fault described differ in type and extension. -/
theorem truth_about_a_fault_and_authorship_of_the_fault_have_distinct_objects {Statement Act : Type}
    (report : Statement)
    (fault : Act)
    (describes : Statement → Act → Prop)
    (trueReport divineTruth : Statement → Prop)
    (authored : Act → Prop)
    (reference : describes report fault)
    (truth : trueReport report)
    (illumination : ∀ s, trueReport s → divineTruth s)
    (privation : ¬ authored fault) :
    divineTruth report ∧ ¬ (∀ s a, divineTruth s → describes s a → authored a) := by
  have fromTruth := illumination report truth
  exact ⟨fromTruth, fun transfer => privation (transfer report fault fromTruth reference)⟩

/-- I.46. Lombard distinguishes the benefit to the poor recipient and the standing of the giver who lacks a right intention. SCTA pll1d46c5-d1e3510. -/
theorem a_gift_can_benefit_the_needy_recipient_without_making_the_givers_intention_good {Act : Type}
    (alms : Act)
    (helpsRecipient rightIntention goodForAgent : Act → Prop)
    (relief : helpsRecipient alms)
    (defect : ¬ rightIntention alms)
    (criterion : ∀ act, goodForAgent act → rightIntention act) :
    ∃ act, helpsRecipient act ∧ ¬ goodForAgent act := by
  exact ⟨alms, relief, fun claim => defect (criterion alms claim)⟩

/-- I.46, SCTA pll1d46c7-d1e3530, pll1d46c7-d1e3536, pll1d46c7-d1e3551. Augustine distinguishes production of positive being from a voluntary deficiency. -/
theorem a_defection_due_to_lack_is_not_a_positive_nature_produced_by_the_creator {Aspect : Type}
    (creature fault : Aspect)
    (madeByGod positive lacksDueGood : Aspect → Prop)
    (creation : madeByGod creature)
    (produces : ∀ x, madeByGod x → positive x)
    (defection : lacksDueGood fault)
    (privation : ∀ x, lacksDueGood x → ¬ positive x) :
    creature ≠ fault ∧ ¬ madeByGod fault := by
  have absent : ¬ madeByGod fault := fun h => privation fault defection (produces fault h)
  exact ⟨fun h => absent (h ▸ creation), absent⟩

/-- I.46 c.2 §1. Augustine distinguishes Jerusalem’s resistance from what is effected in the children. SCTA pll1d46c2-d1e3514. -/
theorem jerusalems_opposition_need_not_frustrate_the_gathering_that_god_effectively_wills {Child : Type}
    (child : Child)
    (divinelyWilled welcomedByCity gathered : Child → Prop)
    (purpose : divinelyWilled child)
    (doesNotWant : ¬ welcomedByCity child)
    (efficacy : ∀ c, divinelyWilled c → gathered c) :
    (∃ c, gathered c ∧ ¬ welcomedByCity c) ∧ ¬ (∀ c, ¬ welcomedByCity c → ¬ gathered c) := by
  have done := efficacy child purpose
  exact ⟨⟨child, done, doesNotWant⟩, fun veto => veto child doesNotWant done⟩

/-- I.46 c.7 §4. Lombard refutes an illicit transfer by applying its form to the prohibition of theft. SCTA pll1d46c7-d1e3588. -/
theorem the_prohibition_of_theft_cannot_be_transferred_to_the_truthful_assertion_that_it_occurs {Act Assertion : Type}
    (theft : Act)
    (report : Assertion)
    (reports : Assertion → Act → Prop)
    (forbiddenAct : Act → Prop)
    (trueAssertion forbiddenAssertion : Assertion → Prop)
    (reference : reports report theft)
    (prohibition : forbiddenAct theft)
    (fact : trueAssertion report)
    (truthful : ∀ s, trueAssertion s → ¬ forbiddenAssertion s) :
    ¬ (∀ a s, forbiddenAct a → reports s a → forbiddenAssertion s) ∧ (trueAssertion report ∧ forbiddenAct theft) := by
  have permitted := truthful report fact
  exact ⟨fun transfer => permitted (transfer theft report prohibition reference), fact, prohibition⟩

/-- I.46 c.3 §§4–5, SCTA pll1d46c3-d1e3517 and pll1d46c3-d1e3532; Quaracchi I, p. 280, §418, apparatus l and m. The missing disjunct cannot be supplied by an appeal to omnipotence alone. -/
theorem the_first_schools_inference_to_willing_an_actual_evil_requires_an_exhaustive_disjunction_of_volitions {Event : Type}
    (fault : Event)
    (occurs willsOccurrence willsAbsence : Event → Prop)
    (actual : occurs fault)
    (efficacy : ∀ x, willsAbsence x → ¬ occurs x) :
    ¬ willsAbsence fault ∧ ((willsOccurrence fault ∨ willsAbsence fault) ↔ willsOccurrence fault) := by
  have excluded : ¬ willsAbsence fault := fun absent => efficacy fault absent actual
  refine ⟨excluded, ⟨?_, Or.inl⟩⟩
  intro either
  exact either.elim (fun positive => positive) (fun negative => False.elim (excluded negative))

/-- I.46 c.3 §§7–10, SCTA pll1d46c3-d1e3573 and pll1d46c3-d1e3581. The opposed response uses two reductios to defeat the first school’s exhaustivity premise. -/
theorem the_counterposition_rejects_exhaustivity_without_leaving_either_of_the_positive_volitions_frustrated {Event : Type}
    (fault : Event)
    (occurs willsOccurrence willsAbsence authors permits : Event → Prop)
    (actual : occurs fault)
    (noAuthor : ¬ authors fault)
    (production : ∀ e, willsOccurrence e → authors e)
    (prevention : ∀ e, willsAbsence e → ¬ occurs e)
    (leave : permits fault) :
    (permits fault ∧ occurs fault) ∧ ¬ (willsOccurrence fault ∨ willsAbsence fault) := by
  have middle := a_will_to_permit_an_event_need_not_be_a_will_to_cause_it fault occurs willsOccurrence willsAbsence authors permits actual noAuthor production prevention leave
  exact ⟨⟨middle.1, actual⟩, fun exclusive => exclusive.elim middle.2.1 middle.2.2⟩

/-- I.46. Augustine argues from a lesser excellence and distinguishes authorship from subsequent benefit. SCTA pll1d46c6-d1e3572. -/
theorem the_argument_from_the_wise_person_excludes_divine_authorship_of_a_persons_moral_deterioration {Agent Event : Type}
    (wise god : Agent)
    (fall : Event)
    (causes willsAsAuthor : Agent → Event → Prop)
    (humanWisdom : ¬ causes wise fall)
    (comparison : causes god fall → causes wise fall)
    (authorship : ∀ a e, willsAsAuthor a e ↔ causes a e) :
    ¬ causes god fall ∧ ¬ willsAsAuthor god fall := by
  have noCause : ¬ causes god fall := fun blame => humanWisdom (comparison blame)
  exact ⟨noCause, fun willed => noCause ((authorship god fall).1 willed)⟩

/-- I.45. Augustine distinguishes real proximate causes from false conjectures. A real cause of an eclipse need not be the first cause, and assigning it does not supply an efficient cause of the divine will. SCTA pll1d45c4-d1e3578. -/
theorem a_true_proximate_cause_of_an_event_does_not_exclude_its_higher_cause_while_a_false_conjecture_explains_neither {Being : Type}
    (will proximate conjecture eclipse : Being)
    (causes prior : Being → Being → Prop)
    (supreme : ∀ x, ¬ prior x will)
    (ordering : ∀ x y, causes x y → prior x y)
    (governance : causes will eclipse)
    (localCause : causes proximate eclipse)
    (mistake : ¬ causes conjecture eclipse)
    (different : proximate ≠ will) :
    (causes will eclipse ∧ causes proximate eclipse ∧ proximate ≠ will) ∧ proximate ≠ conjecture ∧ ¬ causes proximate will := by
  have first := a_supreme_will_has_no_prior_efficient_cause_under_the_priority_principle will causes prior ordering supreme
  have other : proximate ≠ conjecture := fun eq => mistake (eq ▸ localCause)
  exact ⟨⟨governance, localCause, different⟩, other, fun h => first ⟨proximate, h⟩⟩

/-- I.45. Augustine contrasts surprise at less frequent events with familiarity concerning ordinary changes, and describes eclipses as discoverable within the natural order. SCTA pll1d45c4-d1e3578. -/
theorem a_rare_eclipse_can_arouse_wonder_and_yet_belong_to_the_same_natural_order_as_familiar_changes {Event : Type}
    (eclipse ordinary : Event)
    (ordered frequent astonishes investigated : Event → Prop)
    (rare : ¬ frequent eclipse)
    (familiar : frequent ordinary)
    (natural : ordered ordinary ∧ ordered eclipse)
    (surprise : astonishes eclipse)
    (study : investigated eclipse) :
    (ordered eclipse ∧ astonishes eclipse ∧ investigated eclipse) ∧ eclipse ≠ ordinary ∧ ¬ (∀ x, astonishes x → ¬ ordered x) ∧ ¬ (∀ x, ordered x → frequent x) := by
  have distinct : eclipse ≠ ordinary := fun eq => rare (eq ▸ familiar)
  exact ⟨⟨natural.2, surprise, study⟩, distinct, fun extraordinary => extraordinary eclipse surprise natural.2, fun regular => rare (regular eclipse natural.2)⟩

/-- I.45. Lombard reads the plural wills in the Latin Psalm through the distinction between the single good pleasure and several temporal signs. The Greek and Latin plurals supply his textual premise. SCTA pll1d45c6-d1e3521. -/
theorem two_distinct_temporal_signs_can_bear_the_plural_name_of_wills_while_both_signify_one_good_pleasure {Reality : Type}
    (precept counsel will : Reality)
    (eternal : Reality → Prop)
    (signifies : Reality → Reality → Prop)
    (commandSign : signifies precept will)
    (counselSign : signifies counsel will)
    (commandTemporal : ¬ eternal precept)
    (counselTemporal : ¬ eternal counsel)
    (abiding : eternal will)
    (different : precept ≠ counsel) :
    (precept ≠ will ∧ counsel ≠ will) ∧ (∃ x y, x ≠ y ∧ signifies x will ∧ signifies y will) ∧ ¬ (∀ x y, signifies x will → signifies y will → x = y) := by
  have first := a_temporal_sign_of_the_will_and_the_eternal_good_pleasure_are_distinct precept will eternal signifies commandSign commandTemporal abiding
  have other := a_temporal_sign_of_the_will_and_the_eternal_good_pleasure_are_distinct counsel will eternal signifies counselSign counselTemporal abiding
  exact ⟨⟨first.2, other.2⟩, ⟨precept, counsel, different, first.1, other.1⟩, fun collapse => different (collapse precept counsel first.1 other.1)⟩

/-- I.45. Lombard compares the transferred name will with the transferred name wrath. An external effect can supply a true figurative attribution even when no corresponding passion is in God. SCTA pll1d45c6-d1e3581. -/
theorem an_external_sign_of_wrath_can_be_truthfully_named_without_postulating_a_divine_passion {Event : Type}
    (effect : Event)
    (externalSign namedWrath intrinsicPassion : Event → Prop)
    (manifestation : externalSign effect)
    (figure : ∀ x, externalSign x → namedWrath x)
    (divineImpassibility : ∀ x, externalSign x → ¬ intrinsicPassion x) :
    (namedWrath effect ∧ ¬ intrinsicPassion effect) ∧ ¬ (∀ x, namedWrath x → intrinsicPassion x) := by
  have name := figure effect manifestation
  have excluded := divineImpassibility effect manifestation
  exact ⟨⟨name, excluded⟩, fun transfer => excluded (transfer effect name)⟩

/-- I.45. The letter on spirit and letter tests the resistance of unbelief with a master who prescribes work in the vineyard and a different consequence for the servant who refuses. SCTA pll1d45c6-d1e3623. -/
theorem the_servant_can_disobey_the_vineyard_command_and_still_fall_under_the_masters_unchanged_provision_for_disobedience {Servant : Type}
    (worker : Servant)
    (commanded complies subjectToProvision : Servant → Prop)
    (precept : commanded worker)
    (refusal : ¬ complies worker)
    (secondClause : ∀ p, commanded p → ¬ complies p → subjectToProvision p) :
    (commanded worker ∧ ¬ complies worker ∧ subjectToProvision worker) ∧ ¬ (∀ p, commanded p ∧ ¬ complies p → ¬ subjectToProvision p) := by
  have consequence := secondClause worker precept refusal
  exact ⟨⟨precept, refusal, consequence⟩, fun defeat => defeat worker ⟨precept, refusal⟩ consequence⟩

/-- I.45. Lombard juxtaposes the sacrifice of Isaac with the healed mans proclamation in Mark. The given command can test faith, and the prohibition can present a model of avoiding self-praise. SCTA pll1d45c7-d1e3509. -/
theorem the_command_at_moriah_and_the_prohibition_after_the_healing_each_have_a_pedagogical_end_distinct_from_the_surface_outcome {Act : Type}
    (sacrifice proclamation : Act)
    (commanded decreed occurs prohibited divinelyPrevented : Act → Prop)
    (testing : commanded sacrifice)
    (spared : ¬ occurs sacrifice)
    (efficacy : ∀ x, decreed x → occurs x)
    (warning : prohibited proclamation)
    (published : occurs proclamation)
    (prevention : ∀ x, divinelyPrevented x → ¬ occurs x) :
    (∃ x, commanded x ∧ ¬ decreed x) ∧ (prohibited proclamation ∧ ¬ divinelyPrevented proclamation) ∧ ¬ (∀ x, prohibited x → divinelyPrevented x) := by
  have test := command_to_abraham_is_not_a_decree_of_completion sacrifice commanded decreed occurs testing spared efficacy
  have permitted : ¬ divinelyPrevented proclamation := fun stop => prevention proclamation stop published
  exact ⟨test.1, ⟨warning, permitted⟩, fun all => permitted (all proclamation warning)⟩

/-- I.46. The conditional about nothing in Quaracchi I, p. 285, section 424, has a different antecedent from the one printed in the Vetera Novis transcription. The causal alternatives are reduced by eliminating divine authorship. SCTA pll1d46c7-d1e3510. -/
theorem eliminating_divine_authorship_leaves_the_agent_other_creatures_and_the_no_cause_reading_distinguishable {Event : Type}
    (fall : Event)
    (inSelf inAnotherHuman inGod inOther inNothing hasCause good : Event → Prop)
    (division : inSelf fall ∨ (inGod fall ∨ inAnotherHuman fall ∨ inOther fall) ∨ inNothing fall)
    (onlyGood : ∀ e, inGod e → good e)
    (deterioration : ¬ good fall)
    (literalNothing : ∀ e, inNothing e → ¬ hasCause e) :
    ¬ inGod fall ∧ (inSelf fall ∨ inAnotherHuman fall ∨ inOther fall ∨ ¬ hasCause fall) := by
  have excluded : ¬ inGod fall := fun source => deterioration (onlyGood fall source)
  refine ⟨excluded, ?_⟩
  rcases division with self | (divine | human | other) | none
  · exact Or.inl self
  · exact False.elim (excluded divine)
  · exact Or.inr (Or.inl human)
  · exact Or.inr (Or.inr (Or.inl other))
  · exact Or.inr (Or.inr (Or.inr (literalNothing fall none)))

/-- I.46. Lombard moves from the absence of divine authorship to the lack of goodness. The converse direction of a causality premise, stated earlier in c.6, is required. SCTA pll1d46c7-d1e3525. -/
theorem the_inference_from_divine_nonauthorship_to_the_absence_of_goodness_uses_the_divine_origin_of_every_good {Event : Type}
    (fall deed : Event)
    (good divinelyProduced willedAsGood : Event → Prop)
    (notProduced : ¬ divinelyProduced fall)
    (everyGood : ∀ x, good x → divinelyProduced x)
    (deterioration : good deed → good fall)
    (willing : ∀ x, willedAsGood x → good x) :
    (¬ good fall ∧ ¬ good deed) ∧ ¬ willedAsGood deed := by
  have noFall : ¬ good fall := fun h => notProduced (everyGood fall h)
  have noDeed : ¬ good deed := fun h => noFall (deterioration h)
  exact ⟨⟨noFall, noDeed⟩, fun w => noDeed (willing deed w)⟩

/-- I.46. Augustine continues the case analysis beyond Lombards extract. An external persuader cannot account for deterioration by overriding an unwilling subject. SCTA pll1d46c7-d1e3510. -/
theorem a_persuader_who_cannot_force_the_unwilling_leaves_consent_as_a_condition_of_the_fall {Agent : Type}
    (subject outsider : Agent)
    (induced : Agent → Agent → Prop)
    (forced persuaded : Agent → Agent → Prop)
    (consents : Agent → Prop)
    (external : induced outsider subject)
    (alternatives : ∀ a b, induced a b → forced a b ∨ persuaded a b)
    (freedom : ∀ a, ¬ forced a subject)
    (persuasion : ∀ a b, persuaded a b → (¬ consents b → ¬ induced a b)) :
    persuaded outsider subject ∧ consents subject ∧ ¬ (∃ a, induced a subject ∧ ¬ consents subject) := by
  have byPersuasion : persuaded outsider subject := (alternatives outsider subject external).elim (fun forcedHere => False.elim (freedom outsider forcedHere)) (fun h => h)
  have consent : consents subject := Classical.byContradiction (fun denied => persuasion outsider subject byPersuasion denied external)
  exact ⟨byPersuasion, consent, fun ⟨_, _, denied⟩ => denied consent⟩

/-- I.46. The objector invokes the origin of all truth. In Augustine question 1 the example is a soul which is truly a soul yet can fall into error. The original conclusion concerns its origin. SCTA pll1d46c7-d1e3566. -/
theorem the_fallible_soul_cannot_be_the_truth_from_which_it_receives_its_being {Being : Type}
    (soul truth god : Being)
    (trulySoul liableToError : Being → Prop)
    (ground : Being → Being)
    (existsAsSoul : trulySoul soul)
    (fromTruth : ∀ x, trulySoul x → ground x = truth)
    (fallible : liableToError soul)
    (infallible : ¬ liableToError truth)
    (identification : truth = god) :
    (ground soul = god ∧ soul ≠ truth) ∧ ground soul ≠ soul := by
  have source := fromTruth soul existsAsSoul
  have distinct : soul ≠ truth := fun same => infallible (same ▸ fallible)
  exact ⟨⟨source.trans identification, distinct⟩, fun same => distinct (same.symm.trans source)⟩

/-- I.46. Ambrosiaster contrasts confessing Jesus as Lord with the conferral of divine names on idols through human flattery. The formula of address alone cannot transfer the truth of one predication to the other. SCTA pll1d46c7-d1e3588. -/
theorem calling_christ_lord_and_giving_an_idol_a_divine_name_share_a_form_of_address_but_differ_in_truth {Utterance : Type}
    (confession acclaim : Utterance)
    (assignsDivineTitle corresponds trueSaying fromSpirit : Utterance → Prop)
    (address : assignsDivineTitle confession ∧ assignsDivineTitle acclaim)
    (objects : corresponds confession ∧ ¬ corresponds acclaim)
    (veracity : ∀ u, assignsDivineTitle u → (trueSaying u ↔ corresponds u))
    (maxim : ∀ u, trueSaying u → fromSpirit u) :
    (fromSpirit confession ∧ ¬ trueSaying acclaim) ∧ confession ≠ acclaim ∧ ¬ (∀ u, assignsDivineTitle u → trueSaying u) := by
  have accurate := (veracity confession address.1).2 objects.1
  have falseTitle : ¬ trueSaying acclaim := fun h => objects.2 ((veracity acclaim address.2).1 h)
  exact ⟨⟨maxim confession accurate, falseTitle⟩, (fun same => falseTitle (same ▸ accurate)), fun all => falseTitle (all acclaim address.2)⟩

/-- I.46. Lombard joins the earlier argument from defection to his distinction of the truth of the assertion from its object. The argument yields a counterexample with its causal exclusion proved rather than stipulated. SCTA pll1d46c7-d1e3588. -/
theorem the_report_of_a_moral_defect_can_derive_its_truth_from_god_while_its_object_is_excluded_from_creative_authorship {Aspect Assertion : Type}
    (creature defect : Aspect)
    (report : Assertion)
    (madeByGod positive lacksGood : Aspect → Prop)
    (describes : Assertion → Aspect → Prop)
    (trueSaying truthFromGod : Assertion → Prop)
    (creation : madeByGod creature)
    (being : ∀ x, madeByGod x → positive x)
    (lack : lacksGood defect)
    (privation : ∀ x, lacksGood x → ¬ positive x)
    (reference : describes report defect)
    (accuracy : trueSaying report)
    (illumination : ∀ s, trueSaying s → truthFromGod s) :
    (truthFromGod report ∧ ¬ madeByGod defect) ∧ ¬ (∀ s x, truthFromGod s → describes s x → madeByGod x) := by
  have causal := a_defection_due_to_lack_is_not_a_positive_nature_produced_by_the_creator creature defect madeByGod positive lacksGood creation being lack privation
  have semantic := truth_about_a_fault_and_authorship_of_the_fault_have_distinct_objects report defect describes trueSaying truthFromGod madeByGod reference accuracy illumination causal.2
  exact ⟨⟨semantic.1, causal.2⟩, semantic.2⟩

/-- I.46. Lombard adopts the second school after testing the authorship objection. Its two conclusions follow separately from the defect and the occurrence of the permitted act. SCTA pll1d46c7-d1e3633. -/
theorem an_actual_defect_of_will_excludes_both_effective_volitions_without_excluding_permission {Aspect : Type}
    (creature defect : Aspect)
    (occurs willsOccurrence willsAbsence authors permits positive lacksDueGood : Aspect → Prop)
    (actual : occurs defect)
    (created : authors creature)
    (positiveEffect : ∀ x, authors x → positive x)
    (lack : lacksDueGood defect)
    (privation : ∀ x, lacksDueGood x → ¬ positive x)
    (production : ∀ x, willsOccurrence x → authors x)
    (prevention : ∀ x, willsAbsence x → ¬ occurs x)
    (leave : permits defect) :
    (permits defect ∧ occurs defect) ∧ ¬ (willsOccurrence defect ∨ willsAbsence defect) := by
  have excluded := a_defection_due_to_lack_is_not_a_positive_nature_produced_by_the_creator creature defect authors positive lacksDueGood created positiveEffect lack privation
  exact the_counterposition_rejects_exhaustivity_without_leaving_either_of_the_positive_volitions_frustrated defect occurs willsOccurrence willsAbsence authors permits actual excluded.2 production prevention leave

/-- I.45. One essential act and the passing object. SCTA pll1d45c3-d1e3512. -/
theorem the_essential_act_of_willing_remains_the_same_while_the_created_object_can_cease_to_be_present {Thing Time : Type}
    (god effect : Thing)
    (first later : Time)
    (act : Time → Thing)
    (present : Thing → Time → Prop)
    (created willed known : Thing → Prop)
    (intended : willed effect)
    (made : created effect)
    (uncreated : ¬ created god)
    (stable : ∀ t, act t = god)
    (begun : present effect first)
    (passed : ¬ present effect later)
    (knowledge : ∀ x, known x) :
    (known effect ∧ willed effect ∧ effect ≠ god) ∧ act first = act later ∧ first ≠ later := by
  have other := a_work_can_be_willed_without_being_identical_to_the_will_that_wills_it god effect willed created intended made uncreated
  exact ⟨⟨knowledge effect,other⟩,(stable first).trans (stable later).symm,fun eq => passed (eq ▸ begun)⟩

/-- I.45. The suppressed premise in the question about a cause. SCTA pll1d45c4-d1e3512. -/
theorem augustines_universal_claim_about_causes_uses_the_further_premise_that_every_cause_in_question_is_efficient {Being : Type}
    (will endObject workObject : Being)
    (candidate efficient greater reasonFor : Being → Being → Prop)
    (priority : ∀ x y, efficient x y → greater x y)
    (supreme : ∀ x, ¬ greater x will)
    (scope : ∀ x, candidate x will → efficient x will)
    (ordering : reasonFor endObject workObject) :
    (¬ (∃ x, efficient x will) ∧ ¬ (∃ x, candidate x will)) ∧ reasonFor endObject workObject ∧ ¬ efficient endObject will := by
  have first := a_supreme_will_has_no_prior_efficient_cause_under_the_priority_principle will efficient greater priority supreme
  exact ⟨⟨first,fun ⟨x,h⟩ => first ⟨x,scope x h⟩⟩,ordering,fun h => first ⟨endObject,h⟩⟩

/-- I.45. Two questions about the beginning of creation. SCTA pll1d45c4-d1e3532. -/
theorem an_interval_of_waiting_before_the_first_time_and_an_efficient_cause_before_the_highest_will_are_excluded_on_different_grounds {Time Being : Type}
    (beginning : Time)
    (will world : Being)
    (prior waitsBefore : Time → Time → Prop)
    (causes greater : Being → Being → Prop)
    (first : ∀ t, ¬ prior t beginning)
    (delay : ∀ t, waitsBefore t beginning → prior t beginning)
    (made : causes will world)
    (priority : ∀ x y, causes x y → greater x y)
    (supreme : ∀ x, ¬ greater x will) :
    (¬ (∃ t, waitsBefore t beginning)) ∧ (causes will world ∧ ¬ (∃ x, causes x will)) := by
  have noCause := a_supreme_will_has_no_prior_efficient_cause_under_the_priority_principle will causes greater priority supreme
  exact ⟨fun ⟨t,h⟩ => first t (delay t h),made,noCause⟩

/-- I.45. The two physicians and the act of mercy. SCTA pll1d45c4-d1e3558. -/
theorem the_work_of_mercy_and_the_true_medical_diagnosis_explain_one_illness_at_different_stages_of_the_causal_order {Being : Type}
    (will labor dryness moisture illness : Being)
    (direct explains : Being → Being → Prop)
    (workOfMercy : direct will labor)
    (exertion : direct labor dryness)
    (diagnosis : direct dryness illness)
    (mistaken : ¬ direct moisture illness)
    (oneStep : ∀ x y, direct x y → explains x y)
    (chain : ∀ x y z, explains x y → explains y z → explains x z) :
    (explains labor illness ∧ explains will illness) ∧ (direct dryness illness ∧ ¬ direct moisture illness) ∧ dryness ≠ moisture := by
  have med := oneStep dryness illness diagnosis
  have human := chain labor dryness illness (oneStep labor dryness exertion) med
  exact ⟨⟨human,chain will labor illness (oneStep will labor workOfMercy) human⟩,⟨diagnosis,mistaken⟩,fun eq => mistaken (eq ▸ diagnosis)⟩

/-- I.45. What the two lists of five count. SCTA pll1d45c6-d1e3509. -/
theorem hughs_five_items_include_good_pleasure_while_lombards_five_signs_include_counsel {Item : Type}
    (pleasure counsel : Item)
    (isShared inHugh lombardSign eternal : Item → Prop)
    (signifies : Item → Item → Prop)
    (hughList : ∀ x, inHugh x ↔ x = pleasure ∨ isShared x)
    (masterList : ∀ x, lombardSign x ↔ x = counsel ∨ isShared x)
    (proper : ¬ isShared pleasure)
    (additional : ¬ isShared counsel)
    (points : signifies counsel pleasure)
    (temporal : ¬ eternal counsel)
    (lasting : eternal pleasure) :
    (inHugh pleasure ∧ ¬ lombardSign pleasure) ∧ (lombardSign counsel ∧ ¬ inHugh counsel) ∧ (∀ x, isShared x → inHugh x ∧ lombardSign x) := by
  have other := (a_temporal_sign_of_the_will_and_the_eternal_good_pleasure_are_distinct counsel pleasure eternal signifies points temporal lasting).2
  exact ⟨⟨(hughList pleasure).2 (Or.inl rfl),fun h => ((masterList pleasure).1 h).elim (Ne.symm other) proper⟩,⟨(masterList counsel).2 (Or.inl rfl),fun h => ((hughList counsel).1 h).elim other additional⟩,fun x hx => ⟨(hughList x).2 (Or.inr hx),(masterList x).2 (Or.inr hx)⟩⟩

/-- I.45. Two consequences of disobedience in the Psalter. SCTA pll1d45c6-d1e3521. -/
theorem the_two_cases_of_repentance_and_persistence_after_disobedience_explain_the_masters_psalm_reading {Person : Type}
    (penitent persistent : Person)
    (broke repents receivesMercy judged covered : Person → Prop)
    (breach : broke penitent ∧ broke persistent)
    (responses : repents penitent ∧ ¬ repents persistent)
    (mercy : ∀ p, broke p → repents p → receivesMercy p)
    (justResponse : ∀ p, broke p → ¬ repents p → judged p)
    (provision : ∀ p, receivesMercy p ∨ judged p → covered p) :
    (receivesMercy penitent ∧ judged persistent) ∧ (covered penitent ∧ covered persistent) ∧ ¬ (∀ p, broke p → ¬ covered p) := by
  have pity := mercy penitent breach.1 responses.1
  have just := justResponse persistent breach.2 responses.2
  have included := provision penitent (Or.inl pity)
  exact ⟨⟨pity,just⟩,⟨included,provision persistent (Or.inr just)⟩,fun all => all penitent breach.1 included⟩

/-- I.45. Why mercies and justices can both be sung in the plural. SCTA pll1d45c6-d1e3545. -/
theorem the_two_plural_names_for_mercy_and_justice_can_refer_to_distinct_effects_of_one_essence {Effect Origin : Type}
    (pardon sentence : Effect)
    (mercy justice essence : Origin)
    (fromOrigin : Effect → Origin → Prop)
    (merciful : fromOrigin pardon mercy)
    (just : fromOrigin sentence justice)
    (first : mercy = essence)
    (second : justice = essence)
    (distinct : pardon ≠ sentence) :
    (mercy = justice ∧ fromOrigin pardon essence ∧ fromOrigin sentence essence) ∧ ¬ (∀ x y, fromOrigin x essence → fromOrigin y essence → x = y) := by
  have m : fromOrigin pardon essence := first ▸ merciful
  have j : fromOrigin sentence essence := second ▸ just
  exact ⟨⟨first.trans second.symm,m,j⟩,fun all => distinct (all pardon sentence m j)⟩

/-- I.45. The goodness of permitting and the evil permitted. SCTA pll1d45c7-d1e3520. -/
theorem willingly_permitting_an_evil_act_under_a_just_judgment_does_not_make_the_permitted_act_a_good_deed {Act : Type}
    (permission deed : Act)
    (permits : Act → Act → Prop)
    (willing just good bad performed : Act → Prop)
    (allows : permits permission deed)
    (choice : willing permission)
    (justResponse : just permission)
    (justiceGood : ∀ x, just x → good x)
    (fault : bad deed)
    (incompatible : ∀ x, bad x → ¬ good x)
    (authorship : ∀ x, performed x → good x) :
    (willing permission ∧ good permission) ∧ (¬ good deed ∧ ¬ performed deed) ∧ permission ≠ deed ∧ ¬ (∀ x y, willing x → permits x y → good y) := by
  have g := justiceGood permission justResponse
  have e := incompatible deed fault
  exact ⟨⟨choice,g⟩,⟨e,fun h => e (authorship deed h)⟩,fun eq => e (eq ▸ g),fun all => e (all permission deed choice allows)⟩

/-- I.45. The healer’s example and the recipient’s public report. SCTA pll1d45c7-d1e3509. -/
theorem public_knowledge_of_the_healing_can_benefit_others_while_the_healer_declines_to_seek_praise_for_himself {Person : Type}
    (healer recipient : Person)
    (reported soughtPraise benefitToHearers revealed : Person → Prop)
    (speech : reported recipient)
    (publicity : reported recipient → revealed healer)
    (instruction : ¬ soughtPraise healer)
    (benefit : revealed healer → benefitToHearers healer) :
    (reported recipient ∧ revealed healer ∧ benefitToHearers healer) ∧ ¬ (∀ p, revealed p → soughtPraise p) := by
  have known := publicity speech
  exact ⟨⟨speech,known,benefit known⟩,fun all => instruction (all healer known)⟩

/-- I.45. The two directions of efficacy and an unfulfilled counsel. SCTA pll1d45c7-d1e3561. -/
theorem failure_to_follow_a_counsel_is_compatible_with_the_efficacy_of_both_positive_and_negative_good_pleasure {Act : Type}
    (advice offense : Act)
    (counseled prohibited occurs willed excluded : Act → Prop)
    (recommendation : counseled advice)
    (omission : ¬ occurs advice)
    (ban : prohibited offense)
    (commission : occurs offense)
    (positive : ∀ x, willed x → occurs x)
    (negative : ∀ x, excluded x → ¬ occurs x) :
    (counseled advice ∧ ¬ willed advice) ∧ (prohibited offense ∧ ¬ excluded offense) ∧ ¬ (∀ x, counseled x → willed x) ∧ ¬ (∀ x, prohibited x → excluded x) := by
  have missed : ¬ willed advice := fun h => omission (positive advice h)
  have allowed : ¬ excluded offense := fun h => negative offense h commission
  exact ⟨⟨recommendation,missed⟩,⟨ban,allowed⟩,fun all => missed (all advice recommendation),fun all => allowed (all offense ban)⟩

/-- I.45. Discerning good pleasure in the gloss on Romans. SCTA pll1d45c5-d1e3514. -/
theorem the_gloss_on_romans_distinguishes_recognizing_the_good_will_from_imputing_to_it_the_bad_action_it_foreknows {Event : Type}
    (deed : Event)
    (occurs good approved excluded foreknown : Event → Prop)
    (actual : occurs deed)
    (fault : ¬ good deed)
    (goodness : ∀ x, approved x → good x)
    (efficacy : ∀ x, excluded x → ¬ occurs x)
    (sight : ∀ x, occurs x → foreknown x) :
    (foreknown deed ∧ ¬ approved deed ∧ ¬ excluded deed) ∧ ¬ (∀ x, foreknown x → approved x ∨ excluded x) := by
  have noApproval : ¬ approved deed := fun h => fault (goodness deed h)
  have noDecree : ¬ excluded deed := fun h => efficacy deed h actual
  have known := sight deed actual
  exact ⟨⟨known,noApproval,noDecree⟩,fun all => (all deed known).elim noApproval noDecree⟩

/-- I.45. What it means to pray for the will to be done. SCTA pll1d45c6-d1e3593. -/
theorem the_prayer_for_an_enemys_conversion_and_the_prayer_for_just_judgment_have_different_conditions_of_fulfillment {Person : Type}
    (enemy : Person)
    (obeys converted punished judicialOrder : Person → Prop)
    (refusal : ¬ obeys enemy)
    (conversion : ∀ p, converted p → obeys p)
    (verdict : ∀ p, ¬ obeys p → punished p)
    (justOrder : ∀ p, punished p → judicialOrder p) :
    (¬ converted enemy ∧ punished enemy ∧ judicialOrder enemy) ∧ ¬ (∀ p, judicialOrder p → obeys p) := by
  have penalty := verdict enemy refusal
  have ruled := justOrder enemy penalty
  exact ⟨⟨fun h => refusal (conversion enemy h),penalty,ruled⟩,fun all => refusal (all enemy ruled)⟩

/-- I.46. All persons and all kinds of persons. SCTA pll1d46c2-d1e3597. -/
theorem representation_of_each_class_among_the_saved_does_not_entail_the_salvation_of_each_person_in_those_classes {Person Kind : Type}
    (lost : Person)
    (kind : Person → Kind)
    (willed saved : Person → Prop)
    (coverage : ∀ k, ∃ p, kind p = k ∧ saved p)
    (loss : ¬ saved lost)
    (sourceOf : ∀ p, saved p → willed p)
    (effective : ∀ p, willed p → saved p) :
    (∃ p, kind p = kind lost ∧ saved p ∧ p ≠ lost) ∧ (∀ p, saved p → willed p) ∧ ¬ (∀ p, willed p) := by
  obtain ⟨p,hk,hs⟩ := coverage (kind lost)
  have apart : p ≠ lost := fun eq => loss (eq ▸ hs)
  have limited := every_salvation_requires_the_divine_will_without_every_person_being_saved lost saved willed sourceOf effective loss
  exact ⟨⟨p,hk,hs,apart⟩,limited⟩

/-- I.46. The comparison with light and Paul’s injunction to pray. SCTA pll1d46c2-d1e3597. -/
theorem prayer_for_a_persons_salvation_and_the_exclusive_source_of_illumination_do_not_assert_that_every_person_receives_the_effect {Person : Type}
    (dark petitioner : Person)
    (illuminated fromWord prayedFor willed saved : Person → Prop)
    (unlit : ¬ illuminated dark)
    (light : ∀ p, illuminated p → fromWord p)
    (prayer : prayedFor petitioner)
    (effective : ∀ p, willed p → saved p) :
    (∀ p, illuminated p → fromWord p) ∧ ¬ (∀ p, illuminated p) ∧ (prayedFor petitioner ∧ (willed petitioner → saved petitioner)) := by
  exact ⟨light,fun all => unlit (all dark),prayer,effective petitioner⟩

/-- I.46. The first school’s appeal to the good of the whole. SCTA pll1d46c3-d1e3570. -/
theorem the_good_of_an_order_permitting_an_evil_does_not_transfer_to_the_bad_deed_considered_in_itself {Object : Type}
    (whole deed : Object)
    (occurs good willed :  Object → Prop)
    (orderGood : good whole)
    (realized : occurs whole)
    (faulty : ¬ good deed)
    (approve : ∀ x, occurs x → good x → willed x)
    (quality : ∀ x, willed x → good x) :
    (willed whole ∧ ¬ willed deed) ∧ whole ≠ deed ∧ ¬ (∀ x y, willed x → occurs x → willed y) := by
  have total := approve whole realized orderGood
  have faultExcluded : ¬ willed deed := fun h => faulty (quality deed h)
  exact ⟨⟨total,faultExcluded⟩,fun eq => faulty (eq ▸ orderGood),fun all => faultExcluded (all whole deed total realized)⟩

/-- I.46. What the word nothing does in John 1:3. SCTA pll1d46c3-d1e3584. -/
theorem treating_nothing_as_the_name_of_a_second_created_substance_misreads_the_negative_clause_in_john {Aspect : Type}
    (nature sin : Aspect)
    (made positive lacksDue : Aspect → Prop)
    (created : made nature)
    (proper : ∀ x, made x → positive x)
    (universal : ∀ x, positive x → made x)
    (faulty : lacksDue sin)
    (privation : ∀ x, lacksDue x → ¬ positive x) :
    (nature ≠ sin ∧ ¬ made sin) ∧ ¬ positive sin ∧ ¬ (∃ x, positive x ∧ ¬ made x) := by
  have distinct := a_defection_due_to_lack_is_not_a_positive_nature_produced_by_the_creator nature sin made positive lacksDue created proper faulty privation
  exact ⟨distinct,privation sin faulty,fun ⟨x,h,negative⟩ => negative (universal x h)⟩

/-- I.46. One sermon and its two hearers. SCTA pll1d46c5-d1e3513. -/
theorem the_two_hearers_of_one_sincere_preacher_separate_goodness_for_the_preacher_from_goodness_for_the_hearer {Act Person : Type}
    (alms sermon : Act)
    (believer refuser : Person)
    (helps rightIntention goodForAgent : Act → Prop)
    (faith benefits : Person → Prop)
    (relief : helps alms)
    (badMotive : ¬ rightIntention alms)
    (criterion : ∀ x, goodForAgent x → rightIntention x)
    (sincere : goodForAgent sermon)
    (hearing : faith believer ∧ ¬ faith refuser)
    (fruit : ∀ p, benefits p ↔ faith p) :
    (∃ x, helps x ∧ ¬ goodForAgent x) ∧ (goodForAgent sermon ∧ benefits believer ∧ ¬ benefits refuser) ∧ believer ≠ refuser := by
  have gift := a_gift_can_benefit_the_needy_recipient_without_making_the_givers_intention_good alms helps rightIntention goodForAgent relief badMotive criterion
  exact ⟨gift,⟨sincere,(fruit believer).2 hearing.1,fun h => hearing.2 ((fruit refuser).1 h)⟩,fun eq => hearing.2 (eq ▸ hearing.1)⟩

/-- I.46. Peter’s fall and his subsequent return. SCTA pll1d46c6-d1e3522. -/
theorem a_sin_may_harm_its_author_while_a_later_return_to_humility_is_good_for_that_same_person {Act Fruit : Type}
    (fall : Act)
    (learning : Fruit)
    (occasions : Act → Fruit → Prop)
    (forAgent isGood : Fruit → Prop)
    (goodInItself harms : Act → Prop)
    (earlier : harms fall)
    (evil : ¬ goodInItself fall)
    (returning : occasions fall learning)
    (humility : forAgent learning)
    (goodFruit : ∀ x, forAgent x → isGood x) :
    (harms fall ∧ ¬ goodInItself fall) ∧ (∃ x, occasions fall x ∧ isGood x) ∧ ¬ (∀ x, (∃ y, occasions x y ∧ isGood y) → goodInItself x) := by
  have h := a_benefit_from_an_evil_does_not_make_the_fault_good_in_itself fall learning occasions isGood goodInItself returning (goodFruit learning humility) evil
  exact ⟨⟨earlier,h.2⟩,h.1,fun all => h.2 (all fall h.1)⟩

/-- I.46. Correction, testing and the desire for beatitude. SCTA pll1d46c6-d1e3545. -/
theorem the_three_uses_of_a_suffering_do_not_require_that_the_sufferer_still_owes_what_has_been_forgiven {Person : Type}
    (patient : Person)
    (forgiven guilty suffers corrects exercises reveals desires helps : Person → Prop)
    (remitted : forgiven patient)
    (noGuilt : ∀ p, forgiven p → ¬ guilty p)
    (trial : suffers patient)
    (uses : corrects patient ∨ exercises patient ∨ reveals patient)
    (first : ∀ p, corrects p → helps p)
    (second : ∀ p, exercises p → helps p)
    (third : ∀ p, reveals p → desires p)
    (endGood : ∀ p, desires p → helps p) :
    (suffers patient ∧ helps patient ∧ ¬ guilty patient) ∧ ¬ (∀ p, suffers p → guilty p) := by
  have profit : helps patient := uses.elim (first patient) (fun h => h.elim (second patient) (fun r => endGood patient (third patient r)))
  have exempt := noGuilt patient remitted
  exact ⟨⟨trial,profit,exempt⟩,fun all => exempt (all patient trial)⟩

/-- I.46. A good made more conspicuous by a contrast. SCTA pll1d46c5-d1e3534. -/
theorem the_contrast_that_makes_a_good_more_appreciated_does_not_give_positive_moral_goodness_to_the_fault {Object : Type}
    (goodThing fault : Object)
    (goodInItself praisedMore :  Object → Prop)
    (inContrast : Object → Object → Prop)
    (positive : goodInItself goodThing)
    (defect : ¬ goodInItself fault)
    (paired : inContrast fault goodThing)
    (attention : ∀ x y, inContrast x y → goodInItself y → praisedMore y) :
    (praisedMore goodThing ∧ goodThing ≠ fault) ∧ ¬ (∀ x y, inContrast x y → praisedMore y → goodInItself x) := by
  have praise := attention fault goodThing paired positive
  exact ⟨⟨praise,fun eq => defect (eq ▸ positive)⟩,fun all => defect (all fault goodThing paired praise)⟩

/-- I.46. Judas, his deed and its beneficiaries. SCTA pll1d46c4-d1e3586. -/
theorem receiving_a_good_from_the_betrayal_does_not_make_the_betrayer_the_author_of_the_good_as_such {Act Fruit : Type}
    (betrayal : Act)
    (salvation : Fruit)
    (occasions : Act → Fruit → Prop)
    (goodFruit intended procuredAsEnd : Fruit → Prop)
    (goodInItself : Act → Prop)
    (occasion : occasions betrayal salvation)
    (benefit : goodFruit salvation)
    (evil : ¬ goodInItself betrayal)
    (intention : ¬ intended salvation)
    (endTest : ∀ y, procuredAsEnd y → intended y) :
    ((∃ y, occasions betrayal y ∧ goodFruit y) ∧ ¬ goodInItself betrayal) ∧ ¬ procuredAsEnd salvation := by
  have fruit := a_benefit_from_an_evil_does_not_make_the_fault_good_in_itself betrayal salvation occasions goodFruit goodInItself occasion benefit evil
  exact ⟨fruit,fun h => intention (endTest salvation h)⟩

/-- I.46. A positive will to permit and the two unfulfilled signs. SCTA pll1d46c3-d1e3605. -/
theorem the_will_to_permit_a_deed_differs_from_both_determining_its_occurrence_and_ordering_its_prevention {Act : Type}
    (advice fault : Act)
    (counseled prohibited occurs willsOccurrence willsAbsence authors permitted : Act → Prop)
    (recommendation : counseled advice)
    (omission : ¬ occurs advice)
    (ban : prohibited fault)
    (actual : occurs fault)
    (positive : ∀ x, willsOccurrence x → occurs x)
    (negative : ∀ x, willsAbsence x → ¬ occurs x)
    (authorship : ∀ x, willsOccurrence x → authors x)
    (noAuthor : ¬ authors fault)
    (leave : permitted fault) :
    (permitted fault ∧ ¬ willsOccurrence fault ∧ ¬ willsAbsence fault) ∧ ¬ (∀ x, prohibited x → willsAbsence x) ∧ ¬ (∀ x, counseled x → willsOccurrence x) := by
  have signs := failure_to_follow_a_counsel_is_compatible_with_the_efficacy_of_both_positive_and_negative_good_pleasure advice fault counseled prohibited occurs willsOccurrence willsAbsence recommendation omission ban actual positive negative
  exact ⟨⟨leave,fun h => noAuthor (authorship fault h),signs.2.1.2⟩,signs.2.2.2,signs.2.2.1⟩

/-- I.46. The argument from permission to goodness. SCTA pll1d46c3-d1e3550. -/
theorem the_first_schools_inference_from_divine_permission_uses_the_goodness_of_the_order_as_its_middle_term {Subject : Type}
    (orderAsWhole badDeed : Subject)
    (allowed present good willed : Subject → Prop)
    (permission : allowed badDeed)
    (test : ¬ good orderAsWhole → ¬ allowed badDeed)
    (existsNow : present orderAsWhole)
    (willsGood : ∀ x, good x → present x → willed x)
    (intrinsic : ¬ good badDeed) :
    (good orderAsWhole ∧ willed orderAsWhole) ∧ ¬ good badDeed ∧ orderAsWhole ≠ badDeed := by
  have fit : good orderAsWhole := Classical.byContradiction (fun absent => test absent permission)
  exact ⟨⟨fit,willsGood orderAsWhole fit existsNow⟩,intrinsic,fun eq => intrinsic (eq ▸ fit)⟩

/-- I.46. To convert a will when and where one wills. SCTA pll1d46c2-d1e3573. -/
theorem the_power_to_convert_a_bad_will_at_a_chosen_time_does_not_assert_conversion_at_every_time {Person Time : Type}
    (person : Person)
    (early late : Time)
    (opposed intends canConvert converted : Person → Time → Prop)
    (before : opposed person early ∧ ¬ converted person early)
    (later : intends person late)
    (power : ∀ p t, intends p t → canConvert p t)
    (effective : ∀ p t, intends p t → converted p t) :
    (opposed person early ∧ ¬ intends person early) ∧ (canConvert person late ∧ converted person late) ∧ early ≠ late := by
  have actual := effective person late later
  exact ⟨⟨before.1,fun h => before.2 (effective person early h)⟩,⟨power person late later,actual⟩,fun eq => before.2 (eq.symm ▸ actual)⟩

/-- I.46. The qualification about an unrepentant agent. SCTA pll1d46c5-d1e3530. -/
theorem the_warning_of_condemnation_if_the_doer_does_not_repent_cannot_be_reversed_to_exclude_every_later_return {Person : Type}
    (stubborn returning : Person)
    (sinned repents harmed condemned pardoned : Person → Prop)
    (acts : sinned stubborn ∧ sinned returning)
    (difference : ¬ repents stubborn ∧ repents returning)
    (cost : ∀ p, sinned p → harmed p)
    (warning : ∀ p, sinned p → ¬ repents p → condemned p)
    (mercy : ∀ p, sinned p → repents p → pardoned p)
    (release : ∀ p, pardoned p → ¬ condemned p) :
    (harmed stubborn ∧ condemned stubborn) ∧ (harmed returning ∧ ¬ condemned returning) ∧ ¬ (∀ p, harmed p → condemned p) := by
  have forgiven := release returning (mercy returning acts.2 difference.2)
  have injury := cost returning acts.2
  exact ⟨⟨cost stubborn acts.1,warning stubborn acts.1 difference.1⟩,⟨injury,forgiven⟩,fun all => forgiven (all returning injury)⟩

/-- I.46. The commentary cited as Jerome on Judas. SCTA pll1d46c4-d1e3586. -/
theorem the_failure_of_the_betrayer_to_profit_does_not_by_itself_establish_the_masters_further_claim_about_the_good_received_by_others {Person : Type}
    (betrayer beneficiary : Person)
    (receives alternative : Person → Prop)
    (noProfit : ¬ receives betrayer)
    (benefit : receives beneficiary)
    (emptyCase : ∀ p, ¬ alternative p) :
    (¬ receives betrayer ∧ ¬ alternative betrayer) ∧ ((∃ p, receives p) ∧ ¬ (∃ p, alternative p)) ∧ betrayer ≠ beneficiary := by
  exact ⟨⟨noProfit,emptyCase betrayer⟩,⟨⟨beneficiary,benefit⟩,fun ⟨p,h⟩ => emptyCase p h⟩,fun eq => noProfit (eq.symm ▸ benefit)⟩

end Lombard
