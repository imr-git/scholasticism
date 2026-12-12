import Scholasticism.Lombard.PrideAndInitialKnowledgeArguments
namespace Lombard

/-- II.24.1 §§2–7 invokes II.5 c.5. SCTA pl-l2d24c1-d1e111, pl-l2d24c1-d1e121, pl-l2d24c1-d1e126, pl-l2d24c1-d1e129, pl-l2d24c1-d1e132, pl-l2d24c1-d1e142, pl-l2d24c1-d1e145. Initial aid to stand differs from further grace to advance. -/
theorem original_aid_allows_resistance_without_meriting_further_grace {Stage : Type}
    (initial : Stage)
    (stands advance further merits resists : Stage → Prop)
    (creation : stands initial)
    (beforeFurther : ¬ further initial)
    (aid : ∀ s, advance s → further s)
    (merit : ∀ s, merits s → advance s)
    (upright : ∀ s, stands s → resists s) :
    resists initial ∧ ¬ merits initial := by
  obtain ⟨standing, _, noMerit⟩ := standing_and_meritorious_advance_have_different_conditions initial stands advance further merits creation beforeFurther aid merit
  exact ⟨upright initial standing, noMerit⟩

/-- II.24.1 §§6–8. SCTA pl-l2d24c1-d1e142, pl-l2d24c1-d1e145. In the original case mere resistance without an internal contrary inclination need not merit. -/
theorem avoiding_punishment_by_resistance_does_not_always_merit_a_reward {Case : Type}
    (innocent : Case)
    (resists inclined rewarded escapesPenalty : Case → Prop)
    (absence : ¬ inclined innocent)
    (resistance : resists innocent)
    (reward : ∀ c, rewarded c → inclined c)
    (avoidance : ∀ c, resists c → escapesPenalty c) :
    escapesPenalty innocent ∧ ¬ (∀ c, resists c → rewarded c) := by
  exact ⟨avoidance innocent resistance, fun all => absence (reward innocent (all innocent resistance))⟩

/-- II.24.5 §§1–5, 7–8. SCTA pl-l2d24c5-d1e108, pl-l2d24c7-d1e105, pl-l2d24c8-d1e105, pl-l2d24c8-d1e108, pl-l2d24c8-d1e113. Distinguish the offices by what they attend to while preserving their single bearer. -/
theorem distinct_offices_of_one_reason_do_not_require_two_rational_souls {Office Mind : Type}
    (higher lower : Office)
    (bearer : Office → Mind)
    (attendsEternal : Office → Prop)
    (oneMind : bearer higher = bearer lower)
    (contemplation : attendsEternal higher)
    (temporal : ¬ attendsEternal lower) :
    higher ≠ lower ∧ bearer higher = bearer lower := by
  exact ⟨fun h => temporal (h ▸ contemplation), oneMind⟩

/-- II.24.9–12, especially 12 §1. SCTA pl-l2d24c9-d1e111, pl-l2d24c10-d1e105, pl-l2d24c11-d1e105, pl-l2d24c12-d1e105, pl-l2d24c12-d1e108, pl-l2d24c12-d1e113, pl-l2d24c12-d1e122. The moral assessment of prolonged delight can precede and differ from a plan to execute. -/
theorem prolonged_delight_can_be_grave_without_a_plan_for_external_execution {Act : Type}
    (indulgence : Act)
    (lingers plan grave : Act → Prop)
    (prolonged : lingers indulgence)
    (noPlan : ¬ plan indulgence)
    (rule : ∀ a, lingers a → grave a) :
    grave indulgence ∧ ¬ (∀ a, grave a → plan a) := by
  have guilt := rule indulgence prolonged
  exact ⟨guilt, fun all => noPlan (all indulgence guilt)⟩

/-- II.25.1 §§2–3. SCTA pl-l2d25c1-d1e108, pl-l2d25c1-d1e111. If a future outcome is invariant under all dispositions, choice cannot determine whether it happens. -/
theorem a_future_event_unaffected_by_choice_is_outside_the_choosers_control {Choice Event : Type}
    (event : Event)
    (results : Choice → Event → Prop)
    (controls : Event → Prop)
    (depends : ∀ e, controls e → ∃ x y, results x e ∧ ¬ results y e)
    (invariant : ∀ x y, results x event → results y event) :
    ¬ controls event := by
  intro control
  obtain ⟨x, y, first, other⟩ := depends event control
  exact other (invariant x y first)

/-- II.25.1 §§4–5, 2–4. SCTA pl-l2d25c1-d1e116, pl-l2d25c1-d1e120, pl-l2d25c2-d1e108, pl-l2d25c3-d1e108, pl-l2d25c3-d1e111, pl-l2d25c4-d1e108, pl-l2d25c4-d1e111. Confirmed volition supplies the case against requiring the power of sin in every free choice. -/
theorem confirmed_inability_to_sin_does_not_eliminate_spontaneous_rational_choice {Being : Type}
    (saint : Being)
    (spontaneous rational confirmed free canSin : Being → Prop)
    (will : spontaneous saint)
    (discernment : rational saint)
    (glory : confirmed saint)
    (choice : ∀ x, spontaneous x → rational x → free x)
    (secure : ∀ x, confirmed x → ¬ canSin x) :
    free saint ∧ ¬ (∀ x, free x → canSin x) := by
  have liberty := choice saint will discernment
  exact ⟨liberty, fun all => secure saint glory (all saint liberty)⟩

/-- II.25.5–7, especially c.6. SCTA pl-l2d25c5-d1e108, pl-l2d25c6-d1e108, pl-l2d25c6-d1e111, pl-l2d25c6-d1e117, pl-l2d25c6-d1e124. A possible falling course separates restoration from final confirmation. -/
theorem restored_choice_can_resist_while_confirmation_excludes_the_victory_of_sin {Course : Type}
    (restored confirmed sins : Course → Prop)
    (resistance : ∃ c, restored c ∧ ¬ sins c)
    (weakness : ∃ c, restored c ∧ sins c)
    (victory : ∀ c, confirmed c → ¬ sins c) :
    (∃ c, restored c ∧ ¬ sins c) ∧ (∃ c, restored c ∧ ¬ confirmed c) := by
  obtain ⟨c, condition, fault⟩ := weakness
  exact ⟨resistance, c, condition, fun h => victory c h fault⟩

/-- II.25.8 §§6–11 and 9. SCTA pl-l2d25c8-d1e157, pl-l2d25c8-d1e162, pl-l2d25c8-d1e165, pl-l2d25c8-d1e168, pl-l2d25c8-d1e171, pl-l2d25c8-d1e178, pl-l2d25c8-d1e181, pl-l2d25c8-d1e186, pl-l2d25c9-d1e108. The same faculty receives different descriptions under corruption and healing. -/
theorem restoration_can_change_the_wills_power_for_good_while_preserving_the_same_faculty {State Faculty : Type}
    (bound healed : State)
    (faculty : State → Faculty)
    (effectiveForGood : State → Prop)
    (same : faculty bound = faculty healed)
    (bondage : ¬ effectiveForGood bound)
    (repair : effectiveForGood healed) :
    bound ≠ healed ∧ ¬ (∀ x y, faculty x = faculty y → (effectiveForGood x ↔ effectiveForGood y)) := by
  exact ⟨fun identity => bondage (identity ▸ repair), fun uniform => bondage ((uniform bound healed same).2 repair)⟩

/-- II.24, pl-l2d24c1-d1e139. An initially right will is consistent with its later voluntary departure. -/
theorem initial_rectitude_of_the_will_does_not_require_perseverance_through_every_stage {Time : Type}
    (first fall : Time)
    (willsToStand : Time → Prop)
    (upright : willsToStand first)
    (declined : ¬ willsToStand fall) :
    first ≠ fall ∧ (∃ t, willsToStand t) ∧ ¬ (∀ t, willsToStand t) := by
  exact ⟨fun h => declined (h ▸ upright), ⟨first, upright⟩, fun persisting => declined (persisting fall)⟩

/-- II.24 c.12 §§5–6. Augustine distinguishes suggestion, roused delight, consent, and the outward deed. SCTA pl-l2d24c12-d1e125. -/
theorem an_inward_suggestion_can_be_resisted_and_consent_can_be_imputed_before_execution {Episode : Type}
    (resisted assented : Episode)
    (suggested moved reasonAgrees deed imputed : Episode → Prop)
    (first : suggested resisted ∧ moved resisted)
    (restrained : ¬ reasonAgrees resisted)
    (second : reasonAgrees assented)
    (noDeed : ¬ deed assented)
    (charge : ∀ x, reasonAgrees x → imputed x) :
    (∃ x, suggested x ∧ moved x ∧ ¬ reasonAgrees x) ∧ (∃ x, imputed x ∧ ¬ deed x) ∧ ¬ (∀ x, moved x → reasonAgrees x) := by
  exact ⟨⟨resisted, first.1, first.2, restrained⟩, ⟨assented, charge assented second, noDeed⟩, fun rule => restrained (rule resisted first.2)⟩

/-- II.24 c.3 §1. The definition of free judgment invokes the discernment of reason as well as appetite. SCTA pl-l2d24c3-d1e108. -/
theorem sensation_and_appetite_are_insufficient_for_the_rational_choice_lombard_defines {Agent : Type}
    (animal : Agent)
    (senses desires discerns freeJudgment : Agent → Prop)
    (sensitive : senses animal)
    (appetite : desires animal)
    (nonrational : ¬ discerns animal)
    (definition : ∀ a, freeJudgment a → discerns a) :
    ¬ freeJudgment animal ∧ ¬ (∀ a, senses a → desires a → freeJudgment a) := by
  have noChoice := fun h => nonrational (definition animal h)
  exact ⟨noChoice, fun all => noChoice (all animal sensitive appetite)⟩

/-- II.25 c.2. Jerome’s reference to other things qualifies the particular sense of free choice under discussion. SCTA pl-l2d25c2-d1e111. -/
theorem the_creaturely_two_way_sense_of_free_choice_cannot_be_attributed_to_an_impeccable_god {Agent : Type}
    (god : Agent)
    (freeInCreaturelySense canSin freelyWillsGood : Agent → Prop)
    (creaturely : ∀ a, freeInCreaturelySense a → canSin a)
    (impeccable : ¬ canSin god)
    (good : freelyWillsGood god) :
    ¬ freeInCreaturelySense god ∧ (∃ a, freelyWillsGood a ∧ ¬ canSin a) := by
  exact ⟨fun h => impeccable (creaturely god h), ⟨god, good, impeccable⟩⟩

/-- II.25 c.8 §7. Augustine’s argument about a person in bondage is read as requiring a liberating act. SCTA pl-l2d25c8-d1e175. -/
theorem the_power_for_righteous_action_cannot_be_claimed_as_independent_of_the_redeemers_release {Person : Type}
    (captive : Person)
    (delivered bound ableForGood : Person → Prop)
    (prior : ¬ delivered captive)
    (bondage : ∀ p, ¬ delivered p → bound p)
    (inability : ∀ p, bound p → ¬ ableForGood p) :
    ¬ ableForGood captive ∧ (∀ p, ableForGood p → delivered p) := by
  constructor
  · exact inability captive (bondage captive prior)
  · intro p able
    exact Classical.byContradiction (fun unfreed => inability p (bondage p unfreed) able)

/-- II.25 c.8 §9. A three-stage comparison distinguishes possession of immunity from confirmed immunity. SCTA pl-l2d25c8-d1e192. -/
theorem freedom_from_present_misery_and_impossibility_of_future_misery_distinguish_two_innocent_states {Stage : Type}
    (before present finalState : Stage)
    (miserable canBeMiserable : Stage → Prop)
    (innocence : ¬ miserable before)
    (penalty : miserable present)
    (confirmed : ¬ canBeMiserable finalState)
    (actuality : ∀ s, miserable s → canBeMiserable s) :
    ¬ miserable before ∧ ¬ miserable finalState ∧ before ≠ present ∧ present ≠ finalState := by
  have freeFinal : ¬ miserable finalState := fun misery => confirmed (actuality finalState misery)
  exact ⟨innocence, freeFinal, fun e => innocence (e ▸ penalty), fun e => freeFinal (e ▸ penalty)⟩

/-- II.24. Augustine contrasts the scriptural entering of the heart with a bodily approach visible to the recipient. SCTA pl-l2d24c12-d1e125. -/
theorem judass_inward_suggestion_does_not_require_the_tempters_visible_or_local_approach {Person : Type}
    (judas : Person)
    (suggested outwardEncounter visibleAssailant : Person → Prop)
    (narrative : suggested judas)
    (inward : ¬ outwardEncounter judas)
    (unseen : ¬ visibleAssailant judas) :
    suggested judas ∧ ¬ (∀ p, suggested p → outwardEncounter p ∨ visibleAssailant p) := by
  exact ⟨narrative, fun all => (all judas narrative).elim inward unseen⟩

/-- II.24. Augustine supplies a positive consequence of resisting an impulse, between suggestion and consent. SCTA pl-l2d24c12-d1e125. -/
theorem a_roused_impulse_can_be_restrained_before_consent_and_so_receive_the_outcome_attributed_to_resistance {Episode : Type}
    (unmoved resisted : Episode)
    (suggestion stirred restrained consented crown : Episode → Prop)
    (first : suggestion unmoved ∧ ¬ stirred unmoved)
    (second : suggestion resisted ∧ stirred resisted)
    (restraint : restrained resisted)
    (refusal : ∀ e, restrained e → ¬ consented e)
    (struggle : ∀ e, stirred e → restrained e → crown e) :
    (suggestion unmoved ∧ ¬ stirred unmoved) ∧ (stirred resisted ∧ ¬ consented resisted ∧ crown resisted) ∧ unmoved ≠ resisted := by
  exact ⟨first, ⟨second.2, refusal resisted restraint, struggle resisted second.2 restraint⟩, fun same => first.2 (same ▸ second.2)⟩

/-- II.25. Paul’s converse uses of service distinguish deliverance for righteousness from the supposed freedom of the sinner. Augustine joins the joy of right action with the obedience of service. Compare pl-l2d25c8-d1e123 and pl-l2d25c8-d1e126. SCTA pl-l2d25c8-d1e141. -/
theorem pauls_service_to_justice_and_service_to_sin_are_opposed_forms_of_voluntary_service {Person : Type}
    (captive just : Person)
    (delivered bound ableForGood servesJustice delightsInRight : Person → Prop)
    (prior : ¬ delivered captive)
    (bondage : ∀ p, ¬ delivered p → bound p)
    (inability : ∀ p, bound p → ¬ ableForGood p)
    (righteous : ableForGood just)
    (obedience : ∀ p, ableForGood p → servesJustice p)
    (joy : delightsInRight just) :
    (delivered just ∧ servesJustice just ∧ delightsInRight just) ∧ (bound captive ∧ ¬ ableForGood captive) ∧ just ≠ captive := by
  have release := the_power_for_righteous_action_cannot_be_claimed_as_independent_of_the_redeemers_release captive delivered bound ableForGood prior bondage inability
  exact ⟨⟨release.2 just righteous, obedience just righteous, joy⟩, ⟨bondage captive prior, release.1⟩, fun same => release.1 (same ▸ righteous)⟩

/-- II.25. The reason can judge against what the will seeks. Augustine’s example of the servant willingly pleasing a master concerns willing service to sin rather than the release of grace. Compare pl-l2d25c8-d1e151. SCTA pl-l2d25c8-d1e147. -/
theorem the_willing_service_of_sin_can_include_a_judgment_against_the_act {Person Act : Type}
    (sinner : Person)
    (deed : Act)
    (desires disapproves : Person → Act → Prop)
    (voluntary uncoerced bound freeOfSin : Person → Prop)
    (attraction : desires sinner deed)
    (judges : disapproves sinner deed)
    (wills : voluntary sinner)
    (freedom : ∀ p, voluntary p → uncoerced p)
    (servitude : bound sinner)
    (opposition : ∀ p, bound p → ¬ freeOfSin p) :
    (∃ p, uncoerced p ∧ ¬ freeOfSin p) ∧ (∃ x, desires sinner x ∧ disapproves sinner x) ∧ ¬ (∀ p x, desires p x → ¬ disapproves p x) := by
  have persists := freedom_from_coercion_persists_under_bondage sinner voluntary uncoerced bound freeOfSin wills freedom servitude opposition
  exact ⟨persists, ⟨deed, attraction, judges⟩, fun agreement => agreement sinner deed attraction judges⟩

/-- II.24. The sequence in Genesis is applied to the offices of a single mind. In its source Augustine keeps the historical persons distinct from the roles found in either woman or man. SCTA pl-l2d24c6-d1e108. -/
theorem reading_the_serpent_and_the_couple_as_stages_in_one_mind_does_not_assign_each_rational_office_to_people_of_one_sex {Person Office : Type}
    (woman man : Person)
    (higher lower : Office)
    (has : Person → Office → Prop)
    (attendsEternal : Office → Prop)
    (persons : woman ≠ man)
    (whole : ∀ person, has person higher ∧ has person lower)
    (contemplation : attendsEternal higher)
    (practical : ¬ attendsEternal lower) :
    (higher ≠ lower ∧ has woman higher ∧ has man lower) ∧ ¬ (∀ person, has person higher → person = man) ∧ ¬ (∀ person, has person lower → person = woman) := by
  have order := distinct_offices_of_one_reason_do_not_require_two_rational_souls higher lower (fun _ => woman) attendsEternal rfl contemplation practical
  exact ⟨⟨order.1, (whole woman).1, (whole man).2⟩, fun only => persons (only woman (whole woman).1), fun only => persons (only man (whole man).2).symm⟩

/-- II.24. The Master’s Pauline gloss records two role assignments. Both locate the whole image within one mind. Lower reason and sensuality are different referents for the woman in the two assignments. SCTA pl-l2d24c7-d1e105. -/
theorem the_two_readings_in_lombards_pauline_gloss_agree_on_one_mind_without_giving_the_same_psychological_referent_to_the_woman {Role Power Mind : Type}
    (woman : Role)
    (lower sensitive : Power)
    (oneMind : Mind)
    (owner : Power → Mind)
    (first second : Role → Power)
    (roles : first woman = lower ∧ second woman = sensitive)
    (powers : lower ≠ sensitive)
    (subject : owner lower = oneMind ∧ owner sensitive = oneMind) :
    (first woman ≠ second woman ∧ owner (first woman) = owner (second woman)) ∧ ¬ (∀ r, first r = second r) := by
  have differ : first woman ≠ second woman := fun same => powers (roles.1.symm.trans (same.trans roles.2))
  have common : owner (first woman) = owner (second woman) := by rw [roles.1, roles.2, subject.1, subject.2]
  exact ⟨⟨differ, common⟩, fun same => differ (same woman)⟩

/-- II.24. A first movement that goes no further than sensuality is classed here as a very light fault. Lombard returns to it as his counterexample to every venial fault requiring rational choice, whereas mortal fault requires that choice. SCTA pl-l2d24c9-d1e111. -/
theorem the_unaccepted_sensitive_movement_can_be_a_venial_fault_without_the_free_rational_assent_required_for_mortal_fault {Episode : Type}
    (first resolved : Episode)
    (suggested moved agrees deed imputed venial mortal : Episode → Prop)
    (firstMotion : suggested first ∧ moved first)
    (noConsent : ¬ agrees first)
    (interior : agrees resolved)
    (noDeed : ¬ deed resolved)
    (account : ∀ x, agrees x → imputed x)
    (light : ∀ x, suggested x → moved x → ¬ agrees x → venial x)
    (serious : ∀ x, mortal x → agrees x) :
    (venial first ∧ ¬ mortal first) ∧ ¬ (∀ x, venial x → agrees x) ∧ (∃ x, imputed x ∧ ¬ deed x) := by
  have stages := an_inward_suggestion_can_be_resisted_and_consent_can_be_imputed_before_execution first resolved suggested moved agrees deed imputed firstMotion noConsent interior noDeed account
  have lesser := light first firstMotion.1 firstMotion.2 noConsent
  exact ⟨⟨lesser, fun grave => noConsent (serious first grave)⟩, fun all => noConsent (all first lesser), stages.2.1⟩

/-- II.24. The reported account distinguishes kinds for which one execution or resolution suffices and kinds for which repetition is necessary, with idle speech as the example. A bare count cannot determine the verdict across kinds. SCTA pl-l2d24c12-d1e113. -/
theorem the_reported_difference_between_once_and_often_cannot_be_replaced_by_a_single_test_counting_occurrences {Kind : Type}
    (serious idle : Kind)
    (grave : Kind → Nat → Prop)
    (once : grave serious 1)
    (repeated : ∀ n, grave idle n → 1 < n) :
    (grave serious 1 ∧ ¬ grave idle 1) ∧ serious ≠ idle ∧ ¬ (∀ n k j, grave k n ↔ grave j n) := by
  have limited : ¬ grave idle 1 := fun verdict => (Nat.lt_irrefl 1) (repeated 1 verdict)
  exact ⟨⟨once, limited⟩, fun same => limited (same ▸ once), fun counts => limited ((counts 1 serious idle).1 once)⟩

/-- II.24. Lombard warns that scriptural sensuality can include the lower rational office concerned with temporal ordering. Narrow sensuality denotes what human beings share with animals. SCTA pl-l2d24c13-d1e108. -/
theorem broad_scriptural_sensuality_can_include_an_operation_of_lower_reason_that_the_strict_sensitive_power_does_not_exercise {Power : Type}
    (sense practical : Power)
    (animal temporalReason broad : Power → Prop)
    (strictSense : animal sense)
    (practicalOffice : temporalReason practical)
    (distinct : ¬ animal practical)
    (wideUsage : ∀ p, broad p ↔ (animal p ∨ temporalReason p)) :
    (broad sense ∧ broad practical ∧ ¬ animal practical) ∧ ¬ (∀ p, broad p → animal p) ∧ sense ≠ practical := by
  have first := (wideUsage sense).2 (Or.inl strictSense)
  have lower := (wideUsage practical).2 (Or.inr practicalOffice)
  exact ⟨⟨first, lower, distinct⟩, fun narrowing => distinct (narrowing practical lower), fun same => distinct (same ▸ strictSense)⟩

/-- II.24. Adam willed to stand for a time without willing to persevere. The text answers an objection that infers absence of initial rectitude either from the lack of meritorious increase or from the later fall. SCTA pl-l2d24c1-d1e135. SCTA pl-l2d24c1-d1e139. -/
theorem failure_to_persevere_and_absence_of_merit_do_not_cancel_the_initial_rectitude_of_the_will {Stage : Type}
    (initial later : Stage)
    (stands advance further merits resists willsEvil willsToStand upright : Stage → Prop)
    (creation : stands initial)
    (beforeFurther : ¬ further initial)
    (aid : ∀ s, advance s → further s)
    (merit : ∀ s, merits s → advance s)
    (resistance : ∀ s, stands s → resists s)
    (innocence : ¬ willsEvil initial)
    (rectitude : ∀ s, willsToStand s → ¬ willsEvil s → upright s)
    (purpose : willsToStand initial)
    (declines : ¬ willsToStand later) :
    (upright initial ∧ resists initial ∧ ¬ merits initial) ∧ (initial ≠ later ∧ ¬ (∀ s, willsToStand s)) ∧ ¬ (∀ s, upright s → merits s) := by
  have first := original_aid_allows_resistance_without_meriting_further_grace initial stands advance further merits resists creation beforeFurther aid merit resistance
  have stages := initial_rectitude_of_the_will_does_not_require_perseverance_through_every_stage initial later willsToStand purpose declines
  have good := rectitude initial purpose innocence
  exact ⟨⟨good,first⟩,⟨stages.1,stages.2.2⟩,fun rule => first.2 (rule initial good)⟩

/-- II.24. Quaracchi and the other searchable editions preserve the paragraph distinguishing a weak natural inclination from effective willing of the good in question. The short Vetera Novis transcription ends after the opening definition. SCTA pl-l2d24c3-d1e108. -/
theorem natural_inclination_toward_the_good_can_precede_the_aid_required_for_effectively_choosing_it {Occasion : Type}
    (first later : Occasion)
    (inclinesToGood aided effectivelyChoosesGood : Occasion → Prop)
    (initial : inclinesToGood first)
    (without : ¬ aided first)
    (needed : ∀ t, effectivelyChoosesGood t → aided t)
    (receives : aided later ∧ inclinesToGood later)
    (raises : ∀ t, aided t → inclinesToGood t → effectivelyChoosesGood t) :
    (inclinesToGood first ∧ ¬ effectivelyChoosesGood first) ∧ (effectivelyChoosesGood later ∧ first ≠ later) ∧ ¬ (∀ t, inclinesToGood t → effectivelyChoosesGood t) := by
  have weak : ¬ effectivelyChoosesGood first := fun chooses => without (needed first chooses)
  have raised := raises later receives.1 receives.2
  exact ⟨⟨initial,weak⟩,⟨raised,fun eq => without (eq.symm ▸ receives.1)⟩,fun rule => weak (rule first initial)⟩

/-- II.24. The reading desistente describes withdrawal of the specified aid. The Master adds that the will can effectively choose evil of itself. A causal contribution to the good cannot be inverted into the production of the evil by grace. SCTA pl-l2d24c3-d1e108. -/
theorem a_good_choice_requiring_the_aid_of_grace_does_not_make_grace_the_active_source_of_an_evil_choice {Act Source : Type}
    (good evil : Act)
    (grace will : Source)
    (chosenGood chosenEvil assisted : Act → Prop)
    (fromSource : Act → Source → Prop)
    (success : chosenGood good)
    (requiresAid : ∀ x, chosenGood x → assisted x)
    (bad : chosenEvil evil)
    (withdrawal : ∀ x, chosenEvil x → ¬ assisted x)
    (authors : fromSource evil will ∧ ¬ fromSource evil grace) :
    (assisted good ∧ ¬ assisted evil) ∧ (good ≠ evil ∧ will ≠ grace) ∧ ¬ (∀ x, ¬ assisted x → fromSource x grace) := by
  have aid := requiresAid good success
  have without := withdrawal evil bad
  exact ⟨⟨aid,without⟩,⟨fun eq => without (eq ▸ aid),fun eq => authors.2 (eq ▸ authors.1)⟩,fun causes => authors.2 (causes evil without)⟩

/-- II.24. The sensitive power accounts for both reception through bodily sense and appetitive movement toward bodily goods. Augustine includes avoidance of harm as well as seeking what is beneficial. SCTA pl-l2d24c4-d1e108. -/
theorem sensing_what_is_bodily_and_desiring_what_is_bodily_are_different_acts_of_the_same_sensitive_power {Agent Act : Type}
    (animal : Agent)
    (perceiving seeking : Act)
    (senses desires discerns freeJudgment : Agent → Prop)
    (sensitive appetitive : Act → Prop)
    (perception : senses animal)
    (desire : desires animal)
    (noReason : ¬ discerns animal)
    (requiresJudgment : ∀ x, freeJudgment x → discerns x)
    (acts : sensitive perceiving ∧ sensitive seeking)
    (difference : ¬ appetitive perceiving ∧ appetitive seeking) :
    (sensitive perceiving ∧ sensitive seeking ∧ perceiving ≠ seeking) ∧ (senses animal ∧ desires animal ∧ ¬ freeJudgment animal) ∧ ¬ (∀ a, sensitive a → appetitive a) := by
  have limit := sensation_and_appetite_are_insufficient_for_the_rational_choice_lombard_defines animal senses desires discerns freeJudgment perception desire noReason requiresJudgment
  exact ⟨⟨acts.1,acts.2,fun eq => difference.1 (eq.symm ▸ difference.2)⟩,⟨perception,desire,limit.1⟩,fun rule => difference.1 (rule perceiving acts.1)⟩

/-- II.24. The omitted continuation of Augustine XII.1.1 and XII.2.2 distinguishes recalling a sensible image from deliberately comparing images of bodily things. An image can be inwardly retained and still belong to the outer life. SCTA pl-l2d24c4-d1e113. -/
theorem the_recollection_of_a_sensible_image_can_remain_exterior_while_deliberate_comparison_of_sensible_images_uses_reason {Act : Type}
    (recollect compare : Act)
    (usesSensibleImage sharedWithBeasts exterior engagesReason : Act → Prop)
    (uses : usesSensibleImage recollect ∧ usesSensibleImage compare)
    (common : sharedWithBeasts recollect)
    (outer : ∀ x, sharedWithBeasts x → exterior x)
    (precise : ∀ x, sharedWithBeasts x → ¬ engagesReason x)
    (deliberate : engagesReason compare) :
    (exterior recollect ∧ ¬ engagesReason recollect ∧ usesSensibleImage recollect) ∧ (engagesReason compare ∧ usesSensibleImage compare) ∧ ¬ (∀ x, usesSensibleImage x → ¬ engagesReason x) ∧ ¬ (∀ x, usesSensibleImage x → engagesReason x) := by
  have lower := precise recollect common
  exact ⟨⟨outer recollect common,lower,uses.1⟩,⟨deliberate,uses.2⟩,fun limit => limit compare uses.2 deliberate,fun all => lower (all recollect uses.1)⟩

/-- II.24. Augustine XII.2.2 distinguishes deliberate management of sensible images from a higher judgment of bodies according to incorporeal and eternal measures. His example is dimensions and figures. SCTA pl-l2d24c4-d1e113. -/
theorem judging_a_changeable_body_by_an_unchanging_measure_distinguishes_the_measure_from_what_it_measures {Object : Type}
    (body standard : Object)
    (changes immutable :  Object → Prop)
    (judgedBy : Object → Object → Prop)
    (altered : changes body)
    (rule : immutable standard)
    (fixed : ∀ x, immutable x → ¬ changes x)
    (comparison : judgedBy body standard) :
    (judgedBy body standard ∧ body ≠ standard) ∧ ¬ (∀ x y, judgedBy x y → changes x → changes y) := by
  have fixedStandard := fixed standard rule
  exact ⟨⟨comparison,fun eq => fixedStandard (eq ▸ altered)⟩,fun transfer => fixedStandard (transfer body standard comparison altered)⟩

/-- II.24. The will may choose what reason already discerns as evil, and on a different occasion may choose the recognized good with aid. The Master includes both courses in his account of free judgment. SCTA pl-l2d24c3-d1e108. -/
theorem discerning_the_good_and_the_evil_does_not_ensure_choice_of_the_good_that_one_discerns {Occasion Act : Type}
    (wrong right : Occasion)
    (good evil : Act)
    (chosen : Occasion → Act)
    (judgesGood judgesEvil : Occasion → Act → Prop)
    (aided : Occasion → Prop)
    (discerns : ∀ c, judgesGood c good ∧ judgesEvil c evil)
    (opposed : ∀ c a, judgesEvil c a → ¬ judgesGood c a)
    (wrongChoice : chosen wrong = evil)
    (rightChoice : chosen right = good)
    (requiresAid : ∀ c, chosen c = good → aided c) :
    (judgesGood wrong good ∧ judgesEvil wrong (chosen wrong) ∧ chosen wrong ≠ good) ∧ (chosen right = good ∧ aided right) ∧ ¬ (∀ c a, judgesGood c a → chosen c = a) := by
  have recognized : judgesEvil wrong (chosen wrong) := wrongChoice ▸ (discerns wrong).2
  have missed : chosen wrong ≠ good := by
    intro same
    exact opposed wrong good (same ▸ recognized) (discerns wrong).1
  exact ⟨⟨(discerns wrong).1,recognized,missed⟩,⟨rightChoice,requiresAid right rightChoice⟩,fun all => missed (all wrong good (discerns wrong).1)⟩

/-- II.24. In his separate commentary on Romans 2:14–16 Lombard replies to an excuse based on the absence of written Mosaic law. A remaining moral judgment can witness against a person who chooses the evil, while the further salvific reading requires renewal by faith and grace. This is a comparative inference from the two works. SCTA pl-l2d24c3-d1e108. -/
theorem the_absence_of_the_written_law_does_not_excuse_a_recognized_wrong_or_supply_the_grace_and_faith_of_the_salvific_reading {Occasion Act : Type}
    (wrong right : Occasion)
    (good evil : Act)
    (chosen : Occasion → Act)
    (judgesGood judgesEvil : Occasion → Act → Prop)
    (aided : Occasion → Prop)
    (hasWritten liable saved hasFaith : Occasion → Prop)
    (discerns : ∀ c, judgesGood c good ∧ judgesEvil c evil)
    (opposed : ∀ c a, judgesEvil c a → ¬ judgesGood c a)
    (wrongChoice : chosen wrong = evil)
    (rightChoice : chosen right = good)
    (requiresAid : ∀ c, chosen c = good → aided c)
    (noWritten : ¬ hasWritten wrong)
    (responsible : ∀ c, judgesEvil c (chosen c) → liable c)
    (salvation : saved right)
    (renewal : ∀ c, saved c → aided c ∧ hasFaith c) :
    (judgesEvil wrong (chosen wrong) ∧ liable wrong ∧ ¬ hasWritten wrong) ∧ (chosen right = good ∧ aided right ∧ hasFaith right) ∧ ¬ (∀ c, liable c → hasWritten c) ∧ ¬ (∀ c a, judgesGood c a → chosen c = a) := by
  have cases := discerning_the_good_and_the_evil_does_not_ensure_choice_of_the_good_that_one_discerns wrong right good evil chosen judgesGood judgesEvil aided discerns opposed wrongChoice rightChoice requiresAid
  have liability := responsible wrong cases.1.2.1
  have faith := (renewal right salvation).2
  exact ⟨⟨cases.1.2.1,liability,noWritten⟩,⟨cases.2.1.1,cases.2.1.2,faith⟩,fun all => noWritten (all wrong liability),cases.2.2⟩

/-- II.25. Lombard applies Paul’s freedom of glory to the final immunity from misery. That incapacity differs from the initial absence of misery because the intervening suffering was actually reached from the original state. Compare also the chapter’s next sentence. SCTA pl-l2d25c8-d1e189. -/
theorem the_actual_loss_of_original_immunity_distinguishes_it_from_the_irreversible_freedom_promised_in_glory {Stage : Type}
    (original present glory : Stage)
    (miserable canBeMiserable : Stage → Prop)
    (reaches : Stage → Stage → Prop)
    (innocence : ¬ miserable original)
    (penalty : miserable present)
    (confirmed : ¬ canBeMiserable glory)
    (actuality : ∀ s, miserable s → canBeMiserable s)
    (history : reaches original present)
    (possibility : ∀ x y, reaches x y → miserable y → canBeMiserable x) :
    (¬ miserable original ∧ canBeMiserable original) ∧ (¬ miserable glory ∧ ¬ canBeMiserable glory) ∧ (original ≠ present ∧ present ≠ glory ∧ original ≠ glory) ∧ ¬ (∀ s, (¬ miserable s) → ¬ canBeMiserable s) := by
  have limits := freedom_from_present_misery_and_impossibility_of_future_misery_distinguish_two_innocent_states original present glory miserable canBeMiserable innocence penalty confirmed actuality
  have lost := possibility original present history penalty
  exact ⟨⟨limits.1,lost⟩,⟨limits.2.1,confirmed⟩,⟨limits.2.2.1,limits.2.2.2,fun h => confirmed (h ▸ lost)⟩,fun rule => rule original innocence lost⟩

/-- II.25. The Pauline commentary differentiates being a creature, becoming a child by adoption and the future manifestation of a glory that the present child awaits. Augustine identifies the distinction of states in the scriptural wording. SCTA pl-l2d25c8-d1e189. -/
theorem being_a_creature_now_and_a_child_by_adoption_before_glory_do_not_name_disjoint_natures {Person Time : Type}
    (believer convert : Person)
    (now later : Time)
    (creature : Person → Prop)
    (child manifest : Person → Time → Prop)
    (created : creature believer ∧ creature convert)
    (adopted : child believer now)
    (awaited : ¬ manifest believer now)
    (appears : manifest believer later)
    (newFaith : ¬ child convert now ∧ child convert later) :
    (∃ p, creature p ∧ child p now ∧ ¬ manifest p now) ∧ (∃ p, creature p ∧ ¬ child p now ∧ child p later) ∧ (now ≠ later ∧ believer ≠ convert) ∧ ¬ (∀ p, creature p → ¬ child p now) := by
  have time : now ≠ later := fun h => awaited (h.symm ▸ appears)
  have persons : believer ≠ convert := fun h => newFaith.1 (h ▸ adopted)
  exact ⟨⟨believer,created.1,adopted,awaited⟩,⟨convert,created.2,newFaith⟩,⟨time,persons⟩,fun disjoint => disjoint believer created.1 adopted⟩

/-- II.25. The Magna’s explanation of Romans 8:22 represents bodily, animate and intellectual creation together in the human being. Augustine excludes literal groaning in stones and release from destruction in unperishing holy angels. Aquinas separates a figurative reading about physical creation from the anthropological reading. SCTA pl-l2d25c8-d1e189. -/
theorem finding_every_kind_of_creaturely_life_in_man_does_not_assign_the_sensation_of_groaning_to_stones_or_corruption_to_holy_angels {Being Kind : Type}
    (human stone angel : Being)
    (bodily animal spiritual : Kind)
    (creature senses groans exposedToDestruction liberatedFromDestruction : Being → Prop)
    (shares : Being → Kind → Prop)
    (kinds : ∀ k, k = bodily ∨ k = animal ∨ k = spiritual)
    (humanKinds : shares human bodily ∧ shares human animal ∧ shares human spiritual)
    (created : creature stone ∧ creature angel)
    (stoneCase : ¬ senses stone)
    (sensation : ∀ x, groans x → senses x)
    (angelCase : ¬ exposedToDestruction angel)
    (relief : ∀ x, liberatedFromDestruction x → exposedToDestruction x) :
    (∀ k, shares human k) ∧ (¬ groans stone ∧ ¬ liberatedFromDestruction angel) ∧ ¬ (∀ x, creature x → groans x) ∧ ¬ (∀ x, creature x → liberatedFromDestruction x) := by
  have allKinds : ∀ k, shares human k := by
    intro k
    obtain h | h | h := kinds k
    · exact h.symm ▸ humanKinds.1
    · exact h.symm ▸ humanKinds.2.1
    · exact h.symm ▸ humanKinds.2.2
  have silent := fun h => stoneCase (sensation stone h)
  have exempt := fun h => angelCase (relief angel h)
  exact ⟨allKinds,⟨silent,exempt⟩,fun all => silent (all stone created.1),fun all => exempt (all angel created.2)⟩

/-- II.25. Ambrose reads the distribution in 1 Corinthians 12:11 as governed by the Spirit’s own judgment. His own chapter extends the conclusion to the Son by excluding the Spirit’s superiority. The Master uses the cited clause to attest divine freedom. SCTA pl-l2d25c1-d1e126. -/
theorem the_spirits_free_distribution_supplies_ambroses_argument_for_the_sons_freedom_only_with_his_further_premise_about_their_rank {Agent Gift : Type}
    (spirit son : Agent)
    (healing works : Gift)
    (gives byChoice : Agent → Gift → Prop)
    (freelyActs : Agent → Prop)
    (superior : Agent → Agent → Prop)
    (healingGift : gives spirit healing)
    (worksGift : gives spirit works)
    (paul : ∀ g, gives spirit g → byChoice spirit g)
    (exercise : ∀ x g, byChoice x g → freelyActs x)
    (comparison : ∀ x y, freelyActs x → ¬ freelyActs y → superior x y)
    (equalRank : ¬ superior spirit son) :
    (byChoice spirit healing ∧ byChoice spirit works ∧ freelyActs spirit) ∧ freelyActs son ∧ ¬ (freelyActs spirit ∧ ¬ freelyActs son) := by
  have h := paul healing healingGift
  have w := paul works worksGift
  have free := exercise spirit healing h
  have sonFree : freelyActs son := Classical.byContradiction (fun absent => equalRank (comparison spirit son free absent))
  exact ⟨⟨h,w,free⟩,sonFree,fun exclusive => exclusive.2 sonFree⟩

/-- II.25. Also SCTA pl-l2d25c8-d1e135. John 8:34–36 and 2 Corinthians 3:17 are interpreted together with Romans 6:12,18,20. Reigning sin and a surviving inclination are distinct. Augustine Tractate 41.12 gives anger restrained before speech or a blow. SCTA pl-l2d25c8-d1e116. -/
theorem freedom_through_the_son_can_exclude_the_rule_of_a_surviving_desire_while_preserving_obedience_to_justice {Person : Type}
    (captive healed : Person)
    (delivered bound able serves enjoys stirred consents reigns : Person → Prop)
    (prior : ¬ delivered captive)
    (bondage : ∀ p, ¬ delivered p → bound p)
    (impeded : ∀ p, bound p → ¬ able p)
    (healedPower : able healed)
    (duty : ∀ p, able p → serves p)
    (joy : enjoys healed)
    (anger : stirred healed)
    (restraint : ¬ consents healed)
    (rule : ∀ p, reigns p → consents p) :
    (delivered healed ∧ serves healed ∧ enjoys healed) ∧ (stirred healed ∧ ¬ reigns healed) ∧ ¬ (∀ p, delivered p → ¬ stirred p) ∧ ¬ (∀ p, delivered p → ¬ serves p) := by
  have service := pauls_service_to_justice_and_service_to_sin_are_opposed_forms_of_voluntary_service captive healed delivered bound able serves enjoys prior bondage impeded healedPower duty joy
  exact ⟨service.1,⟨anger,fun h => restraint (rule healed h)⟩,fun h => h healed service.1.1 anger,fun h => h healed service.1.1 service.1.2.1⟩

/-- II.25. At Romans 7:18 the Sentences explicitly assigns a voice to the unredeemed person. Augustine Tractate on John 41.11–12 reads it as a just person’s contrast between doing good and perfecting good while a desire still needs restraint. SCTA pl-l2d25c9-d1e108. -/
theorem the_same_words_about_willing_and_perfecting_can_be_spoken_of_bondage_or_of_the_unfinished_healing_of_a_just_person {Person : Type}
    (unredeemed just : Person)
    (willsGood completesGood redeemed performsGood : Person → Prop)
    (firstVoice : willsGood unredeemed ∧ ¬ completesGood unredeemed)
    (unfreed : ¬ redeemed unredeemed)
    (secondVoice : willsGood just ∧ ¬ completesGood just)
    (delivered : redeemed just)
    (interior : performsGood just) :
    (∃ p, willsGood p ∧ ¬ completesGood p ∧ ¬ redeemed p) ∧ (∃ p, willsGood p ∧ ¬ completesGood p ∧ redeemed p ∧ performsGood p) ∧ ¬ (∀ p, willsGood p → ¬ completesGood p → ¬ redeemed p) ∧ ¬ (∀ p, ¬ completesGood p → ¬ performsGood p) := by
  exact ⟨⟨unredeemed,firstVoice.1,firstVoice.2,unfreed⟩,⟨just,secondVoice.1,secondVoice.2,delivered,interior⟩,fun all => all just secondVoice.1 secondVoice.2 delivered,fun all => all just secondVoice.2 interior⟩

/-- II.24. Augustine compares the historical Eve and Adam, each a person, to a lower and higher office of one agent. His express disanalogy excludes transferring the distinct personal liability of the historical case to two parts of one mind. SCTA pl-l2d24c12-d1e122. -/
theorem the_two_historical_persons_in_the_garden_do_not_supply_two_personal_bearers_for_the_two_offices_of_one_reason {Office Person : Type}
    (higher lower : Office)
    (adam eve : Person)
    (bearer : Office → Person)
    (attendsEternal : Office → Prop)
    (underJudgment : Person → Prop)
    (historical : adam ≠ eve)
    (oneMind : bearer higher = bearer lower)
    (contemplation : attendsEternal higher)
    (temporal : ¬ attendsEternal lower)
    (personal : underJudgment (bearer lower)) :
    (adam ≠ eve ∧ higher ≠ lower ∧ bearer higher = bearer lower) ∧ underJudgment (bearer higher) ∧ ¬ (underJudgment (bearer lower) ∧ ¬ underJudgment (bearer higher)) := by
  have offices := distinct_offices_of_one_reason_do_not_require_two_rational_souls higher lower bearer attendsEternal oneMind contemplation temporal
  have samePerson : underJudgment (bearer higher) := offices.2 ▸ personal
  exact ⟨⟨historical,offices⟩,samePerson,fun split => split.2 samePerson⟩

/-- II.24. Lombard’s long retention is expressly in chosen delight. Augustine speaks of voluntary dwelling after an occasion to reject the thought, and Aquinas separates that moral delay from elapsed duration. The test holds duration of the intrusion fixed, not duration of consent. SCTA pl-l2d24c12-d1e108. -/
theorem the_duration_of_an_unwanted_motion_and_the_choice_to_dwell_on_it_can_be_separated_while_outward_execution_is_absent {Episode : Type}
    (retained resisted : Episode)
    (duration : Episode → Nat)
    (lingers plan grave deliberatelyEntertains : Episode → Prop)
    (inward : lingers retained)
    (noPlan : ¬ plan retained)
    (chosen : ∀ x, lingers x → grave x)
    (resists : ¬ deliberatelyEntertains resisted)
    (accountability : ∀ x, grave x → deliberatelyEntertains x)
    (sameTime : duration retained = duration resisted)
    (noExterior : ¬ plan resisted) :
    (grave retained ∧ ¬ grave resisted) ∧ (¬ plan retained ∧ ¬ plan resisted) ∧ ¬ (∀ x y, duration x = duration y → (grave x ↔ grave y)) := by
  have first := prolonged_delight_can_be_grave_without_a_plan_for_external_execution retained lingers plan grave inward noPlan chosen
  have second : ¬ grave resisted := fun h => resists (accountability resisted h)
  exact ⟨⟨first.1,second⟩,⟨noPlan,noExterior⟩,fun clock => second ((clock retained resisted sameTime).mp first.1)⟩

/-- II.24. Augustine takes the lesser gravity of entertained thoughts, relative to a decision to perform the deed, as consistent with a real fault for which the agent asks pardon. The qualification through the grace of the Mediator prevents the inference to an unconditional final judgment. SCTA pl-l2d24c12-d1e122. -/
theorem the_petition_for_forgiveness_of_deliberately_entertained_thoughts_concerns_the_whole_agent_even_without_a_decision_to_act {Person Episode : Type}
    (agent : Person)
    (thought execution : Episode)
    (degree : Episode → Nat)
    (owesPetition pardoned finallyLiable : Person → Prop)
    (retained planned : Episode → Prop)
    (indulgence : retained thought ∧ ¬ planned thought)
    (action : planned execution)
    (lesser : 0 < degree thought ∧ degree thought < degree execution)
    (ask : ∀ e, retained e → 0 < degree e → owesPetition agent)
    (remedy : pardoned agent → ¬ finallyLiable agent) :
    (thought ≠ execution ∧ owesPetition agent ∧ degree thought < degree execution) ∧ (pardoned agent → ¬ (owesPetition agent ∧ finallyLiable agent)) := by
  have prayer := ask thought indulgence.1 lesser.1
  have acts : thought ≠ execution := fun same => indulgence.2 (same ▸ action)
  exact ⟨⟨acts,prayer,lesser.2⟩,fun pardon after => remedy pardon after.2⟩

/-- II.24. The Enchiridion distinguishes fulfillment by the obedient person and fulfillment concerning the disobedient one. Its further good and evil branches have consequences beyond the immediate choice. SCTA pl-l2d24c1-d1e118. SCTA pl-l2d24c1-d1e114. -/
theorem the_fall_fulfils_the_divine_judgment_concerning_adam_while_his_choice_fails_to_execute_the_divine_command {Choice : Type}
    (firstFall : Choice)
    (obeys rewarded judged fulfilled : Choice → Prop)
    (voluntary : ¬ obeys firstFall)
    (good : ∀ x, obeys x → rewarded x)
    (evil : ∀ x, ¬ obeys x → judged x)
    (byGood : ∀ x, rewarded x → fulfilled x)
    (aboutEvil : ∀ x, judged x → fulfilled x) :
    (∀ x, fulfilled x) ∧ (¬ obeys firstFall ∧ judged firstFall ∧ fulfilled firstFall) ∧ ¬ (∀ x, fulfilled x → obeys x) := by
  have order := reward_or_judgment_fulfils_the_order obeys rewarded judged fulfilled good evil byGood aboutEvil
  exact ⟨order,⟨voluntary,evil firstFall voluntary,order firstFall⟩,fun all => voluntary (all firstFall (order firstFall))⟩

/-- II.24. Augustine distinguishes the possession of aid, culpable loss, and sustained willing. If the latter had been present with the original aid, Adam would have persevered. SCTA pl-l2d24c1-d1e121, pl-l2d24c1-d1e126, pl-l2d24c1-d1e132. SCTA pl-l2d24c1-d1e129. -/
theorem the_aid_without_which_the_first_human_could_not_stand_does_not_by_itself_supply_the_willing_that_would_have_issued_in_perseverance {Person : Type}
    (adam : Person)
    (aided canStay wantsToStay continues falls culpable : Person → Prop)
    (failed : falls adam ∧ culpable adam)
    (excludes : ∀ p, falls p → ¬ continues p)
    (attributable : ∀ p, culpable p → canStay p)
    (necessary : ∀ p, canStay p → aided p)
    (original : ∀ p, aided p → wantsToStay p → continues p) :
    (aided adam ∧ canStay adam ∧ ¬ wantsToStay adam) ∧ (∀ p, ¬ aided p → ¬ culpable p) ∧ ¬ (∀ p, aided p → wantsToStay p) := by
  have able := attributable adam failed.2
  have help := necessary adam able
  have unwilling : ¬ wantsToStay adam := fun willing => excludes adam failed.1 (original adam help willing)
  exact ⟨⟨help,able,unwilling⟩,(fun p missing fault => missing (necessary p (attributable p fault))),fun all => unwilling (all adam help)⟩

/-- II.24. Augustine predicates merit of the holy angels’ perseverance; Lombard denies merit of simply not having fallen, for no internal occasion inclines them to the evil they avoid. The two descriptions cannot be substituted indiscriminately. The later fallen case allows merit when an internal incentive is actually resisted. SCTA pl-l2d24c1-d1e145. -/
theorem the_original_resistance_compared_with_the_angels_has_distinct_rewards_under_perseverance_and_under_the_mere_absence_of_a_fall {Case Ground : Type}
    (angel struggle : Case)
    (bareAvoidance perseveringWill : Ground)
    (resists inclined escapes creditedForPersevering : Case → Prop)
    (credited : Case → Ground → Prop)
    (innocent : ¬ inclined angel)
    (angelStands : resists angel)
    (awardNeedsOccasion : ∀ x, credited x bareAvoidance → inclined x)
    (escapesPenalty : ∀ x, resists x → escapes x)
    (augustine : creditedForPersevering angel)
    (positive : ∀ x, creditedForPersevering x → credited x perseveringWill)
    (laterCase : resists struggle ∧ credited struggle bareAvoidance) :
    (escapes angel ∧ ¬ credited angel bareAvoidance ∧ credited angel perseveringWill) ∧ bareAvoidance ≠ perseveringWill ∧ (inclined struggle ∧ ¬ (∀ x, resists x → credited x bareAvoidance)) := by
  have earlier := avoiding_punishment_by_resistance_does_not_always_merit_a_reward angel resists inclined (fun x => credited x bareAvoidance) escapes innocent angelStands awardNeedsOccasion escapesPenalty
  have no : ¬ credited angel bareAvoidance := fun h => innocent (awardNeedsOccasion angel h)
  have yes := positive angel augustine
  exact ⟨⟨earlier.1,no,yes⟩,(fun same => no (same ▸ yes)),awardNeedsOccasion struggle laterCase.2,earlier.2⟩

/-- II.24. The help described in chapter 2 comprises uncorrupted choice, initial uprightness and the unimpaired vigor of the natural powers. Its sufficiency for remaining does not give the further aid required for merit. SCTA pl-l2d24c1-d1e111. SCTA pl-l2d24c2-d1e111. -/
theorem the_integrity_of_the_original_faculties_can_supply_the_ability_to_live_without_sin_without_supplying_meritorious_advance {Stage : Type}
    (original : Stage)
    (freeFromCorruption upright sound vigorous stands resists advances merits further : Stage → Prop)
    (gifts : freeFromCorruption original ∧ upright original ∧ sound original ∧ vigorous original)
    (intact : ∀ s, freeFromCorruption s → upright s → sound s → vigorous s → stands s)
    (alone : ¬ further original)
    (addition : ∀ s, advances s → further s)
    (merit : ∀ s, merits s → advances s)
    (resistance : ∀ s, stands s → resists s) :
    (stands original ∧ resists original ∧ ¬ advances original ∧ ¬ merits original) ∧ ¬ (∀ s, freeFromCorruption s → upright s → sound s → vigorous s → merits s) := by
  have stable := intact original gifts.1 gifts.2.1 gifts.2.2.1 gifts.2.2.2
  have result := original_aid_allows_resistance_without_meriting_further_grace original stands advances further merits resists stable alone addition merit resistance
  exact ⟨⟨stable,result.1,(fun advance => alone (addition original advance)),result.2⟩,fun all => result.2 (all original gifts.1 gifts.2.1 gifts.2.2.1 gifts.2.2.2)⟩

/-- II.24. The outer human being includes the life and sensing that animate the body, not only bodily matter. Properly rational practical activity is interior despite its governance of temporal things. SCTA pl-l2d24c4-d1e108, pl-l2d24c5-d1e108. SCTA pl-l2d24c4-d1e113. -/
theorem the_presence_of_a_living_sensitive_operation_outside_the_inner_man_and_a_practical_rational_operation_inside_mark_two_different_boundaries {Operation : Type}
    (sensation practical contemplation : Operation)
    (sharedWithBeasts bodilyMatter outside rational attendsTemporal attendsEternal : Operation → Prop)
    (life : sharedWithBeasts sensation ∧ ¬ bodilyMatter sensation)
    (action : rational practical ∧ attendsTemporal practical)
    (vision : rational contemplation ∧ attendsEternal contemplation)
    (boundary : ∀ x, outside x ↔ sharedWithBeasts x)
    (proper : ∀ x, rational x → ¬ sharedWithBeasts x) :
    (outside sensation ∧ ¬ bodilyMatter sensation) ∧ (attendsTemporal practical ∧ ¬ outside practical) ∧ (attendsEternal contemplation ∧ ¬ outside contemplation) ∧ ¬ (∀ x, outside x ↔ bodilyMatter x) := by
  have exterior := (boundary sensation).2 life.1
  have inside : ∀ x, rational x → ¬ outside x := fun x r o => proper x r ((boundary x).1 o)
  exact ⟨⟨exterior,life.2⟩,⟨action.2,inside practical action.1⟩,⟨vision.2,inside contemplation vision.1⟩,fun all => life.2 ((all sensation).1 exterior)⟩

/-- II.24. The creation of a helpmeet supplies a reason for deriving practical government from the same rational mind rather than from a power shared with beasts. The Master also reads the covering in 1 Corinthians under the distinct offices. SCTA pl-l2d24c8-d1e105, pl-l2d24c8-d1e113. SCTA pl-l2d24c8-d1e108. -/
theorem the_helper_for_temporal_government_shares_the_rational_mind_while_its_office_and_its_sign_of_subjection_differ {Office Mind : Type}
    (higher lower : Office)
    (bearer : Office → Mind)
    (eternal governsTemporals rational sharedWithBeasts suitable oughtGovern oughtObey coveredInImage : Office → Prop)
    (one : bearer higher = bearer lower)
    (view : eternal higher)
    (practical : ¬ eternal lower ∧ governsTemporals lower ∧ rational lower)
    (qualification : ∀ p, suitable p ↔ rational p ∧ governsTemporals p)
    (animal : ∀ p, sharedWithBeasts p → ¬ rational p)
    (ranking : oughtGovern higher ∧ oughtObey lower)
    (covering : ∀ p, (oughtGovern p → ¬ coveredInImage p) ∧ (oughtObey p → coveredInImage p)) :
    (higher ≠ lower ∧ bearer higher = bearer lower) ∧ (suitable lower ∧ ¬ sharedWithBeasts lower) ∧ (∀ p, sharedWithBeasts p → ¬ suitable p) ∧ (¬ coveredInImage higher ∧ coveredInImage lower) := by
  have oneMind := distinct_offices_of_one_reason_do_not_require_two_rational_souls higher lower bearer eternal one view practical.1
  have eligible := (qualification lower).2 ⟨practical.2.2,practical.2.1⟩
  exact ⟨oneMind,⟨eligible,(fun animalPart => animal lower animalPart practical.2.2)⟩,(fun p sh good => animal p sh ((qualification p).1 good).1),(covering higher).1 ranking.1,(covering lower).2 ranking.2⟩

/-- II.24. Higher reason can restrain the execution of an act and still fail its obligation to check prolonged inward delight. Its consent in this qualified sense is distinct from a decision to act. SCTA pl-l2d24c10-d1e105, pl-l2d24c12-d1e117, pl-l2d24c12-d1e122. SCTA pl-l2d24c12-d1e108. -/
theorem preventing_execution_and_failing_to_restrain_voluntary_delight_are_different_exercises_of_the_higher_offices_authority {Episode : Type}
    (prompt lingering : Episode)
    (blocksExecution rejectsAtOnce voluntaryDelight owesRestraint defectiveRestraint plansDeed grave venial : Episode → Prop)
    (first : blocksExecution prompt ∧ rejectsAtOnce prompt)
    (second : blocksExecution lingering ∧ voluntaryDelight lingering ∧ owesRestraint lingering)
    (restriction : ∀ e, blocksExecution e → ¬ plansDeed e)
    (immediate : ∀ e, rejectsAtOnce e → venial e)
    (shortfall : ∀ e, owesRestraint e → voluntaryDelight e → defectiveRestraint e)
    (culpability : ∀ e, defectiveRestraint e → grave e) :
    (venial prompt ∧ ¬ plansDeed prompt) ∧ (defectiveRestraint lingering ∧ grave lingering ∧ ¬ plansDeed lingering) ∧ ¬ (∀ e, blocksExecution e → ¬ defectiveRestraint e) := by
  have neglect := shortfall lingering second.2.2 second.2.1
  exact ⟨⟨immediate prompt first.2,restriction prompt first.1⟩,⟨neglect,culpability lingering neglect,restriction lingering second.1⟩,fun all => all lingering second.1 neglect⟩

/-- II.24. The duty to guard paradise and the closed garden of the Song illustrate exclusion of persuasion. Augustine distinguishes access by suggestion, desire which is stirred, and acceptance in reason. SCTA pl-l2d24c12-d1e125. -/
theorem the_closed_garden_and_the_moved_appetite_exclude_an_inference_from_inward_suggestion_to_an_already_accepted_temptation {Episode : Type}
    (guarded assented : Episode)
    (suggested stirred guards admits rationallyAssents expelled remainsBlessed : Episode → Prop)
    (first : guards guarded ∧ suggested guarded)
    (defense : ∀ e, guards e → ¬ admits e)
    (second : rationallyAssents assented)
    (acceptance : ∀ e, rationallyAssents e → admits e)
    (necessary : ∀ e, rationallyAssents e → stirred e)
    (loss : ∀ e, rationallyAssents e → expelled e)
    (paradise : ∀ e, expelled e → ¬ remainsBlessed e) :
    (suggested guarded ∧ ¬ admits guarded ∧ ¬ rationallyAssents guarded) ∧ (stirred assented ∧ admits assented ∧ ¬ guards assented ∧ ¬ remainsBlessed assented) ∧ ¬ (∀ e, suggested e → rationallyAssents e) := by
  have shut := defense guarded first.1
  have no : ¬ rationallyAssents guarded := fun assents => shut (acceptance guarded assents)
  have received := acceptance assented second
  exact ⟨⟨first.2,shut,no⟩,⟨necessary assented second,received,(fun watch => defense assented watch received),paradise assented (loss assented second)⟩,fun all => no (all guarded first.2)⟩

/-- II.24. The full determination to act if the opportunity comes is already grave and imputable. Actual completion still needs the outward opportunity. SCTA pl-l2d24c12-d1e122, pl-l2d24c12-d1e125. SCTA pl-l2d24c11-d1e105. -/
theorem readiness_to_act_as_soon_as_the_opportunity_is_present_can_be_imputable_before_the_essential_outward_condition_is_met {Act : Type}
    (resolved : Act)
    (ready higherAssents grave imputed opportunity performs : Act → Prop)
    (intention : ready resolved)
    (decision : ∀ a, ready a → higherAssents a)
    (weight : ∀ a, higherAssents a → grave a)
    (account : ∀ a, higherAssents a → imputed a)
    (obstacle : ¬ opportunity resolved)
    (requiresOpening : ∀ a, performs a → opportunity a) :
    (higherAssents resolved ∧ grave resolved ∧ imputed resolved ∧ ¬ performs resolved) ∧ (∃ a, ready a ∧ ¬ performs a) ∧ ¬ (∀ a, imputed a → performs a) := by
  have separated := full_consent_can_precede_external_execution resolved ready opportunity performs intention obstacle requiresOpening
  have yes := decision resolved intention
  have no : ¬ performs resolved := fun deed => obstacle (requiresOpening resolved deed)
  exact ⟨⟨yes,weight resolved yes,account resolved yes,no⟩,separated,fun all => no (all resolved (account resolved yes))⟩

/-- II.24. The first step not common to animals marks the beginning of reason in the ordered consideration of human operations. This is an order of examination; the Master need not posit a chronological interval in development. SCTA pl-l2d24c4-d1e108. -/
theorem the_first_operation_in_the_ascent_that_is_not_shared_with_animals_is_also_the_first_properly_rational_operation {Step : Type}
    (firstDistinct : Step)
    (earlier : Step → Step → Prop)
    (common rational sensitive : Step → Prop)
    (first : ¬ common firstDistinct)
    (before : ∀ s, earlier s firstDistinct → common s)
    (classification : ∀ s, rational s ↔ ¬ common s)
    (outerRule : ∀ s, common s → sensitive s) :
    rational firstDistinct ∧ (∀ s, earlier s firstDistinct → sensitive s ∧ ¬ rational s) ∧ ¬ (∃ s, earlier s firstDistinct ∧ rational s) := by
  have preceding : ∀ s, earlier s firstDistinct → sensitive s ∧ ¬ rational s := by
    intro s prior
    have shared := before s prior
    exact ⟨outerRule s shared,fun r => ((classification s).1 r) shared⟩
  exact ⟨(classification firstDistinct).2 first,preceding,fun ⟨s,prior,r⟩ => (preceding s prior).2 r⟩

/-- II.24. The objection chains original standing to resistance, merit and advance. The Master accepts the first and final links but rejects the intervening universal in the untempted interior state. SCTA pl-l2d24c1-d1e142. -/
theorem the_objection_from_resistance_to_meritorious_progress_fails_at_the_claim_that_every_resistance_is_a_merit {Stage : Type}
    (initial : Stage)
    (stands advances further merits resists : Stage → Prop)
    (initialStanding : stands initial)
    (alone : ¬ further initial)
    (added : ∀ s, advances s → further s)
    (merit : ∀ s, merits s → advances s)
    (resistance : ∀ s, stands s → resists s) :
    ((∀ s, resists s → merits s) → advances initial) ∧ resists initial ∧ ¬ advances initial ∧ ¬ (∀ s, resists s → merits s) := by
  have prior := original_aid_allows_resistance_without_meriting_further_grace initial stands advances further merits resists initialStanding alone added merit resistance
  exact ⟨(fun major => merit initial (major initial prior.1)),prior.1,(fun progress => alone (added initial progress)),fun major => prior.2 (major initial prior.1)⟩

/-- II.24. The Garden sequence supplies the two links behind the allegory. The lower office can accept the first suggestion while the higher office refuses the deed. SCTA pl-l2d24c6-d1e108, pl-l2d24c7-d1e105, pl-l2d24c8-d1e113. SCTA pl-l2d24c9-d1e111. -/
theorem the_two_exchanges_in_the_garden_can_be_read_as_two_offers_of_temptation_without_making_the_second_consent_inevitable {Role Office Episode : Type}
    (serpent woman man : Role)
    (sense lower higher : Office)
    (episode : Episode)
    (signifies : Role → Office)
    (offers : Role → Role → Prop)
    (inwardOffer : Office → Office → Prop)
    (accepts : Office → Episode → Prop)
    (figures : signifies serpent = sense ∧ signifies woman = lower ∧ signifies man = higher)
    (history : offers serpent woman ∧ offers woman man)
    (analogy : ∀ p q, offers p q → inwardOffer (signifies p) (signifies q))
    (oneAlone : accepts lower episode ∧ ¬ accepts higher episode) :
    (inwardOffer sense lower ∧ inwardOffer lower higher) ∧ (accepts lower episode ∧ ¬ accepts higher episode) ∧ ¬ (∀ x y e, inwardOffer x y → accepts x e → accepts y e) := by
  have first := analogy serpent woman history.1
  have second := analogy woman man history.2
  rw [figures.1,figures.2.1] at first
  rw [figures.2.1,figures.2.2] at second
  exact ⟨⟨first,second⟩,oneAlone,fun inevitable => oneAlone.2 (inevitable lower higher episode second oneAlone.1)⟩

/-- II.24. Augustine states the consequence unless the Mediator grants remission. The duty to pray and the lesser gravity of inward indulgence do not distribute a single human person into two separately liable subjects. The two directions concerning pardon are distinguished. SCTA pl-l2d24c12-d1e122. -/
theorem unless_the_mediators_grace_remits_the_chosen_inward_fault_the_consequence_attaches_to_the_whole_unpardoned_person {Person Episode : Type}
    (agent : Person)
    (thought : Episode)
    (chosen makesPlan : Episode → Prop)
    (belongsTo : Episode → Person)
    (pardoned liable : Person → Prop)
    (fault : chosen thought ∧ ¬ makesPlan thought)
    (subject : belongsTo thought = agent)
    (unlessRemitted : ∀ e, chosen e → ¬ pardoned (belongsTo e) → liable (belongsTo e))
    (release : ∀ p, pardoned p → ¬ liable p) :
    (¬ pardoned agent → liable agent) ∧ (pardoned agent → ¬ liable agent) ∧ (¬ liable agent ↔ pardoned agent) ∧ ¬ (∀ e, chosen e → makesPlan e) := by
  classical
  have unpaid : ¬ pardoned agent → liable agent := by
    intro absent
    rw [← subject] at absent ⊢
    exact unlessRemitted thought fault.1 absent
  have restore : ¬ liable agent → pardoned agent := fun free => by
    by_contra absent
    exact free (unpaid absent)
  exact ⟨unpaid,release agent,⟨restore,release agent⟩,fun all => fault.2 (all thought fault.1)⟩

/-- II.24. The original power for good and evil treats the alternatives as open while assigning unequal consequences to their exercises. Both paired terms of Augustine’s shorter saying are retained. SCTA pl-l2d24c1-d1e118. -/
theorem two_open_alternatives_in_the_original_will_do_not_make_either_exercise_its_own_opposite_or_leave_their_outcomes_indifferent {Choice : Type}
    (goodPath evilPath : Choice)
    (openToAdam goodVolition evilVolition fruitful punished : Choice → Prop)
    (alternatives : openToAdam goodPath ∧ goodVolition goodPath ∧ openToAdam evilPath ∧ evilVolition evilPath)
    (opposed : ∀ x, goodVolition x → ¬ evilVolition x)
    (consequences : ∀ x, (goodVolition x → fruitful x) ∧ (evilVolition x → punished x)) :
    (goodPath ≠ evilPath ∧ (openToAdam goodPath ∧ fruitful goodPath) ∧ (openToAdam evilPath ∧ punished evilPath)) ∧ ¬ (∀ x, openToAdam x → goodVolition x) := by
  have contrary := opposed goodPath alternatives.2.1
  have distinct : goodPath ≠ evilPath := fun same => contrary (same ▸ alternatives.2.2.2)
  exact ⟨⟨distinct,⟨alternatives.1,(consequences goodPath).1 alternatives.2.1⟩,alternatives.2.2.1,(consequences evilPath).2 alternatives.2.2.2⟩,fun all => opposed evilPath (all evilPath alternatives.2.2.1) alternatives.2.2.2⟩

end Lombard
