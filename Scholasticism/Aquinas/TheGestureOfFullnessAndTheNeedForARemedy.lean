import Scholasticism.Aquinas.TheFormOfAbsolutionAndTheAuthorityOfTheKeys

namespace Aquinas.TheGestureOfFullnessAndTheNeedForARemedy

/-- III.84.4, arg. 1. The objection carries the laying on of hands in Mark 16 across the analogy between sickness of body and fault of soul. -/
theorem extending_the_gesture_of_healing_in_mark_to_every_kind_of_sickness_would_include_the_spiritually_sick
    {P : Type}
    (penitent : P)
    (spiritualIllness sickInBroadSense needsHands : P → Prop)
    (caseGiven : spiritualIllness penitent)
    (analogy : ∀ p, spiritualIllness p → sickInBroadSense p)
    (unrestricted : ∀ p, sickInBroadSense p → needsHands p) :
    needsHands penitent := unrestricted _ (analogy _ caseGiven)

/-- III.84.4, ad 1. Aquinas distinguishes the miraculous touch, illustrated in Mark 6 and Matthew 8, from a gesture required for sacramental efficacy. One can recognize a bodily healing by touch while reserving the sacramental question. -/
theorem a_touch_that_heals_bodily_illness_serves_as_a_miraculous_sign_without_imposing_that_gesture_as_a_condition_of_every_sacrament
    {E : Type}
    (contact : E)
    (bodilyHealing miraculous sacramental imposition : E → Prop)
    (healing : bodilyHealing contact ∧ imposition contact)
    (purpose : ∀ e, bodilyHealing e → miraculous e)
    (distinction : ¬ sacramental contact) :
    (miraculous contact ∧ imposition contact) ∧ ¬ (∀ e, imposition e → sacramental e) := ⟨⟨purpose _ healing.1,healing.2⟩,fun h => distinction (h _ healing.2)⟩

/-- III.84.4, arg. 2. Psalm 50 asks for restoration of the spirit. Acts 8 recounts reception by imposition of hands. The objection needs the gesture to accompany every reception of the Spirit. -/
theorem making_the_gesture_at_the_samaritan_reception_of_the_spirit_universal_would_apply_it_to_recovery_of_the_spirit_by_penance
    {R : Type}
    (penance : R)
    (restored receivesSpirit requiresHands : R → Prop)
    (prayer : restored penance)
    (impliesGift : ∀ r, restored r → receivesSpirit r)
    (allGifts : ∀ r, receivesSpirit r → requiresHands r) :
    requiresHands penance := allGifts _ (impliesGift _ prayer)

/-- III.84.4, ad 2. Receiving the Spirit and receiving the fullness marked by confirmation have different extensions. Aquinas adduces baptism as a case of the first without the gesture. -/
theorem baptism_is_a_counterexample_to_the_claim_that_every_reception_of_the_spirit_requires_imposition_of_hands
    {R : Type}
    (baptism confirmation : R)
    (receivesSpirit fullness requiresHands : R → Prop)
    (baptismalGift : receivesSpirit baptism ∧ ¬ requiresHands baptism)
    (confirmationGift : fullness confirmation)
    (gesture : ∀ r, fullness r → requiresHands r) :
    requiresHands confirmation ∧ ¬ (∀ r, receivesSpirit r → requiresHands r) := ⟨gesture _ confirmationGift,fun h => baptismalGift.2 (h _ baptismalGift.1)⟩

/-- III.84.4, arg. 3. The objection appeals to the conjunction of a washing and words in baptism. Carrying it over requires both a rule for all ministers and identification of the corresponding bodily act. -/
theorem the_analogy_with_baptism_would_require_a_gesture_if_every_sacramental_form_required_the_minister_to_apply_material
    {R : Type}
    (penance : R)
    (spokenForm externalAct hands : R → Prop)
    (words : spokenForm penance)
    (analogy : ∀ r, spokenForm r → externalAct r)
    (proposedAction : externalAct penance → hands penance) :
    hands penance := proposedAction (analogy _ words)

/-- III.84.4, ad 3. The minister applies water in baptism. Penance takes its matter from the penitent and reaches completion by ministerial words. An expressive sign of the cross is compatible with the absence of an indispensable extra gesture. -/
theorem requiring_an_external_application_from_the_minister_overlooks_the_penitents_own_acts_as_matter
    {R : Type}
    (penance baptism : R)
    (ministerApplies materialFromPenitent completedByWord : R → Prop)
    (water : ministerApplies baptism)
    (humanActs : materialFromPenitent penance)
    (completion : ∀ r, materialFromPenitent r → completedByWord r)
    (distinction : ¬ ministerApplies penance) :
    (ministerApplies baptism ∧ completedByWord penance) ∧ ¬ (∀ r, completedByWord r → ministerApplies r) := by
  have done := completion _ humanActs
  exact ⟨⟨water,done⟩,fun h => distinction (h _ done)⟩

/-- III.84.4, s. c.. The counterauthority compares Matthew 16 and John 20. Each grants an act of release without naming imposition of hands. The argument from the words depends on treating these commissions as sufficient for this condition. -/
theorem neither_of_the_two_gospel_commissions_about_release_specifies_the_gesture_as_a_condition
    {W : Type}
    (matthew john : W)
    (namesHands : W → Prop)
    (required : Prop)
    (texts : ¬ namesHands matthew ∧ ¬ namesHands john)
    (adequacy : required → namesHands matthew ∨ namesHands john) :
    ¬ required := fun h => (adequacy h).elim texts.1 texts.2

/-- III.84.4, co.. Aquinas associates the imposition with fullness in confirmation and ministerial office in orders, with 2 Timothy 1 as a witness. Its place in those rites supplies no universal obligation in a rite ordered to remission. -/
theorem a_gesture_required_to_signify_a_superabundant_gift_can_be_required_in_confirmation_while_remaining_unnecessary_for_remission
    {R : Type}
    (penance confirmation : R)
    (requiresHands fullerSign : R → Prop)
    (remission : ¬ fullerSign penance)
    (scope : ∀ r, requiresHands r → fullerSign r)
    (confirmed : requiresHands confirmation) :
    requiresHands confirmation ∧ ¬ requiresHands penance := ⟨confirmed,Aquinas.Tertia.a_gesture_denoting_a_fuller_gift_is_not_made_necessary_by_simple_remission R penance requiresHands fullerSign remission scope⟩

/-- III.84.5, arg. 1. The Psalm gloss encourages someone whose goodwill is intact, while 2 Corinthians makes salutary sorrow pertinent to repentance. Reading the encouragement as universally excluding sorrow produces the objection. -/
theorem the_gloss_about_good_will_would_remove_the_need_for_repentance_if_it_excluded_every_kind_of_sorrow_in_every_good_will
    {P : Type}
    (willing : P)
    (goodwill sorrow repents : P → Prop)
    (exampleGiven : goodwill willing)
    (unrestricted : ∀ p, goodwill p → ¬ sorrow p)
    (paul : ∀ p, repents p → sorrow p) :
    ¬ repents willing := fun h => unrestricted _ exampleGiven (paul _ h)

/-- III.84.5, ad 1. The answer distinguishes someone whose good will has continued from someone seeking restoration after a fault. The latter has a ground for sorrow about the past even if both now have good will. -/
theorem the_uninterrupted_good_will_of_the_psalm_gloss_and_the_restoration_of_a_previously_lost_will_are_different_cases
    {P : Type}
    (intact returning : P)
    (goodwill interrupted restored needsSorrow : P → Prop)
    (first : goodwill intact ∧ ¬ needsSorrow intact)
    (second : goodwill returning ∧ interrupted returning ∧ restored returning)
    (restoration : ∀ p, interrupted p → restored p → needsSorrow p) :
    (goodwill intact ∧ goodwill returning) ∧ (needsSorrow returning ∧ ¬ needsSorrow intact) := ⟨⟨first.1,second.1⟩,restoration _ second.2.1 second.2.2,first.2⟩

/-- III.84.5, arg. 2. Proverbs commends charity, mercy and faith with respect to faults. To use these texts against the necessity of repentance one needs a case of their presence without repentance. -/
theorem the_references_to_charity_faith_and_mercy_do_not_yield_a_case_without_penance_unless_their_joint_presence_without_it_is_possible
    {P : Type}
    (person : P)
    (charity faith mercy repents cleansed : P → Prop)
    (qualities : charity person ∧ faith person ∧ mercy person)
    (efficacy : ∀ p, charity p → faith p → mercy p → cleansed p)
    (separability : ¬ repents person) :
    ¬ (∀ p, cleansed p → repents p) := fun h => separability (h _ (efficacy _ qualities.1 qualities.2.1 qualities.2.2))

/-- III.84.5, ad 2. Charity grieves for an offended friend, faith seeks the efficacy of the Passion, and well-ordered mercy assists one’s own spiritual misery. Each implication is taken under the hypothesis of a fault already committed. -/
theorem after_a_fault_the_three_virtues_direct_the_person_toward_reconciliation_sacramental_help_and_the_remedy_of_ones_own_misery
    {P : Type}
    (person : P)
    (fallen charity faith mercy seeksFriend seeksChrist helpsOwnMisery : P → Prop)
    (fault : fallen person)
    (qualities : charity person ∧ faith person ∧ mercy person)
    (love : ∀ p, fallen p → charity p → seeksFriend p)
    (belief : ∀ p, fallen p → faith p → seeksChrist p)
    (compassion : ∀ p, fallen p → mercy p → helpsOwnMisery p) :
    seeksFriend person ∧ seeksChrist person ∧ helpsOwnMisery person := ⟨love _ fault qualities.1,belief _ fault qualities.2.1,compassion _ fault qualities.2.2⟩

/-- III.84.5, arg. 3. The objection uses a personal encounter in John 8 to test a proposed unrestricted necessity. The reply will distinguish the rite, interior repentance, and Christ’s power of excellence. -/
theorem the_pardon_in_john_eight_would_defeat_an_unqualified_necessity_if_exterior_administration_were_required_even_of_christ
    {P : Type}
    (woman : P)
    (forgiven receivedExterior : P → Prop)
    (encounter : forgiven woman)
    (noExterior : ¬ receivedExterior woman) :
    ¬ (∀ p, forgiven p → receivedExterior p) := fun all => noExterior (all _ encounter)

/-- III.84.5, ad 3. III.64.3 had used Luke 7 to distinguish an effect from exterior administration. The present reply applies that distinction to John 8 and adds that Christ moved this woman inwardly through grace. These are separate Gospel readings. -/
theorem the_exterior_rite_can_be_absent_in_christs_exceptional_pardon_while_an_interior_act_of_repentance_is_present
    {P : Type}
    (woman : P)
    (forgiven receivedExterior movedByGrace repents : P → Prop)
    (pardon : forgiven woman)
    (exceptionCase : ¬ receivedExterior woman)
    (motion : movedByGrace woman)
    (innerEffect : ∀ p, movedByGrace p → repents p) :
    (repents woman ∧ ¬ receivedExterior woman) ∧ ¬ (∀ p, forgiven p → receivedExterior p) := ⟨⟨innerEffect _ motion,exceptionCase⟩,Aquinas.TheInstitutorTheMinisterAndTheTwoModesOfChristsPower.the_remission_in_luke_seven_exhibits_a_sacramental_effect_given_without_the_exterior_rite woman forgiven receivedExterior pardon exceptionCase⟩

/-- III.84.5, s. c.. Jesus excludes escape while repentance is refused. Taking the contrapositive yields repentance as necessary to escape the destruction at issue. -/
theorem the_warning_in_luke_thirteen_yields_a_necessary_condition_of_escape_for_the_person_addressed
    {P : Type}
    (hearer : P)
    (repents perishes : P → Prop)
    (warning : ∀ p, ¬ repents p → perishes p)
    (escape : ¬ perishes hearer) :
    repents hearer := Classical.byContradiction (fun h => escape (warning _ h))

/-- III.84.5, co.. Aquinas reasons from James on the death engendered by sin and from the penitential prayer on the just who have no such loss. He takes as a theological premise the need for grace and the penitent’s cooperation in restoring a fallen person. -/
theorem the_necessity_of_cooperating_with_grace_after_a_fall_and_the_integrity_of_an_unfallen_person_have_different_hypotheses
    {P : Type}
    (fallen intact : P)
    (graveFault needsRemedy saved removal consents : P → Prop)
    (fault : graveFault fallen)
    (remedy : ∀ p, graveFault p → needsRemedy p)
    (preserved : ¬ needsRemedy intact)
    (recovery : saved fallen)
    (release : ∀ p, graveFault p → saved p → removal p)
    (cooperation : ∀ p, removal p → consents p) :
    (needsRemedy fallen ∧ ¬ (∀ p, needsRemedy p)) ∧ consents fallen := ⟨Aquinas.Tertia.a_remedy_can_be_necessary_under_a_condition_without_being_unconditionally_necessary P fallen intact graveFault needsRemedy fault remedy preserved,cooperation _ (release _ fault recovery)⟩

end Aquinas.TheGestureOfFullnessAndTheNeedForARemedy
