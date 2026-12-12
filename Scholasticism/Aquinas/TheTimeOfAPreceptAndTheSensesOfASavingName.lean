import Scholasticism.Aquinas.MoralCeremonialObligation
import Scholasticism.Aquinas.TheTwoSensesOfHeavenAndTheTwoWitnessesAtBethlehem

namespace Aquinas.TheTimeOfAPreceptAndTheSensesOfASavingName

/-- III.37.1, arg. 1. The objector dates the fulfillment of the Abrahamic sign at the birth of the promised seed. Given that dating the rule from I–II.103 on professing as future something already fulfilled applies. The reply disputes which event fulfills this sign. -/
theorem the_rule_ending_anticipatory_figures_would_apply_at_the_nativity_only_if_the_signs_proper_content_were_already_fulfilled
    {R : Type}
    (rite : R)
    (anticipates appropriateAfter appropriateAtBirth : R → Prop)
    (sign : anticipates rite)
    (truth : ∀ r, appropriateAfter r → ¬ anticipates r)
    (date : appropriateAtBirth rite → appropriateAfter rite) :
    ¬ appropriateAtBirth rite := fun apt => Aquinas.MoralCeremonialObligation.a_sign_of_future_fulfillment_ceases_to_fit_once_fulfilled anticipates appropriateAfter rite sign truth (date apt)

/-- III.37.1, ad 1. The reply identifies the signified reality as release from the old generation through the Passion. If the institution retains its standing before that fulfillment and the Nativity precedes the Passion, the law applies at the earlier time. -/
theorem dating_the_fulfillment_of_the_figure_to_the_passion_leaves_a_precept_still_in_force_at_the_earlier_birth
    {T : Type}
    (birth passion : T)
    (before : T → T → Prop)
    (inForce : T → Prop)
    (chronology : before birth passion)
    (figure : ∀ t, before t passion → inForce t) :
    inForce birth ∧ (∃ t, before t passion ∧ inForce t) := ⟨figure _ chronology,⟨birth,chronology,figure _ chronology⟩⟩

/-- III.37.1, arg. 2. The objector joins Christ’s example in John 13 with Paul’s words in Galatians 5. Its negative conclusion treats the exact outward act as what every imitator must perform under a subsequent law. -/
theorem an_inference_from_christian_nonobservance_to_what_christ_should_have_done_requires_imitation_of_the_identical_outward_act
    {A : Type}
    (circumcision : A)
    (fittingForChrist obligatoryNow : A → Prop)
    (paul : ¬ obligatoryNow circumcision)
    (literalImitation : ∀ a, fittingForChrist a → obligatoryNow a) :
    ¬ fittingForChrist circumcision := fun model => paul (literalImitation _ model)

/-- III.37.1, ad 2. Aquinas identifies the example as keeping the command in force at the time. The same relation between obedience and present command permits a rite to be fitting when prescribed and no longer required at another time. -/
theorem the_same_rule_of_obedience_can_select_different_outward_acts_when_precepts_are_indexed_to_time
    {T A : Type}
    (thenTime now : T)
    (rite : A)
    (prescribed fittingObedience : T → A → Prop)
    (former : prescribed thenTime rite)
    (present : ¬ prescribed now rite)
    (imitation : ∀ t a, fittingObedience t a ↔ prescribed t a) :
    (fittingObedience thenTime rite ∧ ¬ fittingObedience now rite) ∧ thenTime ≠ now := by
  have initial := (imitation _ _).mpr former
  have later : ¬ fittingObedience now rite := fun act => present ((imitation _ _).mp act)
  exact ⟨⟨initial,later⟩,fun eq => present (eq ▸ former)⟩

/-- III.37.1, arg. 3. The objection invokes the rite’s association with original sin and Christ’s innocence. It treats receiving it as evidence of the recipient’s personal need for remission. -/
theorem a_remedial_end_would_exclude_christ_from_receiving_the_rite_only_if_every_recipient_needed_its_remedy_personally
    {P : Type}
    (christ : P)
    (receives needsRemission : P → Prop)
    (innocence : ¬ needsRemission christ)
    (universal : ∀ p, receives p → needsRemission p) :
    ¬ receives christ := fun act => innocence (universal _ act)

/-- III.37.1, ad 3. The reply compares Christ’s willing reception of a rite associated with sin to the earlier distinction about voluntarily accepting death. III.37.1’s principle supplies obedience without a personal need of remission. The further intention is liberation of others. -/
theorem christs_voluntary_observance_can_exemplify_obedience_and_serve_others_without_permitting_an_inference_to_personal_original_sin
    {P : Type}
    (christ : P)
    (receives needs exemplifies servesOthers : P → Prop)
    (event : receives christ)
    (innocent : ¬ needs christ)
    (model : ∀ p, receives p → exemplifies p)
    (purpose : servesOthers christ) :
    ((exemplifies christ ∧ ¬ needs christ) ∧ servesOthers christ) ∧ ¬ (∀ p, receives p → needs p) := ⟨⟨Aquinas.Tertia.voluntary_observance_can_model_obedience_without_a_personal_need_for_remission P christ receives needs exemplifies event innocent model,purpose⟩,fun all => innocent (all _ event)⟩

/-- III.37.1, s. c.. Luke 2:21 gives the event and its day. This is the scriptural evidence prior to the question of why it was fitting for a person without original sin. -/
theorem lukes_report_furnishes_an_instance_of_the_rite_at_the_eighth_day
    {P : Type}
    (child : P)
    (receivedOn : P → Nat → Prop)
    (luke : receivedOn child 8) :
    (∃ p, receivedOn p 8) ∧ ¬ (∀ p, ¬ receivedOn p 8) := ⟨⟨child,luke⟩,fun none => none _ luke⟩

/-- III.37.2, arg. 1. The objector sets Jesus beside Emmanuel, the titles in Isaiah 8 and 9, and the Branch or Dayspring of Zechariah 6. Inferring an incompatibility requires every predicted title to coincide in wording with the given personal name. -/
theorem prophetic_titles_different_from_jesus_exclude_that_given_name_only_if_every_title_must_be_the_one_literal_name
    {N : Type}
    (jesus emmanuel : N)
    (prophetic : N → Prop)
    (givenName : N)
    (isaiah : prophetic emmanuel)
    (difference : jesus ≠ emmanuel)
    (identity : ∀ n, prophetic n → givenName = n) :
    givenName ≠ jesus := fun eq => difference (eq.symm.trans (identity _ isaiah))

/-- III.37.2, ad 1. Aquinas assigns Emmanuel to the cause of salvation in the union of God with us and Prince of Peace to its consummation. Two distinct titles may therefore refer to one saving work under distinct descriptions. -/
theorem prophetic_titles_can_name_different_grounds_of_one_salvation_without_being_identical_in_wording
    {N W : Type}
    (emmanuel peace : N)
    (salvation : W)
    (namesCause namesEnd : N → W → Prop)
    (first : namesCause emmanuel salvation)
    (last : namesEnd peace salvation)
    (titles : emmanuel ≠ peace) :
    ∃ a b w, a ≠ b ∧ namesCause a w ∧ namesEnd b w := ⟨emmanuel,peace,salvation,titles,first,last⟩

/-- III.37.2, arg. 2. The objector invokes the genealogy in Luke to show an earlier instance of Jesus. If new means that nobody bore the form before, that earlier bearer suffices to deny novelty in precisely this sense. -/
theorem earlier_bearers_of_the_name_jesus_disprove_novelty_of_the_word_form
    {P : Type}
    (predecessor : P)
    (boreJesusBefore : P → Prop)
    (newWordForm : Prop)
    (genealogy : boreJesusBefore predecessor)
    (novelty : newWordForm → ¬ (∃ p, boreJesusBefore p)) :
    ¬ newWordForm := fun new => novelty new ⟨predecessor,genealogy⟩

/-- III.37.2, ad 2. The reply distinguishes previous persons called Jesus who furnished some temporal rescue and Christ’s universal spiritual salvation. Prior use of the same word therefore does not refute the novelty of the stated ground in Christ. -/
theorem a_name_already_used_for_particular_temporal_deliverance_can_have_a_unique_universal_spiritual_reference
    {P : Type}
    (earlier christ : P)
    (namedJesus temporalRescue universalSpiritual : P → Prop)
    (previous : namedJesus earlier ∧ temporalRescue earlier ∧ ¬ universalSpiritual earlier)
    (word : namedJesus christ ∧ universalSpiritual christ) :
    (∃ p, namedJesus p ∧ universalSpiritual p) ∧ ¬ (∀ p, namedJesus p → universalSpiritual p) := ⟨⟨christ,word⟩,fun rule => previous.2.2 (rule _ previous.1)⟩

/-- III.37.2, arg. 3. Romans 4 supplies beneficiaries outside the circumcision. The objection must assume that imposition of a name during a rite restricts its meaning to those undergoing that rite. -/
theorem the_universal_scope_of_salvation_would_exclude_naming_at_circumcision_only_if_the_occasion_narrowed_the_scope_of_the_name
    {P : Type}
    (outsider : P)
    (benefits circumcised : P → Prop)
    (nameGivenAtRite : Prop)
    (paul : benefits outsider ∧ ¬ circumcised outsider)
    (restriction : nameGivenAtRite → ∀ p, benefits p → circumcised p) :
    ¬ nameGivenAtRite := fun occasion => paul.2 (restriction occasion _ paul.1)

/-- III.37.2, ad 3. Aquinas connects the custom of giving the name on that day with Abraham’s name and the command in Genesis 17. The occasion for imposing a name is compatible with a saving work extending to someone outside that rite. -/
theorem a_custom_fixing_the_day_of_naming_does_not_determine_the_scope_of_the_work_the_name_signifies
    {P : Type}
    (outsider : P)
    (benefits circumcised : P → Prop)
    (namingOnRitualDay : Prop)
    (custom : namingOnRitualDay)
    (scope : benefits outsider ∧ ¬ circumcised outsider) :
    namingOnRitualDay ∧ ¬ (∀ p, benefits p → circumcised p) := ⟨custom,fun rule => scope.2 (rule _ scope.1)⟩

/-- III.37.2, s. c.. Luke 2:21 supplies a shared event and the name given. This testimony joins two acts at one time and leaves their semantic connection for the reply. -/
theorem luke_reports_the_name_jesus_at_the_same_eighth_day_occasion_as_the_rite
    {P N : Type}
    (child : P)
    (jesus : N)
    (receivesOn : P → Nat → Prop)
    (namedOn : P → N → Nat → Prop)
    (rite : receivesOn child 8)
    (naming : namedOn child jesus 8) :
    ∃ day, receivesOn child day ∧ namedOn child jesus day := ⟨8,rite,naming⟩

end Aquinas.TheTimeOfAPreceptAndTheSensesOfASavingName
