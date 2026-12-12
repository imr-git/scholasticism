import Scholasticism.Lombard.RemissionAndVisitationArguments
namespace Lombard

/-- II.34.2–3. SCTA pl-l2d34c2-d1e108, pl-l2d34c2-d1e111, pl-l2d34c3-d1e108, pl-l2d34c3-d1e111, pl-l2d34c3-d1e114. Firstness rules out an antecedent evil source without excluding later effects of the first evil will. -/
theorem the_first_fault_cannot_presuppose_a_prior_evil_cause {Reality : Type}
    (first : Reality)
    (causes prior : Reality → Reality → Prop)
    (evil : Reality → Prop)
    (priority : ∀ x, causes x first → prior x first)
    (firstness : ∀ x, prior x first → ¬ evil x) :
    ¬ (∃ x, causes x first ∧ evil x) := by
  rintro ⟨x, cause, fault⟩
  exact firstness x (priority x cause) fault

/-- II.34.4–5, developing the privation argument anticipated at II.32.7 §2. SCTA pl-l2d34c4-d1e108, pl-l2d34c4-d1e111, pl-l2d34c4-d1e116, pl-l2d34c4-d1e120, pl-l2d34c4-d1e123, pl-l2d34c4-d1e126, pl-l2d34c5-d1e108, pl-l2d34c5-d1e114, pl-l2d34c5-d1e118. A vice does not erase goodness as nature in a wicked human. -/
theorem a_privative_fault_requires_the_good_nature_of_the_one_who_is_wicked {Being : Type}
    (human : Being)
    (goodNature defective wicked : Being → Prop)
    (vice : wicked human)
    (corrupt : ∀ x, wicked x → defective x)
    (subject : ∀ x, defective x → goodNature x) :
    (goodNature human ∧ wicked human) ∧ ¬ (∀ x, wicked x → ¬ goodNature x) := by
  have natural := (a_defect_in_the_soul_presupposes_an_existing_good_subject human goodNature defective (corrupt human vice) subject).1
  exact ⟨⟨natural, vice⟩, fun all => all human vice natural⟩

/-- II.35.1–3. SCTA pl-l2d35c1-d1e111, pl-l2d35c1-d1e114, pl-l2d35c1-d1e118, pl-l2d35c3-d1e108, pl-l2d35c3-d1e120, pl-l2d35c3-d1e126, pl-l2d35c3-d1e144, pl-l2d35c3-d1e147, pl-l2d35c3-d1e150. Goodness of an act as a being supplies no inference to rectitude of its intention. -/
theorem the_reality_of_a_disordered_act_does_not_make_its_disorder_good {Act : Type}
    (transgression : Act)
    (existsAsAct goodAsBeing orderly culpable : Act → Prop)
    (occurs : existsAsAct transgression)
    (being : ∀ a, existsAsAct a → goodAsBeing a)
    (sin : culpable transgression)
    (fault : ∀ a, culpable a → ¬ orderly a) :
    (goodAsBeing transgression ∧ ¬ orderly transgression) ∧ ¬ (∀ a, goodAsBeing a → orderly a) := by
  have goodness := being transgression occurs
  have disorder := fault transgression sin
  exact ⟨⟨goodness, disorder⟩, fun all => disorder (all transgression goodness)⟩

/-- II.35.2 §11. SCTA pl-l2d35c3-d1e153, pl-l2d35c3-d1e156. The will’s contempt can supply positive fault where the words name a nonperformance. -/
theorem a_negative_description_of_omission_can_signify_a_real_culpable_choice {Person : Type}
    (refusing hindered : Person)
    (doesDuty contempt : Person → Prop)
    (omits : ¬ doesDuty refusing)
    (intent : contempt refusing)
    (hinderedOmission : ¬ doesDuty hindered)
    (innocent : ¬ contempt hindered) :
    (∃ p, ¬ doesDuty p ∧ contempt p) ∧ ¬ (∀ p, ¬ doesDuty p → contempt p) := by
  exact ⟨⟨refusing, omits, intent⟩, fun all => innocent (all hindered hinderedOmission)⟩

/-- II.35.4–6. SCTA pl-l2d35c5-d1e108. Withdrawal through sin is compatible with universal divine presence. -/
theorem withdrawal_from_an_omnipresent_creator_cannot_require_a_place_of_divine_absence {Person Place : Type}
    (sinner : Person)
    (place : Person → Place)
    (present : Place → Prop)
    (withdrawn : Person → Prop)
    (omnipresent : ∀ l, present l)
    (fault : withdrawn sinner) :
    present (place sinner) ∧ ¬ (∀ p, withdrawn p → ¬ present (place p)) := by
  exact ⟨omnipresent _, fun removal => removal sinner fault (omnipresent _)⟩

/-- II.35, SCTA pl-l2d35c3-d1e114. The argument expressly defines chance through an event outside providential governance. -/
theorem universal_providence_excludes_chance_in_the_sense_of_an_ungoverned_event {Event : Type}
    (chance temerary governed : Event → Prop)
    (accident : ∀ e, chance e → temerary e)
    (ungoverned : ∀ e, temerary e → ¬ governed e)
    (providence : ∀ e, governed e) :
    ¬ (∃ e, chance e) := by
  rintro ⟨e, h⟩
  exact ungoverned e (accident e h) (providence e)

/-- II.35 c.1 §2. Ambrose distinguishes making an act a breach of a command from personally violating it. SCTA pl-l2d35c1-d1e121. -/
theorem a_prohibition_necessary_for_transgression_does_not_make_the_lawgiver_the_transgressor {Person Act : Type}
    (lawgiver offender : Person)
    (act : Act)
    (forbids violates : Person → Act → Prop)
    (prohibited breach : Act → Prop)
    (legislation : forbids lawgiver act)
    (obedience : ¬ violates lawgiver act)
    (offense : violates offender act)
    (transgressed : breach act)
    (condition : ∀ a, breach a → prohibited a) :
    prohibited act ∧ lawgiver ≠ offender ∧ ¬ (∀ p a, forbids p a → violates p a) := by
  exact ⟨condition act transgressed, fun e => obedience (e ▸ offense), fun transfer => obedience (transfer lawgiver act legislation)⟩

/-- II.34. Lombard supplies existence and division into good or evil in addition to the absence of an earlier evil. SCTA pl-l2d34c2-d1e108. -/
theorem every_actual_cause_of_the_first_fault_is_good_under_the_stated_division {Reality : Type}
    (first : Reality)
    (causes prior : Reality → Reality → Prop)
    (good evil : Reality → Prop)
    (source : ∃ x, causes x first)
    (priority : ∀ x, causes x first → prior x first)
    (firstness : ∀ x, prior x first → ¬ evil x)
    (division : ∀ x, causes x first → good x ∨ evil x) :
    (∀ x, causes x first → good x) ∧ (∃ x, causes x first ∧ good x) := by
  have none := the_first_fault_cannot_presuppose_a_prior_evil_cause first causes prior evil priority firstness
  have positive : ∀ x, causes x first → good x := fun x h => (division x h).resolve_right (fun e => none ⟨x, h, e⟩)
  obtain ⟨x, h⟩ := source
  exact ⟨positive, x, h, positive x h⟩

/-- II.34. Lombard distinguishes a good initial subject from the defective will as a secondary evil cause. SCTA pl-l2d34c3-d1e114. -/
theorem the_first_fault_can_be_an_evil_cause_of_later_faults_without_having_an_evil_cause_itself {Reality : Type}
    (first later : Reality)
    (causes prior : Reality → Reality → Prop)
    (good evil : Reality → Prop)
    (source : ∃ x, causes x first)
    (priority : ∀ x, causes x first → prior x first)
    (firstness : ∀ x, prior x first → ¬ evil x)
    (division : ∀ x, causes x first → good x ∨ evil x)
    (defect : evil first)
    (fruit : causes first later) :
    (∃ x, causes x first ∧ good x) ∧ (∃ w, evil w ∧ causes w later) ∧ first ≠ later := by
  have initial := every_actual_cause_of_the_first_fault_is_good_under_the_stated_division first causes prior good evil source priority firstness division
  refine ⟨initial.2, ⟨first, defect, fruit⟩, ?_⟩
  intro same
  have selfCause : causes first first := same ▸ fruit
  exact firstness first (priority first selfCause) defect

/-- II.34. Augustine argues by contraposition from harm to loss, then distinguishes the surviving good of the subject. SCTA pl-l2d34c4-d1e116. -/
theorem corruption_that_harms_a_surviving_nature_distinguishes_a_lost_good_from_a_remaining_good {Good : Type}
    (heldBefore heldAfter : Good → Prop)
    (harm : Prop)
    (wound : harm)
    (harmless : (∀ g, heldBefore g → heldAfter g) → ¬ harm)
    (survival : ∃ g, heldAfter g) :
    ∃ lost remaining, heldBefore lost ∧ ¬ heldAfter lost ∧ heldAfter remaining ∧ lost ≠ remaining := by
  apply Classical.byContradiction
  intro noPair
  apply harmless _ wound
  intro g originally
  apply Classical.byContradiction
  intro missing
  obtain ⟨r, present⟩ := survival
  exact noPair ⟨g, r, originally, missing, present, fun eq => missing (eq ▸ present)⟩

/-- II.35. Brady c.1 §3 corresponds to the final paragraph of SCTA II.34 c.5. Lombard attributes the passage to Augustine. The argument on natural innocence is attested in Bede, On 1 John 3:4. SCTA pl-l2d34c5-d1e125. -/
theorem violation_of_natural_law_suffices_for_the_lawlessness_in_john_without_contempt_for_a_written_precept {Act Law : Type}
    (deed : Act)
    (natural written : Law)
    (divineLaw : Law → Prop)
    (violates : Act → Law → Prop)
    (lawless : Act → Prop)
    (naturalRule : divineLaw natural)
    (breach : violates deed natural)
    (noWrittenBreach : ¬ violates deed written)
    (criterion : ∀ a l, divineLaw l → violates a l → lawless a) :
    (∀ a, violates a natural → lawless a) ∧ (lawless deed ∧ ¬ violates deed written) ∧ ¬ (∀ a, lawless a → violates a written) := by
  have naturalCase : ∀ a, violates a natural → lawless a := fun a h => criterion a natural naturalRule h
  have fault := naturalCase deed breach
  exact ⟨naturalCase, ⟨fault, noWrittenBreach⟩, fun all => noWrittenBreach (all deed fault)⟩

/-- II.35. Augustine’s Quaestio 6 supplies the abbreviated argument from sensible or intelligible form through measure to some good. The supposed highest evil lacks every good. SCTA pl-l2d35c2-d1e111. -/
theorem a_supposed_highest_evil_cannot_be_a_bodily_or_an_incorporeal_positive_nature {Being Form Mode : Type}
    (actual bodily incorporeal whollyEvil : Being → Prop)
    (sensibleForm intelligibleForm : Being → Form → Prop)
    (measure : Being → Mode → Prop)
    (goodIn : Being → Mode → Prop)
    (division : ∀ b, actual b → bodily b ∨ incorporeal b)
    (sensible : ∀ b, bodily b → ∃ f, sensibleForm b f)
    (intelligible : ∀ b, incorporeal b → ∃ f, intelligibleForm b f)
    (measured : ∀ b f, sensibleForm b f ∨ intelligibleForm b f → ∃ m, measure b m)
    (goodness : ∀ b m, measure b m → goodIn b m)
    (privation : ∀ b, whollyEvil b → (∀ m, ¬ goodIn b m)) :
    (∀ b, actual b → ∃ m, goodIn b m) ∧ ¬ (∃ b, actual b ∧ whollyEvil b) := by
  have positive : ∀ b, actual b → ∃ m, goodIn b m := by
    intro b existsAsBeing
    have form : ∃ f, sensibleForm b f ∨ intelligibleForm b f := by
      rcases division b existsAsBeing with body | spirit
      · obtain ⟨f, found⟩ := sensible b body
        exact ⟨f, Or.inl found⟩
      · obtain ⟨f, found⟩ := intelligible b spirit
        exact ⟨f, Or.inr found⟩
    obtain ⟨f, given⟩ := form
    obtain ⟨m, bound⟩ := measured b f given
    exact ⟨m, goodness b m bound⟩
  refine ⟨positive, ?_⟩
  rintro ⟨b, isReal, evil⟩
  obtain ⟨m, good⟩ := positive b isReal
  exact privation b evil m good

/-- II.34. The same person has incompatible valuations only if the respect is held fixed. Having wickedness presupposes a good natural subject; the moral fault supplies a different respect. SCTA pl-l2d34c4-d1e126. -/
theorem the_wicked_person_is_good_as_human_and_evil_as_unjust_under_two_distinct_respects {Being Respect : Type}
    (human : Being)
    (nature iniquity : Respect)
    (goodNature defective wicked : Being → Prop)
    (good evil : Being → Respect → Prop)
    (vice : wicked human)
    (corrupt : ∀ x, wicked x → defective x)
    (subject : ∀ x, defective x → goodNature x)
    (natural : ∀ x, goodNature x → good x nature)
    (moral : ∀ x, wicked x → evil x iniquity)
    (opposites : ∀ x r, good x r → ¬ evil x r) :
    (good human nature ∧ evil human iniquity) ∧ (¬ evil human nature ∧ ¬ good human iniquity) ∧ nature ≠ iniquity := by
  have bearer := a_privative_fault_requires_the_good_nature_of_the_one_who_is_wicked human goodNature defective wicked vice corrupt subject
  have right := natural human bearer.1.1
  have wrong := moral human bearer.1.2
  have notEvil := opposites human nature right
  have notGood : ¬ good human iniquity := fun approval => opposites human iniquity approval wrong
  exact ⟨⟨right,wrong⟩,⟨notEvil,notGood⟩,fun same => notGood (same ▸ right)⟩

/-- II.34. Isaiah’s prohibition has to be tested against what the utterance praises or blames in the person. It condemns approving an injustice, such as adultery, or condemning humanity as such, while leaving a qualified judgment of the same person intact. SCTA pl-l2d34c5-d1e118. -/
theorem isaiahs_rebuke_applies_to_praising_the_fault_or_condemning_the_nature_while_the_qualified_twofold_judgment_escapes_it {Being Respect Judgment : Type}
    (human : Being)
    (nature iniquity : Respect)
    (goodNature defective wicked : Being → Prop)
    (good evil : Being → Respect → Prop)
    (honest : Judgment)
    (callsGood callsEvil : Judgment → Respect → Prop)
    (rebuked : Judgment → Prop)
    (vice : wicked human)
    (corrupt : ∀ x, wicked x → defective x)
    (subject : ∀ x, defective x → goodNature x)
    (natural : ∀ x, goodNature x → good x nature)
    (moral : ∀ x, wicked x → evil x iniquity)
    (opposites : ∀ x r, good x r → ¬ evil x r)
    (criterion : ∀ j, rebuked j ↔ (∃ r, (callsGood j r ∧ evil human r) ∨ (callsEvil j r ∧ good human r)))
    (rightPraise : ∀ r, callsGood honest r ↔ r = nature)
    (rightBlame : ∀ r, callsEvil honest r ↔ r = iniquity) :
    (callsGood honest nature ∧ callsEvil honest iniquity ∧ ¬ rebuked honest) ∧ (∀ j, callsGood j iniquity ∨ callsEvil j nature → rebuked j) := by
  have respects := the_wicked_person_is_good_as_human_and_evil_as_unjust_under_two_distinct_respects human nature iniquity goodNature defective wicked good evil vice corrupt subject natural moral opposites
  have clear : ¬ rebuked honest := by
    intro accused
    obtain ⟨r, approval | blame⟩ := (criterion honest).1 accused
    · have wrong : evil human nature := (rightPraise r).1 approval.1 ▸ approval.2
      exact respects.2.1.1 wrong
    · have wrong : good human iniquity := (rightBlame r).1 blame.1 ▸ blame.2
      exact respects.2.1.2 wrong
  refine ⟨⟨(rightPraise nature).2 rfl,(rightBlame iniquity).2 rfl,clear⟩,?_⟩
  intro j speech
  apply (criterion j).2
  rcases speech with approve | blame
  · exact ⟨iniquity,Or.inl ⟨approve,respects.1.2⟩⟩
  · exact ⟨nature,Or.inr ⟨blame,respects.1.1⟩⟩

/-- II.34. The dialecticians’ analogy with sweet and bitter or white and black tests two different quantifier orders. The same subject can satisfy separate qualified predicates without having a single respect in which the contraries coincide. SCTA pl-l2d34c5-d1e108. -/
theorem the_same_subject_can_receive_opposite_descriptions_without_instantiating_both_contraries_in_one_respect {Being Respect : Type}
    (human : Being)
    (nature iniquity : Respect)
    (goodNature defective wicked : Being → Prop)
    (good evil : Being → Respect → Prop)
    (vice : wicked human)
    (corrupt : ∀ x, wicked x → defective x)
    (subject : ∀ x, defective x → goodNature x)
    (natural : ∀ x, goodNature x → good x nature)
    (moral : ∀ x, wicked x → evil x iniquity)
    (opposites : ∀ x r, good x r → ¬ evil x r) :
    ((∃ r, good human r) ∧ (∃ r, evil human r)) ∧ ¬ (∃ r, good human r ∧ evil human r) ∧ ¬ (∀ x, (∃ r, good x r) → ¬ (∃ r, evil x r)) := by
  have respects := the_wicked_person_is_good_as_human_and_evil_as_unjust_under_two_distinct_respects human nature iniquity goodNature defective wicked good evil vice corrupt subject natural moral opposites
  have positive : ∃ r, good human r := ⟨nature,respects.1.1⟩
  have negative : ∃ r, evil human r := ⟨iniquity,respects.1.2⟩
  exact ⟨⟨positive,negative⟩,fun ⟨r,g,e⟩ => opposites human r g e,fun law => law human positive negative⟩

/-- II.35. Bede includes the loss of natural innocence through weakness, negligence or ignorance. This goes beyond despising a written law already known to the offender. Augustine IV.8 shares Bede’s opening point but does not there supply the Greek derivation or the natural-law passage. SCTA pl-l2d34c5-d1e125. -/
theorem bede_includes_an_offense_against_natural_innocence_without_requiring_that_the_offender_despise_a_known_written_law {Act Law : Type}
    (deed : Act)
    (natural written : Law)
    (divineLaw : Law → Prop)
    (violates : Act → Law → Prop)
    (lawless knowsWritten despisesKnownWritten : Act → Prop)
    (naturalRule : divineLaw natural)
    (breach : violates deed natural)
    (unwritten : ¬ violates deed written)
    (criterion : ∀ x l, divineLaw l → violates x l → lawless x)
    (ignorance : ¬ knowsWritten deed)
    (contempt : ∀ x, despisesKnownWritten x → knowsWritten x) :
    (lawless deed ∧ ¬ despisesKnownWritten deed) ∧ ¬ (∀ x, lawless x → knowsWritten x) ∧ ¬ (∀ x, lawless x → violates x written) := by
  have scope := violation_of_natural_law_suffices_for_the_lawlessness_in_john_without_contempt_for_a_written_precept deed natural written divineLaw violates lawless naturalRule breach unwritten criterion
  have noContempt : ¬ despisesKnownWritten deed := fun h => ignorance (contempt deed h)
  exact ⟨⟨scope.2.1.1,noContempt⟩,fun rule => ignorance (rule deed scope.2.1.1),scope.2.2⟩

/-- II.35. The comparison about total abstinence occurs in De natura et gratia XX.22, after the reply to Pelagius, rather than the De natura boni named by the Master. Augustine distinguishes the positive food from the privation and from the harm to the patient. SCTA pl-l2d35c4-d1e108. SCTA pl-l2d35c4-d1e111. -/
theorem total_abstinence_can_harm_the_body_without_the_abstinence_being_a_substance {Condition Patient : Type}
    (food abstention fault : Condition)
    (body soul : Patient)
    (substance : Condition → Prop)
    (withdrawsFrom : Condition → Condition → Prop)
    (harms : Condition → Patient → Prop)
    (nourishment : substance food)
    (lack : ¬ substance abstention)
    (foodGone : withdrawsFrom abstention food)
    (weakened : harms abstention body)
    (soulCase : ¬ substance fault ∧ harms fault soul) :
    (food ≠ abstention ∧ withdrawsFrom abstention food ∧ harms abstention body) ∧ (¬ substance fault ∧ harms fault soul) ∧ ¬ (∀ x s, harms x s → substance x) := by
  have different : food ≠ abstention := fun eq => lack (eq ▸ nourishment)
  exact ⟨⟨different,foodGone,weakened⟩,soulCase,fun rule => lack (rule abstention body weakened)⟩

/-- II.35. Lombard uses two actions in Luke 10:30 to distinguish losing gratuitous gifts from wounds to natural powers that remain. The earlier proof from the existence of harm guarantees loss of a good, not loss of every good. SCTA pl-l2d35c4-d1e116. -/
theorem the_wounded_traveler_reading_distinguishes_the_loss_of_a_gift_from_the_injury_of_a_remaining_natural_power {Good : Type}
    (gift power : Good)
    (heldBefore heldAfter injured : Good → Prop)
    (original : heldBefore gift ∧ heldBefore power)
    (robbery : ¬ heldAfter gift)
    (woundCase : injured power)
    (remains : heldAfter power) :
    (heldBefore gift ∧ ¬ heldAfter gift) ∧ (heldBefore power ∧ heldAfter power ∧ injured power) ∧ (∃ lost retained, heldBefore lost ∧ ¬ heldAfter lost ∧ heldAfter retained ∧ lost ≠ retained) ∧ ¬ (∀ g, injured g → ¬ heldAfter g) := by
  have damaged : ¬ (∀ g, heldBefore g → heldAfter g) := fun all => robbery (all gift original.1)
  have pair := corruption_that_harms_a_surviving_nature_distinguishes_a_lost_good_from_a_remaining_good heldBefore heldAfter (¬ (∀ g, heldBefore g → heldAfter g)) damaged (fun preserved => fun contrary => contrary preserved) ⟨power,remains⟩
  exact ⟨⟨original.1,robbery⟩,⟨original.2,remains,woundCase⟩,pair,fun all => all power woundCase remains⟩

/-- II.35. The phrase that immortality and impassibility were lost recalls the earlier account of the bodily gift. The state preserved by nourishment before the fall was not the irreversible state of resurrection. SCTA pl-l2d35c5-d1e108. -/
theorem the_loss_of_the_original_bodily_gift_need_not_mean_that_it_was_the_irrevocable_immortality_of_the_risen {State : Type}
    (first fallen : State)
    (nourished maintained canDie confirmed protectedFromSuffering : State → Prop)
    (food : nourished first)
    (sustains : ∀ x, nourished x → maintained x)
    (possibleDeath : canDie first)
    (irrevocable : ∀ x, confirmed x → ¬ canDie x)
    (before : protectedFromSuffering first)
    (loss : ¬ protectedFromSuffering fallen) :
    (maintained first ∧ ¬ confirmed first) ∧ (protectedFromSuffering first ∧ ¬ protectedFromSuffering fallen ∧ first ≠ fallen) ∧ ¬ (∀ x, protectedFromSuffering x → confirmed x) := by
  have original := preserving_health_for_a_time_is_distinct_from_perfecting_it_irrevocably first nourished maintained canDie confirmed food sustains possibleDeath irrevocable
  exact ⟨original,⟨before,loss,fun eq => loss (eq ▸ before)⟩,fun all => original.2 (all first before)⟩

/-- II.35. The author expressly recalls his preceding active and passive senses of deprivation. The fault corrupts a good, while the penal deprivation is suffered, and the two are attributed differently. SCTA pl-l2d35c6-d1e108. SCTA pl-l2d35c6-d1e111. -/
theorem the_privative_action_of_fault_and_the_deprivation_suffered_as_a_penalty_have_distinct_attributions {Aspect Good Agent : Type}
    (fault penalty : Aspect)
    (good : Good)
    (creature god : Agent)
    (deprives sufferedLoss : Aspect → Good → Prop)
    (asFault asPenalty : Aspect → Prop)
    (authored : Agent → Aspect → Prop)
    (doing : deprives fault good)
    (undergoing : sufferedLoss penalty good)
    (culpable : asFault fault)
    (penal : asPenalty penalty)
    (humanSource : authored creature fault)
    (justice : ∀ x, asPenalty x → authored god x)
    (guilt : ∀ x, asFault x → ¬ authored god x) :
    (deprives fault good ∧ sufferedLoss penalty good ∧ fault ≠ penalty) ∧ (authored creature fault ∧ authored god penalty ∧ ¬ authored god fault) ∧ ¬ (∀ x y g, deprives x g → sufferedLoss y g → authored god y → authored god x) := by
  have imposes := justice penalty penal
  have excluded := guilt fault culpable
  have different : fault ≠ penalty := fun eq => excluded (eq.symm ▸ imposes)
  exact ⟨⟨doing,undergoing,different⟩,⟨humanSource,imposes,excluded⟩,fun transfer => excluded (transfer fault penalty good doing undergoing imposes)⟩

/-- II.35. The testimony from Gennadius calls the devil originally good and the inventor of malice. The earlier priority argument excludes a prior evil cause of the first fault without excluding the very agent whose initially good nature became disordered. SCTA pl-l2d35c2-d1e114. -/
theorem a_good_nature_can_initiate_a_defective_choice_without_presupposing_a_prior_evil_creator_or_nature {Being Event : Type}
    (god angel : Being)
    (first later : Event)
    (createdBy : Being → Being → Prop)
    (goodAtOrigin : Being → Prop)
    (agent : Event → Being)
    (causes prior : Event → Event → Prop)
    (bad : Event → Prop)
    (creation : createdBy god angel)
    (good : goodAtOrigin angel)
    (choice : agent first = angel)
    (fault : bad first)
    (priority : ∀ x, causes x first → prior x first)
    (firstness : ∀ x, prior x first → ¬ bad x)
    (laterEffect : causes first later) :
    (createdBy god (agent first) ∧ goodAtOrigin (agent first) ∧ bad first) ∧ (¬ (∃ x, causes x first ∧ bad x)) ∧ causes first later ∧ first ≠ later := by
  have noEarlier := the_first_fault_cannot_presuppose_a_prior_evil_cause first causes prior bad priority firstness
  refine ⟨⟨choice ▸ creation,choice ▸ good,fault⟩,noEarlier,laterEffect,?_⟩
  intro same
  have selfCause : causes first first := same ▸ laterEffect
  exact noEarlier ⟨first,selfCause,fault⟩

/-- II.35. The testimony attributed to Augustine comes from Evodius. He tests attribution of involuntary error by the justice of judgment. The fuller argument extends this to the specific angels who incur judgment under 1 Corinthians 6:3, and distinguishes the upright angels. SCTA pl-l2d35c2-d1e118. -/
theorem evodiuss_appeal_to_the_judgment_of_sinning_angels_requires_voluntary_fault_without_condemning_upright_angels {Person : Type}
    (fallen upright : Person)
    (angel judgedForFault errs voluntary condemnedUnjustly : Person → Prop)
    (objects : angel fallen ∧ angel upright)
    (paul : judgedForFault fallen)
    (uprightness : ¬ errs upright)
    (liability : ∀ p, judgedForFault p → errs p)
    (involuntary : ∀ p, judgedForFault p → errs p → (¬ voluntary p) → condemnedUnjustly p)
    (justice : ∀ p, ¬ condemnedUnjustly p) :
    (angel fallen ∧ errs fallen ∧ voluntary fallen) ∧ (angel upright ∧ ¬ judgedForFault upright) ∧ ¬ (∀ p, angel p → judgedForFault p) := by
  have offence := liability fallen paul
  have accountable : voluntary fallen := Classical.byContradiction (fun without => justice fallen (involuntary fallen paul offence without))
  have excluded : ¬ judgedForFault upright := fun judged => uprightness (liability upright judged)
  exact ⟨⟨objects.1,offence,accountable⟩,⟨objects.2,excluded⟩,fun all => excluded (all upright objects.2)⟩

/-- II.35. Augustine first excludes the wise human as a culpable author of another’s moral decline, then argues a fortiori concerning the superior divine will. Where authorship in this comparison signifies willing the decline, he concludes the vice must be sought elsewhere. Lombard cites the concluding clause. SCTA pl-l2d35c3-d1e129. -/
theorem augustines_comparison_with_a_wise_person_rules_out_attributing_the_fault_that_worsens_a_person_to_the_divine_will {Agent : Type}
    (wise god : Agent)
    (introducesDecline willsDecline capableOfFault : Agent → Prop)
    (atLeastAsFreeOfFault : Agent → Agent → Prop)
    (wiseCharacter : ¬ capableOfFault wise)
    (superior : atLeastAsFreeOfFault god wise)
    (bound : ∀ x y, atLeastAsFreeOfFault x y → capableOfFault x → capableOfFault y)
    (culpableAuthor : ∀ x, introducesDecline x → capableOfFault x)
    (byWill : ∀ x, introducesDecline x ↔ willsDecline x)
    (faultHasOwner : ∃ x, willsDecline x) :
    (¬ introducesDecline wise ∧ ¬ introducesDecline god) ∧ (¬ willsDecline god) ∧ (∃ x, x ≠ god ∧ willsDecline x) := by
  have exempt : ¬ capableOfFault god := fun f => wiseCharacter (bound god wise superior f)
  have noWise : ¬ introducesDecline wise := fun h => wiseCharacter (culpableAuthor wise h)
  have noGod : ¬ introducesDecline god := fun h => exempt (culpableAuthor god h)
  have noWill : ¬ willsDecline god := fun h => noGod ((byWill god).2 h)
  obtain ⟨owner,held⟩ := faultHasOwner
  exact ⟨⟨noWise,noGod⟩,noWill,⟨owner,fun same => noWill (same ▸ held),held⟩⟩

end Lombard
