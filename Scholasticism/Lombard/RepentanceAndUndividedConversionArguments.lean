import Scholasticism.Lombard.FractionSacrificeAndMinisterArguments
namespace Lombard

/-- IV.14.2. The definition of repentance excludes contemporaneous willing of a grave act but does not quantify over all later actions. SCTA pl-l4d14c2-d1e121, pl-l4d14c2-d1e130, pl-l4d14c2-d1e161, pl-l4d14c2-d1e183, pl-l4d14c2-d1e201, pl-l4d14c2-d1e204, pl-l4d14c2-d1e223, pl-l4d14c2-d1e229. -/
theorem true_repentance_excludes_deliberately_willing_a_grave_fault_at_the_time_of_repenting {Person Fault : Type}
    (person : Person)
    (repents rejects wills : Person → Fault → Prop)
    (purpose : ∀ p f, repents p f → rejects p f)
    (opposition : ∀ p f, rejects p f → ¬ wills p f) :
    ∀ f, repents person f → ¬ wills person f := by
  intro f turn
  exact opposition person f (purpose person f turn)

/-- IV.14.2. A later lapse can obstruct perseverance while the earlier purpose was genuine. SCTA pl-l4d14c2-d1e204, pl-l4d14c2-d1e229, pl-l4d14c2-d1e241, pl-l4d14c2-d1e248, pl-l4d14c2-d1e257, pl-l4d14c2-d1e278, pl-l4d14c2-d1e291, pl-l4d14c2-d1e294. -/
theorem a_later_fall_can_interrupt_the_fruit_of_earlier_repentance_without_denoting_initial_pretense {Stage : Type}
    (conversion relapse : Stage)
    (rightPurpose genuine falls fruitfulToEnd : Stage → Prop)
    (resolution : rightPurpose conversion)
    (criterion : ∀ t, rightPurpose t → genuine t)
    (later : falls relapse)
    (loss : ∀ t, falls t → ¬ fruitfulToEnd t) :
    genuine conversion ∧ ¬ fruitfulToEnd relapse := by
  exact ⟨criterion conversion resolution, loss relapse later⟩

/-- IV.14.3–4. David supplies the scriptural counterexample to an unrestricted ceiling on renewed forgiveness. SCTA pl-l4d14c4-d1e115, pl-l4d14c4-d1e143, pl-l4d14c4-d1e149. -/
theorem two_distinct_pardons_of_david_disprove_an_unqualified_limit_of_one_postbaptismal_pardon {Occasion : Type}
    (earlier later : Occasion)
    (pardoned : Occasion → Prop)
    (two : earlier ≠ later)
    (firstPardon : pardoned earlier)
    (secondPardon : pardoned later) :
    ¬ (∀ x y, pardoned x → pardoned y → x = y) := by
  intro unique
  exact two (unique earlier later firstPardon secondPardon)

/-- IV.15.1–3. A hardened person, unlike the corrected and persevering, supplies a counterinstance to an unqualified reading of Nahum. SCTA pl-l4d15c1-d1e121, pl-l4d15c1-d1e125, pl-l4d15c2-d1e112, pl-l4d15c3-d1e112, pl-l4d15c3-d1e121, pl-l4d15c3-d1e127, pl-l4d15c3-d1e132, pl-l4d15c3-d1e139, pl-l4d15c3-d1e145. -/
theorem temporal_affliction_is_not_a_universal_bar_to_a_later_judgment {Person : Type}
    (hardened : Person)
    (afflicted persists stillLiable : Person → Prop)
    (presentPain : afflicted hardened)
    (resistance : persists hardened)
    (consequence : ∀ p, persists p → stillLiable p) :
    ¬ (∀ p, afflicted p → ¬ stillLiable p) := by
  intro exemption
  exact exemption hardened presentPain (consequence hardened resistance)

/-- IV.15.1, 7. The contemporaneous purpose of IV.14.2 excludes full repentance for a deliberately retained fault. SCTA pl-l4d15c1-d1e115, pl-l4d15c3-d1e145, pl-l4d15c3-d1e176, pl-l4d15c3-d1e206, pl-l4d15c3-d1e213, pl-l4d15c6-d1e112, pl-l4d15c7-d1e124, pl-l4d15c7-d1e149, pl-l4d15c7-d1e155, pl-l4d15c7-d1e164, pl-l4d15c7-d1e171, pl-l4d15c7-d1e180. -/
theorem voluntary_retention_of_a_grave_fault_precludes_the_integral_repentance_needed_for_pardon {Person Fault : Type}
    (person : Person)
    (reserved : Fault)
    (repents rejects wills : Person → Fault → Prop)
    (whole : Person → Prop)
    (retains : wills person reserved)
    (wholeRule : ∀ p f, whole p → repents p f)
    (purpose : ∀ p f, repents p f → rejects p f)
    (opposition : ∀ p f, rejects p f → ¬ wills p f) :
    ¬ whole person := by
  intro integral
  have excludes := true_repentance_excludes_deliberately_willing_a_grave_fault_at_the_time_of_repenting person repents rejects wills purpose opposition
  exact excludes reserved (wholeRule person reserved integral) retains

/-- IV.15.6–7. An effect on the severity of punishment is distinct from the fruit of eternal life. SCTA pl-l4d15c7-d1e112, pl-l4d15c7-d1e130, pl-l4d15c7-d1e146. -/
theorem outward_almsgiving_can_mitigate_punishment_without_supplying_the_condition_for_eternal_life {Work : Type}
    (alms : Work)
    (mitigates charity meritsLife : Work → Prop)
    (benefit : mitigates alms)
    (defect : ¬ charity alms)
    (needed : ∀ x, meritsLife x → charity x) :
    mitigates alms ∧ ¬ meritsLife alms := by
  exact ⟨benefit, fun eternal => defect (needed alms eternal)⟩

/-- IV.15.7. Required restitution where possible differs from universal physical reversibility. SCTA pl-l4d15c7-d1e186, pl-l4d15c7-d1e195. -/
theorem inability_to_restore_the_identical_loss_differs_from_a_willing_refusal_of_possible_restitution {Case : Type}
    (irreparable withheld : Case)
    (canRestore restores repents : Case → Prop)
    (impossible : ¬ canRestore irreparable)
    (sorrow : repents irreparable)
    (possible : canRestore withheld)
    (refusal : ¬ restores withheld)
    (condition : ∀ x, canRestore x → repents x → restores x) :
    (repents irreparable ∧ ¬ canRestore irreparable) ∧ ¬ repents withheld := by
  exact ⟨⟨sorrow, impossible⟩, fun claim => refusal (condition withheld possible claim)⟩

/-- IV.14. Which penance is given once?. SCTA pl-l4d14c3-d1e115, pl-l4d14c3-d1e127, pl-l4d14c3-d1e133, pl-l4d14c3-d1e140, pl-l4d14c3-d1e149, pl-l4d14c3-d1e158, pl-l4d14c4-d1e127. -/
theorem a_limit_on_solemn_penance_does_not_limit_gods_pardons_to_one {Occasion : Type}
    (first later : Occasion)
    (solemn pardoned : Occasion → Prop)
    (different : first ≠ later)
    (initial : solemn first)
    (onceOnly : ∀ o, solemn o → o = first)
    (mercy : pardoned later) :
    solemn first ∧ pardoned later ∧ ¬ solemn later ∧ ¬ (∀ o, pardoned o → solemn o) := by
  have noRite : ¬ solemn later := fun h => different (onceOnly later h).symm
  exact ⟨initial, mercy, noRite, fun necessary => noRite (necessary later mercy)⟩

/-- IV.15. The cited author gives a second argument from the enmity retained by someone intending to persist in grave fault. SCTA pl-l4d15c7-d1e155. -/
theorem deliberately_retaining_a_grave_offense_conflicts_with_the_charity_required_for_pardon_of_another {Person Fault : Type}
    (penitent : Person)
    (reserved : Fault)
    (intendsToPersist pardoned : Person → Fault → Prop)
    (atEnmity hasCharity : Person → Prop)
    (retention : intendsToPersist penitent reserved)
    (opposition : ∀ p f, intendsToPersist p f → atEnmity p)
    (incompatible : ∀ p, atEnmity p → ¬ hasCharity p)
    (reconciliation : ∀ p f, pardoned p f → hasCharity p) :
    ¬ hasCharity penitent ∧ (∀ f, ¬ pardoned penitent f) := by
  have noLove := incompatible penitent (opposition penitent reserved retention)
  exact ⟨noLove, fun fault pardon => noLove (reconciliation penitent fault pardon)⟩

/-- IV.14. Jerome’s second plank distinguishes restoration after an actual fall from conferring baptism again. SCTA pl-l4d14c1-d1e118, pl-l4d14c4-d1e149. -/
theorem the_baptized_person_who_falls_can_receive_the_second_remedy_without_receiving_a_second_baptism {Person : Type}
    (returning : Person)
    (christForm valid fallen needsRestoration baptizeAgain canUsePenance : Person → Prop)
    (first : christForm returning)
    (lapse : fallen returning)
    (validity : ∀ p, christForm p → valid p)
    (once : ∀ p, valid p → ¬ baptizeAgain p)
    (loss : ∀ p, fallen p → needsRestoration p)
    (remedy : ∀ p, needsRestoration p → canUsePenance p) :
    canUsePenance returning ∧ ¬ baptizeAgain returning ∧ ¬ (∀ p, canUsePenance p → baptizeAgain p) := by
  have restored := a_valid_rite_precludes_rebaptism_even_where_reconciliation_is_still_required returning christForm valid fallen needsRestoration baptizeAgain first lapse validity once loss
  have available := remedy returning restored.2.1
  exact ⟨available, restored.2.2, fun requiresAnother => restored.2.2 (requiresAnother returning available)⟩

/-- IV.14. Gregory contrasts grieving for lust with continuing to desire avarice. Isidore adds outward tears without amendment. SCTA pl-l4d14c2-d1e130, pl-l4d14c2-d1e146, pl-l4d14c2-d1e204, pl-l4d14c2-d1e223, pl-l4d14c2-d1e229. -/
theorem mourning_one_offense_while_deliberately_clinging_to_another_is_a_counterexample_to_a_test_by_tears {Person Fault : Type}
    (person : Person)
    (lust avarice : Fault)
    (mourns wills : Person → Fault → Prop)
    (grave : Fault → Prop)
    (trulyRepents : Person → Prop)
    (tears : mourns person lust)
    (attachment : wills person avarice)
    (serious : grave avarice)
    (wholePurpose : ∀ p, trulyRepents p → ∀ f, grave f → ¬ wills p f) :
    ¬ trulyRepents person ∧ ¬ (∀ p, (∃ f, mourns p f) → trulyRepents p) := by
  have excluded : ¬ trulyRepents person := fun genuine => wholePurpose person genuine avarice serious attachment
  exact ⟨excluded, fun signs => excluded (signs person ⟨lust, tears⟩)⟩

/-- IV.14. A reported interpretation reads a future universal into the present purpose; the reply supplies the case of a later fault from weakness. SCTA pl-l4d14c2-d1e140, pl-l4d14c2-d1e201, pl-l4d14c2-d1e204, pl-l4d14c2-d1e229. -/
theorem the_rigorist_contrapositive_requires_repentance_to_exclude_every_future_grave_fall {Moment : Type}
    (earlier later : Moment)
    (after : Moment → Moment → Prop)
    (repents fallsGravely : Moment → Prop)
    (subsequent : after later earlier)
    (fall : fallsGravely later)
    (presentPurpose : repents earlier) :
    (¬ (∀ a, repents a → ∀ b, after b a → ¬ fallsGravely b)) ∧ (¬ (∀ a b, after b a → fallsGravely b → ¬ repents a)) := by
  exact ⟨fun permanent => permanent earlier presentPurpose later subsequent fall, fun inverse => inverse earlier later subsequent fall presentPurpose⟩

/-- IV.14. Augustine distinguishes the time and object of satisfaction from a license to persist. SCTA pl-l4d14c2-d1e213. -/
theorem almsgiving_toward_reparation_for_a_past_fault_does_not_purchase_permission_for_a_future_fault {Act : Type}
    (past future : Act)
    (repairedByAlms forgiven grantedLicense permitted : Act → Prop)
    (amended : repairedByAlms past)
    (reparation : ∀ a, repairedByAlms a → forgiven a)
    (authority : ∀ a, permitted a → grantedLicense a)
    (noGrant : ¬ grantedLicense future) :
    forgiven past ∧ ¬ permitted future ∧ ¬ (∀ a b, forgiven a → permitted b) := by
  have earlier := reparation past amended
  have noLicense : ¬ permitted future := fun h => noGrant (authority future h)
  exact ⟨earlier, noLicense, fun exchange => noLicense (exchange past future earlier)⟩

/-- IV.14. The discussion of fruit lost through later sin distinguishes two classes of prior work. SCTA pl-l4d14c2-d1e241. -/
theorem good_works_once_alive_by_charity_can_revive_after_penance_while_works_born_dead_cannot {Work : Type}
    (earlier barren : Work)
    (fromCharity wasAlive interrupted revived : Work → Prop)
    (charitable : fromCharity earlier)
    (lifeless : ¬ fromCharity barren)
    (life : ∀ w, wasAlive w ↔ fromCharity w)
    (lost : interrupted earlier)
    (renewal : ∀ w, wasAlive w → interrupted w → revived w)
    (necessary : ∀ w, revived w → wasAlive w) :
    revived earlier ∧ ¬ revived barren ∧ earlier ≠ barren := by
  have restored := renewal earlier ((life earlier).2 charitable) lost
  have dead : ¬ revived barren := fun h => lifeless ((life barren).1 (necessary barren h))
  exact ⟨restored, dead, fun same => dead (same ▸ restored)⟩

/-- IV.14. The first compares a freed slave recalled into servitude; the second gives ingratitude as a new cause of present liability. SCTA pl-l4d14c2-d1e248, pl-l4d14c2-d1e284, pl-l4d14c2-d1e291, pl-l4d14c2-d1e294. -/
theorem the_two_readings_of_lost_pardon_agree_on_present_liability_while_disagreeing_on_reimputation {Account : Type}
    (returning fresh : Account)
    (pastFaultImputed freshDebt nowLiable formerPardonReal : Account → Prop)
    (first : pastFaultImputed returning)
    (analogy : formerPardonReal returning)
    (second : ¬ pastFaultImputed fresh)
    (ingratitude : freshDebt fresh)
    (retained : formerPardonReal fresh)
    (oldGround : ∀ a, pastFaultImputed a → nowLiable a)
    (newGround : ∀ a, freshDebt a → nowLiable a) :
    (formerPardonReal returning ∧ formerPardonReal fresh) ∧ (nowLiable returning ∧ nowLiable fresh) ∧ ¬ (∀ a, nowLiable a → pastFaultImputed a) := by
  have current := newGround fresh ingratitude
  exact ⟨⟨analogy, retained⟩, ⟨oldGround returning first, current⟩, fun necessity => second (necessity fresh current)⟩

/-- IV.14. Lombard narrows the Augustinian passage about continuously keeping the penalty to perfected or finally sufficient penance. SCTA pl-l4d14c2-d1e260, pl-l4d14c2-d1e269, pl-l4d14c2-d1e278. -/
theorem continuing_sorrow_as_a_condition_of_perfected_penance_does_not_erase_the_initial_purpose {Stage : Type}
    (initial last : Stage)
    (genuine perseveres sufficientToEnd : Stage → Prop)
    (commenced : genuine initial)
    (interrupted : ¬ perseveres initial)
    (endures : perseveres last)
    (consummated : sufficientToEnd last)
    (condition : ∀ t, sufficientToEnd t → perseveres t) :
    (genuine initial ∧ ¬ sufficientToEnd initial) ∧ (perseveres last ∧ sufficientToEnd last) ∧ ¬ (∀ t, genuine t → sufficientToEnd t) := by
  have lacks : ¬ sufficientToEnd initial := fun h => interrupted (condition initial h)
  exact ⟨⟨commenced, lacks⟩, ⟨endures, consummated⟩, fun collapse => lacks (collapse initial commenced)⟩

/-- IV.14. Lombard narrows Ambrose and Origen by the public rite, the gravity of the offense, and the custom of particular churches. SCTA pl-l4d14c2-d1e170, pl-l4d14c3-d1e115, pl-l4d14c3-d1e127, pl-l4d14c3-d1e133, pl-l4d14c3-d1e140, pl-l4d14c3-d1e149, pl-l4d14c3-d1e158. -/
theorem a_prudential_limit_on_solemn_penance_for_public_crimes_leaves_other_repentance_for_their_recurrence {Occasion : Type}
    (first later : Occasion)
    (grave public solemn repents : Occasion → Prop)
    (different : first ≠ later)
    (rite : solemn first)
    (firstCase : ∀ o, solemn o → grave o ∧ public o)
    (customaryLimit : ∀ o, solemn o → o = first)
    (further : grave later ∧ repents later) :
    (grave first ∧ public first) ∧ (grave later ∧ repents later ∧ ¬ solemn later) ∧ ¬ (∀ o, grave o → repents o → solemn o) := by
  have excluded : ¬ solemn later := fun h => different (customaryLimit later h).symm
  exact ⟨firstCase first rite, ⟨further.1, further.2, excluded⟩, fun only => excluded (only later further.1 further.2)⟩

/-- IV.14. Augustine answers a supposed divine encouragement of sin from the purpose of the offered remission. SCTA pl-l4d14c4-d1e118. -/
theorem readiness_to_destroy_repeated_sins_contradicts_the_objection_that_repeated_pardon_shows_approval_of_them {Fault : Type}
    (recurrent : Fault)
    (offersRemedy opposes approves : Fault → Prop)
    (available : offersRemedy recurrent)
    (purpose : ∀ f, offersRemedy f → opposes f)
    (disagreement : ∀ f, opposes f → ¬ approves f) :
    opposes recurrent ∧ ¬ approves recurrent ∧ ¬ (∀ f, offersRemedy f → approves f) := by
  have against := purpose recurrent available
  have excluded := disagreement recurrent against
  exact ⟨against, excluded, fun incentive => excluded (incentive recurrent available)⟩

/-- IV.14. Augustine’s question to Macedonius combines denial of access to the earlier ecclesial place with greater love, alms, tears and amendment. SCTA pl-l4d14c4-d1e127. -/
theorem being_denied_a_second_public_place_of_penance_does_not_render_renewed_charitable_amendment_useless {Person : Type}
    (returning : Person)
    (publicPlace turnsAgain lovesMore futureBenefit : Person → Prop)
    (localLimit : ¬ publicPlace returning)
    (renewed : turnsAgain returning)
    (charity : lovesMore returning)
    (grace : ∀ p, turnsAgain p → lovesMore p → futureBenefit p) :
    futureBenefit returning ∧ ¬ (∀ p, ¬ publicPlace p → ¬ futureBenefit p) := by
  have benefit := grace returning renewed charity
  exact ⟨benefit, fun useless => useless returning localLimit benefit⟩

/-- IV.14. The testimony attributed to Chrysostom extends the claim to an abbreviated penance which a person could not complete. SCTA pl-l4d14c4-d1e134. -/
theorem inability_to_finish_the_order_of_satisfaction_does_not_by_itself_nullify_a_sincere_conversion {Person : Type}
    (returning : Person)
    (sincere unableToFinish completed accepted : Person → Prop)
    (conversion : sincere returning)
    (inability : unableToFinish returning)
    (limit : ∀ p, unableToFinish p → ¬ completed p)
    (mercy : ∀ p, sincere p → unableToFinish p → accepted p) :
    accepted returning ∧ ¬ completed returning ∧ ¬ (∀ p, accepted p → completed p) := by
  have received := mercy returning conversion inability
  have short := limit returning inability
  exact ⟨received, short, fun exhaustive => short (exhaustive returning received)⟩

/-- IV.14. The paragraph on David gives a further comparison when explaining why the second pardon is credible. SCTA pl-l4d14c4-d1e143. -/
theorem moses_and_david_supply_distinct_cases_of_self_offering_for_a_people_in_the_argument_for_the_second_pardon {Person : Type}
    (david moses : Person)
    (offersForPeople pardonAssociated : Person → Prop)
    (different : david ≠ moses)
    (davidOffers : offersForPeople david)
    (mosesOffers : offersForPeople moses)
    (mosesPrecedent : pardonAssociated moses)
    (davidOutcome : pardonAssociated david) :
    (∃ p q, p ≠ q ∧ offersForPeople p ∧ offersForPeople q ∧ pardonAssociated p ∧ pardonAssociated q) ∧ ¬ (∀ p, offersForPeople p → pardonAssociated p → p = moses) := by
  exact ⟨⟨david, moses, different, davidOffers, mosesOffers, davidOutcome, mosesPrecedent⟩, fun only => different (only david davidOffers davidOutcome)⟩

/-- IV.14. The author reads the scope of Hebrews through Chrysostom and the earlier contrast between baptism and postbaptismal restoration. SCTA pl-l4d14c1-d1e118, pl-l4d14c4-d1e115, pl-l4d14c4-d1e149. -/
theorem the_absence_of_a_second_sacrifice_or_baptism_in_hebrews_does_not_exclude_another_act_of_penance {Remedy : Type}
    (offering baptism penance : Remedy)
    (repeatable : Remedy → Prop)
    (passion : ¬ repeatable offering)
    (oneBaptism : ¬ repeatable baptism)
    (renewal : repeatable penance) :
    penance ≠ offering ∧ penance ≠ baptism ∧ ¬ (∀ r, ¬ repeatable r) := by
  exact ⟨fun same => passion (same ▸ renewal), fun same => oneBaptism (same ▸ renewal), fun none => none penance renewal⟩

/-- IV.15. Job, Paul, Miriam, the man born blind and Herod illustrate five different purposes. SCTA pl-l4d15c1-d1e125, pl-l4d15c2-d1e112. -/
theorem the_five_examples_of_affliction_prevent_identifying_every_temporal_suffering_with_completed_punishment {Case Purpose : Type}
    (job paul miriam blind herod : Case)
    (growth guarding correction glory beginning : Purpose)
    (endServed : Case → Purpose)
    (jobCase : endServed job = growth)
    (paulCase : endServed paul = guarding)
    (miriamCase : endServed miriam = correction)
    (blindCase : endServed blind = glory)
    (herodCase : endServed herod = beginning)
    (contrast : growth ≠ beginning) :
    (endServed job ≠ endServed herod) ∧ (endServed paul = guarding ∧ endServed miriam = correction ∧ endServed blind = glory) ∧ ¬ (∀ x y, endServed x = endServed y) := by
  have different : endServed job ≠ endServed herod := fun h => contrast (jobCase.symm.trans (h.trans herodCase))
  exact ⟨different, ⟨paulCase, miriamCase, blindCase⟩, fun all => different (all job herod)⟩

/-- IV.15. Present punishment has different consequences in the two cases considered by the gloss on Nahum. SCTA pl-l4d15c3-d1e112, pl-l4d15c3-d1e121, pl-l4d15c3-d1e127, pl-l4d15c3-d1e132, pl-l4d15c3-d1e139. -/
theorem the_reply_to_jeromes_adulterer_distinguishes_compensated_light_fault_from_grave_unrepented_fault {Case : Type}
    (lighter grave : Case)
    (punished compensated unreformed remainsLiable : Case → Prop)
    (temporalLight : punished lighter)
    (measured : compensated lighter)
    (exhaustion : ∀ c, compensated c → ¬ remainsLiable c)
    (temporalGrave : punished grave)
    (unchanged : unreformed grave)
    (reserved : ∀ c, unreformed c → remainsLiable c) :
    (punished lighter ∧ ¬ remainsLiable lighter) ∧ (punished grave ∧ remainsLiable grave) ∧ ¬ (∀ c, punished c → ¬ remainsLiable c) := by
  have cleared := exhaustion lighter measured
  have debt := reserved grave unchanged
  exact ⟨⟨temporalLight, cleared⟩, ⟨temporalGrave, debt⟩, fun general => general grave temporalGrave debt⟩

/-- IV.15. The Gregorian image describes growth toward penance rather than partial forgiveness. SCTA pl-l4d15c3-d1e151, pl-l4d15c3-d1e176. -/
theorem the_partly_watered_city_can_represent_abandonment_of_one_act_without_pardon_of_every_offense {Fault : Type}
    (abandoned retained : Fault)
    (formerlyPractised stillPractises pardoned : Fault → Prop)
    (wholeConversion : Prop)
    (past : formerlyPractised abandoned)
    (cessation : ¬ stillPractises abandoned)
    (attachment : stillPractises retained)
    (integrity : wholeConversion → ¬ stillPractises retained)
    (condition : ∀ f, pardoned f → wholeConversion) :
    (formerlyPractised abandoned ∧ ¬ stillPractises abandoned ∧ ¬ pardoned abandoned) ∧ abandoned ≠ retained := by
  have noConversion : ¬ wholeConversion := fun h => integrity h attachment
  exact ⟨⟨past, cessation, fun h => noConversion (condition abandoned h)⟩, fun same => cessation (same ▸ attachment)⟩

/-- IV.15. The interpretation of faith lacking distinguishes an unknown fault from lack of faith in God. SCTA pl-l4d15c3-d1e160, pl-l4d15c3-d1e188. -/
theorem humble_acceptance_of_a_penalty_for_an_unrecognized_fault_does_not_require_unbelief_or_conscious_knowledge_of_that_fault {Person : Type}
    (sufferer : Person)
    (faith aware bearsPatiently acceptsAsPossible relieving : Person → Prop)
    (trust : faith sufferer)
    (unrecognized : ¬ aware sufferer)
    (humble : bearsPatiently sufferer)
    (possible : acceptsAsPossible sufferer)
    (satisfaction : ∀ p, bearsPatiently p → acceptsAsPossible p → relieving p) :
    (faith sufferer ∧ ¬ aware sufferer ∧ relieving sufferer) ∧ ¬ (∀ p, relieving p → aware p) := by
  have relief := satisfaction sufferer humble possible
  exact ⟨⟨trust, unrecognized, relief⟩, fun conscious => unrecognized (conscious sufferer relief)⟩

/-- IV.15. The opponents’ inference from the nonrepetition of penance assumes adequacy of the first outward performance. SCTA pl-l4d15c3-d1e172, pl-l4d15c3-d1e206, pl-l4d15c3-d1e213, pl-l4d15c6-d1e112. -/
theorem performing_an_enjoined_penalty_while_retaining_another_fault_does_not_establish_adequate_satisfaction {Person Fault : Type}
    (penitent : Person)
    (confessed concealed : Fault)
    (performed adequate mustSatisfy : Person → Fault → Prop)
    (cutsCauses : Person → Prop)
    (past : performed penitent confessed)
    (retained : ¬ cutsCauses penitent)
    (fruit : ∀ p f, adequate p f → cutsCauses p)
    (renewed : ∀ f, ¬ adequate penitent f → mustSatisfy penitent f) :
    (performed penitent confessed ∧ ¬ adequate penitent confessed) ∧ (mustSatisfy penitent confessed ∧ mustSatisfy penitent concealed) := by
  have lacks : ∀ f, ¬ adequate penitent f := fun f h => retained (fruit penitent f h)
  exact ⟨⟨past, lacks confessed⟩, renewed confessed (lacks confessed), renewed concealed (lacks concealed)⟩

/-- IV.15. A chain from love of iniquity to cruelty toward one’s soul limits Luke’s saying about alms. SCTA pl-l4d15c3-d1e222, pl-l4d15c4-d1e121, pl-l4d15c5-d1e112, pl-l4d15c5-d1e118, pl-l4d15c5-d1e124, pl-l4d15c5-d1e127, pl-l4d15c6-d1e112. -/
theorem mercy_to_ones_own_soul_is_a_required_first_step_for_the_almsgiving_called_cleansing {Person : Type}
    (donor : Person)
    (givesMoney lovesIniquity hatesSoul mercifulToSelf orderedAlms : Person → Prop)
    (generous : givesMoney donor)
    (persistence : lovesIniquity donor)
    (hatred : ∀ p, lovesIniquity p → hatesSoul p)
    (cruelty : ∀ p, hatesSoul p → ¬ mercifulToSelf p)
    (order : ∀ p, orderedAlms p → mercifulToSelf p) :
    (givesMoney donor ∧ ¬ mercifulToSelf donor ∧ ¬ orderedAlms donor) ∧ ¬ (∀ p, givesMoney p → orderedAlms p) := by
  have cruel := cruelty donor (hatred donor persistence)
  have disorder : ¬ orderedAlms donor := fun h => cruel (order donor h)
  exact ⟨⟨generous, cruel, disorder⟩, fun amount => disorder (amount donor generous)⟩

/-- IV.15. Lombard uses Augustine’s broader class of alms and the demanding case of the person who wishes harm. SCTA pl-l4d15c3-d1e222, pl-l4d15c4-d1e112. -/
theorem forgiving_an_enemy_is_a_work_of_mercy_even_when_no_material_good_is_transferred {Act : Type}
    (forgiveness : Act)
    (materialTransfer benefitsEnemy merciful countedAsAlms : Act → Prop)
    (personal : benefitsEnemy forgiveness)
    (immaterial : ¬ materialTransfer forgiveness)
    (beneficence : ∀ a, benefitsEnemy a → merciful a)
    (scope : ∀ a, merciful a → countedAsAlms a) :
    countedAsAlms forgiveness ∧ ¬ (∀ a, countedAsAlms a → materialTransfer a) := by
  have gift := scope forgiveness (beneficence forgiveness personal)
  exact ⟨gift, fun money => immaterial (money forgiveness gift)⟩

/-- IV.15. Lombard appeals to the stronger case of an unremitted debt after the parable of a previously remitted debt recalled. SCTA pl-l4d15c3-d1e176. -/
theorem the_unmerciful_servant_supplies_a_further_argument_against_partial_pardon_while_hatred_is_retained {Debt : Type}
    (remitted outstanding : Debt)
    (formerlyRemitted nowReserved : Debt → Prop)
    (former : formerlyRemitted remitted)
    (revoked : nowReserved remitted)
    (fresh : ¬ formerlyRemitted outstanding)
    (stronger : ∀ a b, formerlyRemitted a → nowReserved a → ¬ formerlyRemitted b → nowReserved b) :
    nowReserved outstanding ∧ ¬ (∀ d, nowReserved d → formerlyRemitted d) := by
  have liability := stronger remitted outstanding former revoked fresh
  exact ⟨liability, fun only => fresh (only outstanding liability)⟩

/-- IV.15. A reported school distinguishes temporary lack of fruit from failure of the earlier satisfaction itself. SCTA pl-l4d15c6-d1e118, pl-l4d15c6-d1e124, pl-l4d15c6-d1e134. -/
theorem the_rival_account_of_deferred_satisfaction_borrows_the_baptismal_analogy_and_requires_an_additional_premise {Act : Type}
    (baptism work : Act)
    (presentFruit laterFruit initiallyValid : Act → Prop)
    (rite : initiallyValid baptism)
    (initial : ¬ presentFruit baptism)
    (later : laterFruit baptism)
    (withheld : ¬ presentFruit work)
    (recognition : initiallyValid work)
    (transfer : ∀ a, initiallyValid a → ¬ presentFruit a → laterFruit a) :
    (initiallyValid baptism ∧ ¬ presentFruit baptism ∧ laterFruit baptism) ∧ (¬ presentFruit work ∧ laterFruit work) := by
  exact ⟨⟨rite, initial, later⟩, withheld, transfer work recognition withheld⟩

/-- IV.15. The first interpretation distinguishes successive times of charity and grave fault and applies the preceding distinction about revival. SCTA pl-l4d15c6-d1e124, pl-l4d15c6-d1e134, pl-l4d15c6-d1e143, pl-l4d15c6-d1e146. -/
theorem the_reward_of_works_sown_in_good_soil_can_refer_to_charitable_works_revived_after_a_later_sin {Work : Type}
    (sown barren : Work)
    (goodSoil fromCharity originallyAlive interrupted revived : Work → Prop)
    (sowing : goodSoil sown)
    (ground : ∀ w, goodSoil w → fromCharity w)
    (atFault : ¬ fromCharity barren)
    (life : ∀ w, originallyAlive w ↔ fromCharity w)
    (laterSin : interrupted sown)
    (newPenance : ∀ w, originallyAlive w → interrupted w → revived w)
    (revival : ∀ w, revived w → originallyAlive w) :
    revived sown ∧ ¬ revived barren ∧ sown ≠ barren := by
  exact good_works_once_alive_by_charity_can_revive_after_penance_while_works_born_dead_cannot sown barren fromCharity originallyAlive interrupted revived (ground sown sowing) atFault life laterSin newPenance revival

/-- IV.15. The second interpretation invokes a sufferer who confesses Christ from fear without charity. SCTA pl-l4d15c7-d1e112, pl-l4d15c7-d1e130, pl-l4d15c7-d1e146. -/
theorem praiseworthy_confession_under_suffering_and_its_possible_lesser_penalty_are_distinct_from_merit_for_eternal_life {Act : Type}
    (confession : Act)
    (praiseworthy mayMitigate charity meritsLife : Act → Prop)
    (steadiness : praiseworthy confession)
    (comparison : mayMitigate confession)
    (absence : ¬ charity confession)
    (need : ∀ a, meritsLife a → charity a) :
    (praiseworthy confession ∧ mayMitigate confession ∧ ¬ meritsLife confession) ∧ ¬ (∀ a, praiseworthy a → meritsLife a) := by
  have difference := outward_almsgiving_can_mitigate_punishment_without_supplying_the_condition_for_eternal_life confession mayMitigate charity meritsLife comparison absence need
  exact ⟨⟨steadiness, difference.1, difference.2⟩, fun praise => difference.2 (praise confession steadiness)⟩

/-- IV.15. Lombard restricts the claim about divine remembrance in light of the earlier Augustinian distinction. SCTA pl-l4d15c7-d1e133, pl-l4d15c7-d1e137, pl-l4d15c7-d1e146. -/
theorem ezekiels_warning_about_unremembered_righteousness_has_a_different_end_from_the_comparison_of_lighter_penalty {Work : Type}
    (earlier : Work)
    (wasCharitable assuresLife mayMitigate mayCountForAnEffect : Work → Prop)
    (past : wasCharitable earlier)
    (finalLapse : ¬ assuresLife earlier)
    (lesser : mayMitigate earlier)
    (effect : ∀ w, mayMitigate w → mayCountForAnEffect w) :
    (wasCharitable earlier ∧ ¬ assuresLife earlier ∧ mayCountForAnEffect earlier) ∧ ¬ (∀ w, ¬ assuresLife w → ¬ mayCountForAnEffect w) := by
  have retained := effect earlier lesser
  exact ⟨⟨past, finalLapse, retained⟩, fun erased => erased earlier finalLapse retained⟩

/-- IV.15. The long Augustinian testimony contains a typological argument in addition to a separate argument from charity and enmity. SCTA pl-l4d15c7-d1e155, pl-l4d15c7-d1e171. -/
theorem complete_deliverance_in_the_healing_examples_supplies_the_figure_for_integral_repentance {Fault : Type}
    (reserved : Fault)
    (renounced : Fault → Prop)
    (wholeHealing integralPenance : Prop)
    (figure : integralPenance → wholeHealing)
    (total : wholeHealing → ∀ f, renounced f)
    (retention : ¬ renounced reserved) :
    ¬ wholeHealing ∧ ¬ integralPenance := by
  have lacks : ¬ wholeHealing := fun all => retention (total all reserved)
  exact ⟨lacks, fun conversion => lacks (figure conversion)⟩

/-- IV.15. Judas provides an instance of regret distinguished from correcting the wrong; a subsequent act can manifest the failure to amend. SCTA pl-l4d15c7-d1e180, pl-l4d15c7-d1e183, pl-l4d15c7-d1e186, pl-l4d15c7-d1e195. -/
theorem judass_reported_regret_cannot_by_itself_establish_the_amendment_required_for_pardon {Person : Type}
    (judas : Person)
    (regrets amends grantedPardon : Person → Prop)
    (narrative : regrets judas)
    (failure : ¬ amends judas)
    (condition : ∀ p, grantedPardon p → amends p) :
    (regrets judas ∧ ¬ grantedPardon judas) ∧ ¬ (∀ p, regrets p → amends p) := by
  have denied : ¬ grantedPardon judas := fun h => failure (condition judas h)
  exact ⟨⟨narrative, denied⟩, fun verbal => failure (verbal judas narrative)⟩

/-- IV.15. Both editions make restitution obligatory where possible and distinguish moral amendment from the replacement of an irreplaceable thing. SCTA pl-l4d15c7-d1e195. -/
theorem the_irreplaceable_loss_and_the_returnable_good_require_different_acts_under_the_same_criterion_of_amendment {Case : Type}
    (lostLife retainedGood : Case)
    (canRestore restores repents pardoned desiresSatisfaction : Case → Prop)
    (penitent : repents lostLife)
    (irreversible : ¬ canRestore lostLife)
    (willingness : desiresSatisfaction lostLife)
    (available : canRestore retainedGood)
    (withheld : ¬ restores retainedGood)
    (restitution : ∀ c, canRestore c → repents c → restores c)
    (mercy : ∀ c, repents c → desiresSatisfaction c → pardoned c) :
    (pardoned lostLife ∧ ¬ canRestore lostLife) ∧ ¬ repents retainedGood := by
  have cases := inability_to_restore_the_identical_loss_differs_from_a_willing_refusal_of_possible_restitution lostLife retainedGood canRestore restores repents irreversible penitent available withheld restitution
  exact ⟨⟨mercy lostLife cases.1.1 willingness, cases.1.2⟩, cases.2⟩

/-- IV.14. The origin of penitential virtue in fear uses the received form of the verse. The birth image alone does not specify the positive salvific product. Ambrose supplies a distinct datum about renouncing entrenched vice. SCTA pl-l4d14c2-d1e112, pl-l4d14c2-d1e118. -/
theorem isaiahs_birth_image_supplies_the_stated_beginning_of_penance_under_the_reading_lombard_quotes {Text Act : Type}
    (quotation clementine : Text)
    (penance : Act)
    (birthImage namesSavingFruit explicitlyFromFear : Text → Prop)
    (underReading : Text → Act → Prop)
    (beginsInFear : Act → Prop)
    (words : birthImage quotation ∧ namesSavingFruit quotation ∧ explicitlyFromFear quotation)
    (comparison : birthImage clementine ∧ ¬ namesSavingFruit clementine)
    (application : underReading quotation penance)
    (interpretiveRule : ∀ t x, underReading t x → namesSavingFruit t → explicitlyFromFear t → beginsInFear x) :
    beginsInFear penance ∧ quotation ≠ clementine ∧ ¬ (∀ t, birthImage t → namesSavingFruit t) := by
  have beginning := interpretiveRule quotation penance application words.2.1 words.2.2
  exact ⟨beginning, fun same => comparison.2 (same ▸ words.2.1), fun transfer => comparison.2 (transfer clementine comparison.1)⟩

/-- IV.14. A saying attributed to Augustine speaks of repentance rendered fruitless by renewed fault. Lombard distinguishes the time of the will to amend from the later fault that obstructs the fruit. SCTA pl-l4d14c2-d1e152, pl-l4d14c2-d1e204. -/
theorem the_warning_against_fruitless_lament_leaves_open_a_prior_genuine_resolution {Stage : Type}
    (conversion relapse : Stage)
    (rightPurpose genuine falls fruitfulToEnd : Stage → Prop)
    (resolution : rightPurpose conversion)
    (criterion : ∀ t, rightPurpose t → genuine t)
    (thenClear : ¬ falls conversion)
    (later : falls relapse)
    (loss : ∀ t, falls t → ¬ fruitfulToEnd t) :
    conversion ≠ relapse ∧ genuine conversion ∧ ¬ fruitfulToEnd relapse ∧ ¬ (falls relapse → ¬ genuine conversion) := by
  have result := a_later_fall_can_interrupt_the_fruit_of_earlier_repentance_without_denoting_initial_pretense conversion relapse rightPurpose genuine falls fruitfulToEnd resolution criterion later loss
  exact ⟨fun same => thenClear (same ▸ later), result.1, result.2, fun retroactive => retroactive later result.1⟩

/-- IV.14. Lombard distinguishes inward penance as a virtue of the mind and outward penance as sacrament; he predicates a saving and justifying role of both and distinguishes baptism as sacrament alone in this division. SCTA pl-l4d14c1-d1e127. -/
theorem a_virtuous_inward_act_and_an_outward_sacramental_sign_can_share_a_saving_end_in_distinct_respects {Aspect : Type}
    (inward outward baptism : Aspect)
    (virtue sacramental saves justifies : Aspect → Prop)
    (mental : virtue inward)
    (outwardSign : sacramental outward)
    (washing : sacramental baptism ∧ ¬ virtue baptism)
    (both : ∀ x, (x = inward ∨ x = outward) → saves x ∧ justifies x) :
    (virtue inward ∧ saves inward ∧ justifies inward) ∧ (sacramental outward ∧ saves outward ∧ justifies outward) ∧ inward ≠ baptism ∧ ¬ (∀ x, sacramental x → virtue x) := by
  have inner := both inward (Or.inl rfl)
  have outer := both outward (Or.inr rfl)
  exact ⟨⟨mental, inner⟩, ⟨outwardSign, outer⟩, fun eq => washing.2 (eq ▸ mental), fun collapse => washing.2 (collapse baptism washing.1)⟩

/-- IV.14. John opens his preaching with penance and Jesus repeats the summons. This joint witness supplies a common teaching while leaving the signification of exterior acts a further question. SCTA pl-l4d14c1-d1e131, pl-l4d14c1-d1e134. -/
theorem two_proclaimed_beginnings_support_the_call_to_repent_without_deciding_the_status_of_every_exterior_act {Speaker Message Act : Type}
    (john jesus : Speaker)
    (call : Message)
    (firstMessage : Speaker → Message)
    (summonsRepentance : Message → Prop)
    (exterior : Act → Prop)
    (candidate : Act)
    (herald : firstMessage john = call)
    (truth : firstMessage jesus = call)
    (content : summonsRepentance call)
    (distinct : john ≠ jesus)
    (exampleAct : exterior candidate) :
    (∃ p q, p ≠ q ∧ firstMessage p = firstMessage q ∧ summonsRepentance (firstMessage p)) ∧ ((∃ sacred : Act → Prop, ∀ x, exterior x → sacred x) ∧ (∃ sacred : Act → Prop, exterior candidate ∧ ¬ sacred candidate)) := by
  exact ⟨⟨john, jesus, distinct, herald.trans truth.symm, herald.symm ▸ content⟩, ⟨⟨fun _ => True, fun _ _ => True.intro⟩, ⟨fun _ => False, exampleAct, fun h => h⟩⟩⟩

/-- IV.14. The Master addresses those estranged who seek restoration. The conditional necessity of repentance for them need not be imposed on someone who has retained integrity. SCTA pl-l4d14c1-d1e115, pl-l4d14c1-d1e118. -/
theorem the_requirement_for_reconciliation_after_a_fall_leaves_an_unbroken_baptismal_innocence_a_distinct_case {Person : Type}
    (returning faithful : Person)
    (christForm valid fallen needsRestoration baptizeAgain canUsePenance reconciled repents : Person → Prop)
    (first : christForm returning)
    (lapse : fallen returning)
    (validity : ∀ p, christForm p → valid p)
    (once : ∀ p, valid p → ¬ baptizeAgain p)
    (loss : ∀ p, fallen p → needsRestoration p)
    (remedy : ∀ p, needsRestoration p → canUsePenance p)
    (returningNow : reconciled returning)
    (necessary : ∀ p, fallen p → reconciled p → repents p)
    (intact : christForm faithful ∧ ¬ fallen faithful)
    (onlyForLoss : ∀ p, needsRestoration p → fallen p) :
    (repents returning ∧ canUsePenance returning ∧ ¬ baptizeAgain returning) ∧ (valid faithful ∧ ¬ needsRestoration faithful) ∧ ¬ (∀ p, valid p → needsRestoration p) := by
  have earlier := the_baptized_person_who_falls_can_receive_the_second_remedy_without_receiving_a_second_baptism returning christForm valid fallen needsRestoration baptizeAgain canUsePenance first lapse validity once loss remedy
  have kept := validity faithful intact.1
  have noLoss : ¬ needsRestoration faithful := fun need => intact.2 (onlyForLoss faithful need)
  exact ⟨⟨necessary returning lapse returningNow,earlier.1,earlier.2.1⟩,⟨kept,noLoss⟩,fun all => noLoss (all faithful kept)⟩

/-- IV.14. The integrity of the first voyage and the restoration of what was lost can terminate in present possession of a good under different histories. The metaphor does not rank penance second in a bare enumeration of rites. SCTA pl-l4d14c1-d1e118. -/
theorem jeromes_intact_ship_and_the_second_resource_after_loss_explain_two_different_histories_of_possession {Time : Type}
    (initial middle now : Time)
    (kept restored : Time → Prop)
    (integrity : ∀ t, kept t)
    (initialGift : restored initial)
    (shipwreck : ¬ restored middle)
    (remedy : restored now) :
    (kept now ∧ restored now) ∧ (∃ t, kept t ∧ ¬ restored t) ∧ initial ≠ middle ∧ middle ≠ now ∧ ¬ (∀ t, kept t ↔ restored t) := by
  have distinctFirst : initial ≠ middle := fun same => shipwreck (same ▸ initialGift)
  have distinctLast : middle ≠ now := fun same => shipwreck (same.symm ▸ remedy)
  exact ⟨⟨integrity now,remedy⟩,⟨middle,integrity middle,shipwreck⟩,distinctFirst,distinctLast,fun sameHistory => shipwreck ((sameHistory middle).1 (integrity middle))⟩

/-- IV.14. The operative summons is common to John and Jesus in Matthew. The perfect in the biblical witness and the future in the transmitted sentence in Lombard differ without changing the imperative. SCTA pl-l4d14c1-d1e134. -/
theorem a_shared_call_to_repent_can_survive_a_difference_in_the_tense_of_the_reason_given_for_it {Text Imperative Tense : Type}
    (john jesus citation : Text)
    (command : Text → Imperative)
    (reasonTense : Text → Tense)
    (repent : Imperative)
    (perfect future : Tense)
    (herald : command john = repent)
    (christ : command jesus = repent)
    (master : command citation = repent)
    (biblical : reasonTense john = perfect)
    (biblicalAgain : reasonTense jesus = perfect)
    (scholastic : reasonTense citation = future)
    (distinct : perfect ≠ future) :
    (command john = command jesus ∧ command jesus = command citation) ∧ (reasonTense john = reasonTense jesus ∧ reasonTense jesus ≠ reasonTense citation) ∧ ¬ (∀ x y, command x = command y → reasonTense x = reasonTense y) := by
  have different : reasonTense jesus ≠ reasonTense citation := fun same => distinct (biblicalAgain.symm.trans (same.trans scholastic))
  have shared := christ.trans master.symm
  exact ⟨⟨herald.trans christ.symm,shared⟩,⟨biblical.trans biblicalAgain.symm,different⟩,fun transfer => different (transfer jesus citation shared)⟩

/-- IV.15. Gregory’s published homily gives two illustrations of a hearer responding incompletely to exhortation. In one the avaricious person becomes generous but keeps his anger; in another impurity gives way to chastity while pride is retained. SCTA pl-l4d15c3-d1e151. -/
theorem gregorys_two_hearers_can_change_in_generosity_and_chastity_without_having_correspondingly_overcome_anger_and_pride {Person Fault : Type}
    (giver chastePerson : Person)
    (avarice anger impurity pride : Fault)
    (hears : Person → Prop)
    (abandons retains : Person → Fault → Prop)
    (helpsPoor guardsBody : Person → Prop)
    (listeners : hears giver ∧ hears chastePerson)
    (first : abandons giver avarice ∧ helpsPoor giver ∧ retains giver anger)
    (second : abandons chastePerson impurity ∧ guardsBody chastePerson ∧ retains chastePerson pride)
    (incompatible : ∀ p f, abandons p f → ¬ retains p f) :
    (avarice ≠ anger ∧ impurity ≠ pride) ∧ (∃ p, hears p ∧ helpsPoor p ∧ retains p anger) ∧ (∃ p, hears p ∧ guardsBody p ∧ retains p pride) ∧ ¬ (∀ p f, hears p → (∃ g, abandons p g) → ¬ retains p f) := by
  have unlike : ∀ p x y, abandons p x → retains p y → x ≠ y := fun p x y left right same => incompatible p y (same ▸ left) right
  exact ⟨⟨unlike giver avarice anger first.1 first.2.2,unlike chastePerson impurity pride second.1 second.2.2⟩,⟨giver,listeners.1,first.2.1,first.2.2⟩,⟨chastePerson,listeners.2,second.2.1,second.2.2⟩,fun all => all giver anger listeners.1 ⟨avarice,first.1⟩ first.2.2⟩

/-- IV.15. The retained wrong is hatred of a neighbor in the canonical and scholastic quotation. Lombard calls the cessation a divinely bestowed restraint, and excludes pardon of the abandoned offense while the obstacle is held deliberately. SCTA pl-l4d15c3-d1e151, pl-l4d15c3-d1e176. -/
theorem ceasing_one_act_while_hatred_is_retained_can_count_as_a_gift_of_restraint_without_being_partial_absolution {Fault : Type}
    (abandoned hatred : Fault)
    (formerly stillPractises pardoned receivesRestraint : Fault → Prop)
    (integral : Prop)
    (past : formerly abandoned)
    (stopped : ¬ stillPractises abandoned)
    (hates : stillPractises hatred)
    (integrity : integral → ¬ stillPractises hatred)
    (condition : ∀ f, pardoned f → integral)
    (restraintGift : ∀ f, formerly f → ¬ stillPractises f → receivesRestraint f) :
    (receivesRestraint abandoned ∧ ¬ pardoned abandoned) ∧ (formerly abandoned ∧ ¬ stillPractises abandoned ∧ stillPractises hatred) ∧ abandoned ≠ hatred ∧ ¬ (∀ f, receivesRestraint f → pardoned f) := by
  have rain := the_partly_watered_city_can_represent_abandonment_of_one_act_without_pardon_of_every_offense abandoned hatred formerly stillPractises pardoned integral past stopped hates integrity condition
  have aid := restraintGift abandoned rain.1.1 rain.1.2.1
  exact ⟨⟨aid,rain.1.2.2⟩,⟨rain.1.1,rain.1.2.1,hates⟩,rain.2,fun all => rain.1.2.2 (all abandoned aid)⟩

/-- IV.15. Ambrose’s consolation distinguishes relief through payment of penalties from absolution commended by merits. Lombard in his own Psalter as well as the Sentences takes the missing faith in this application to mean lack of consciousness of the fault. SCTA pl-l4d15c3-d1e160, pl-l4d15c3-d1e188. -/
theorem the_masters_consolation_for_an_unknown_fault_does_not_make_lack_of_faith_in_god_a_condition_of_relief {Person : Type}
    (sufferer : Person)
    (faith aware bearsPatiently acceptsAsPossible relieving receivesPenalty guilty vindicated : Person → Prop)
    (believer : faith sufferer)
    (unaware : ¬ aware sufferer)
    (endures : bearsPatiently sufferer)
    (suspects : acceptsAsPossible sufferer)
    (consolation : ∀ p, bearsPatiently p → acceptsAsPossible p → relieving p)
    (penalty : receivesPenalty sufferer)
    (fault : guilty sufferer)
    (innocence : ∀ p, vindicated p → ¬ guilty p) :
    (receivesPenalty sufferer ∧ faith sufferer ∧ ¬ aware sufferer ∧ relieving sufferer) ∧ (¬ aware sufferer ∧ ¬ vindicated sufferer) ∧ ¬ (∀ p, receivesPenalty p → relieving p → ¬ faith p) ∧ ¬ (∀ p, receivesPenalty p → relieving p → aware p) := by
  have relief := humble_acceptance_of_a_penalty_for_an_unrecognized_fault_does_not_require_unbelief_or_conscious_knowledge_of_that_fault sufferer faith aware bearsPatiently acceptsAsPossible relieving believer unaware endures suspects consolation
  have good := relief.1.2.2
  exact ⟨⟨penalty,believer,unaware,good⟩,⟨unaware,fun cleared => innocence sufferer cleared fault⟩,fun excludes => excludes sufferer penalty good believer,fun demands => unaware (demands sufferer penalty good)⟩

/-- IV.15. Jerome’s argument from the truth of the prophetic words concerns the named historical cases. The Master restricts its saving construal to those who, however briefly, repented during their affliction in faith in the God of the Hebrews. He contrasts an unamended grave offense. SCTA pl-l4d15c3-d1e112, pl-l4d15c3-d1e121, pl-l4d15c3-d1e139. -/
theorem repentance_even_at_the_time_of_affliction_restricts_the_masters_reading_of_jeromes_cases_of_temporal_judgment {Person : Type}
    (convert recalcitrant : Person)
    (afflicted believes repents briefly liable : Person → Prop)
    (first : afflicted convert ∧ believes convert ∧ repents convert ∧ briefly convert)
    (second : afflicted recalcitrant ∧ ¬ repents recalcitrant)
    (briefReturn : ∀ p, afflicted p → believes p → repents p → ¬ liable p)
    (graveUnamended : liable recalcitrant) :
    (briefly convert ∧ ¬ liable convert) ∧ (afflicted recalcitrant ∧ liable recalcitrant) ∧ convert ≠ recalcitrant ∧ ¬ (∀ p, afflicted p → ¬ liable p) ∧ ¬ (∀ p, briefly p → repents p → liable p) := by
  have saved := briefReturn convert first.1 first.2.1 first.2.2.1
  have distinct : convert ≠ recalcitrant := fun same => second.2 (same ▸ first.2.2.1)
  exact ⟨⟨first.2.2.2,saved⟩,⟨second.1,graveUnamended⟩,distinct,fun all => all recalcitrant second.1 graveUnamended,fun all => saved (all convert first.2.2.2 first.2.2.1)⟩

/-- IV.15. The Sentences reads Hebrews 6:1 of goods formerly alive which later sin made fruitless. The Master’s own commentary expressly also gives sins which kill the soul. Aquinas chooses this second referent for the verse when describing what penance abolishes. SCTA pl-l4d15c6-d1e143, pl-l4d15c6-d1e146. -/
theorem the_two_readings_of_dead_works_in_hebrews_concern_a_revived_good_and_an_abolished_sin_with_distinct_histories {Work : Type}
    (earlierGood sin : Work)
    (goodSoil fromCharity aliveAtFirst interrupted revived killsSoul abolished : Work → Prop)
    (sown : goodSoil earlierGood)
    (soil : ∀ w, goodSoil w → fromCharity w)
    (fault : ¬ fromCharity sin)
    (life : ∀ w, aliveAtFirst w ↔ fromCharity w)
    (laterSin : interrupted earlierGood)
    (restoration : ∀ w, aliveAtFirst w → interrupted w → revived w)
    (presupposition : ∀ w, revived w → aliveAtFirst w)
    (deathDealing : killsSoul sin)
    (penance : ∀ w, killsSoul w → abolished w) :
    (aliveAtFirst earlierGood ∧ interrupted earlierGood ∧ revived earlierGood) ∧ (killsSoul sin ∧ abolished sin ∧ ¬ revived sin) ∧ earlierGood ≠ sin ∧ ¬ (∀ w, abolished w → revived w) := by
  have harvest := the_reward_of_works_sown_in_good_soil_can_refer_to_charitable_works_revived_after_a_later_sin earlierGood sin goodSoil fromCharity aliveAtFirst interrupted revived sown soil fault life laterSin restoration presupposition
  have earlierLife := presupposition earlierGood harvest.1
  have removed := penance sin deathDealing
  exact ⟨⟨earlierLife,laterSin,harvest.1⟩,⟨deathDealing,removed,harvest.2.1⟩,harvest.2.2,fun all => harvest.2.1 (all sin removed)⟩

/-- IV.15. Jerome on Haggai gives both a small harvest corresponding to the little sown in good earth and complete hunger in the person he calls wholly apostate. The Master quotes the first comparison. SCTA pl-l4d15c6-d1e134. -/
theorem jeromes_little_harvest_is_a_counterexample_to_treating_every_mixture_of_bad_and_good_works_as_a_total_apostasy {Person Work : Type}
    (mixed apostate : Person)
    (good : Work)
    (sowedInGoodSoil reaps : Person → Work → Prop)
    (manyBad whollyApostate : Person → Prop)
    (first : manyBad mixed ∧ sowedInGoodSoil mixed good)
    (harvest : ∀ p w, sowedInGoodSoil p w → reaps p w)
    (second : whollyApostate apostate)
    (hunger : ∀ p, whollyApostate p → ∀ w, ¬ reaps p w) :
    (manyBad mixed ∧ reaps mixed good ∧ ¬ whollyApostate mixed) ∧ (∀ w, ¬ reaps apostate w) ∧ mixed ≠ apostate ∧ ¬ (∀ p, manyBad p → whollyApostate p) := by
  have fruit := harvest mixed good first.2
  have limited : ¬ whollyApostate mixed := fun h => hunger mixed h good fruit
  exact ⟨⟨first.1,fruit,limited⟩,hunger apostate second,fun same => limited (same.symm ▸ second),fun general => limited (general mixed first.1)⟩

/-- IV.15. The first interpretation of works done among many sins distinguishes being one person through time from doing the charitable work at the same time as persistence in mortal sin. SCTA pl-l4d15c6-d1e143, pl-l4d15c6-d1e146. -/
theorem the_earlier_works_among_many_sins_can_belong_to_one_person_at_different_times_without_being_done_in_concurrent_charity_and_grave_fault {Time Work : Type}
    (firstTime faultTime : Time)
    (good wrong : Work)
    (does : Time → Work → Prop)
    (inCharity graveFault : Time → Prop)
    (first : does firstTime good ∧ inCharity firstTime)
    (later : does faultTime wrong ∧ graveFault faultTime)
    (incompatible : ∀ t, graveFault t → ¬ inCharity t) :
    (does firstTime good ∧ does faultTime wrong) ∧ firstTime ≠ faultTime ∧ ¬ (∃ t, inCharity t ∧ graveFault t) ∧ ¬ (∀ t, does t wrong → inCharity t) := by
  have different : firstTime ≠ faultTime := fun same => incompatible faultTime later.2 (same ▸ first.2)
  exact ⟨⟨first.1,later.1⟩,different,fun ⟨t,alive,fallen⟩ => incompatible t fallen alive,fun all => incompatible faultTime later.2 (all faultTime later.1)⟩

/-- IV.14. The maxim cited under Ambrose describes ceasing as evidence of the correction of the heart in Ambrosiaster on 2 Corinthians. The Master’s purpose of amendment excludes the counterexample of an outwardly inactive person who still wills the fault. SCTA pl-l4d14c2-d1e183. -/
theorem a_pause_in_doing_the_wrong_can_lack_the_rejection_and_purpose_by_which_the_actually_amended_penitent_ceases {Person Fault : Type}
    (amended inactive : Person)
    (fault : Fault)
    (repents rejects wills commits : Person → Fault → Prop)
    (corrected : repents amended fault)
    (interruption : ¬ commits inactive fault)
    (retained : wills inactive fault)
    (purpose : ∀ p f, repents p f → rejects p f)
    (opposed : ∀ p f, rejects p f → ¬ wills p f)
    (inactiveAtConversion : ¬ commits amended fault) :
    (repents amended fault ∧ rejects amended fault ∧ ¬ wills amended fault) ∧ (¬ commits amended fault ∧ ¬ commits inactive fault) ∧ ¬ repents inactive fault ∧ ¬ (∀ p, (¬ commits p fault) → repents p fault) := by
  have sincere := true_repentance_excludes_deliberately_willing_a_grave_fault_at_the_time_of_repenting amended repents rejects wills purpose opposed fault corrected
  have noChange : ¬ repents inactive fault := fun turn => opposed inactive fault (purpose inactive fault turn) retained
  exact ⟨⟨corrected,purpose amended fault corrected,sincere⟩,⟨inactiveAtConversion,interruption⟩,noChange,fun pauses => noChange (pauses inactive interruption)⟩

/-- IV.14. Ambrose’s Psalm homily juxtaposes the past erring of the sheep with the present amendment. It calls recovering from an established vice an achievement of virtue and of grace. The pastoral context treats the renunciation as progress rather than the earlier lapse itself. SCTA pl-l4d14c2-d1e192. -/
theorem the_past_error_of_the_recovered_sheep_and_the_present_renunciation_distinguish_moral_progress_from_persistence {Stage : Type}
    (past now : Stage)
    (inError renounces progresses aided : Stage → Prop)
    (lost : inError past)
    (reform : renounces now)
    (abandons : ∀ t, renounces t → ¬ inError t)
    (growth : ∀ t, renounces t → progresses t)
    (grace : ∀ t, renounces t → aided t) :
    (inError past ∧ ¬ inError now) ∧ (progresses now ∧ aided now) ∧ past ≠ now ∧ ¬ (∀ t, inError t → renounces t) := by
  have healed := abandons now reform
  refine ⟨⟨lost,healed⟩,⟨growth now reform,grace now reform⟩,?_,?_⟩
  · intro same
    exact healed (same ▸ lost)
  · intro together
    exact abandons past (together past lost) lost

/-- IV.14. Quaracchi prints virtue or grace in the ensuing definition and notes V’s omission of the latter words. Magister has virtue alone in the definition but preserves the same preceding testimony linking actual amendment to heavenly grace. SCTA pl-l4d14c2-d1e192, pl-l4d14c2-d1e201. -/
theorem the_two_definitions_of_penance_differ_in_naming_grace_while_both_retain_the_earlier_ground_for_attributing_amendment_to_grace {Witness : Type}
    (printWitness shorter : Witness)
    (namesVirtueInDefinition namesGraceInDefinition quotesHeavenlyGrace : Witness → Prop)
    (renounces ordinarilyReformed receivesGrace : Prop)
    (verbal : namesVirtueInDefinition printWitness ∧ namesVirtueInDefinition shorter)
    (addition : namesGraceInDefinition printWitness)
    (absence : ¬ namesGraceInDefinition shorter)
    (homily : quotesHeavenlyGrace printWitness ∧ quotesHeavenlyGrace shorter)
    (caseOfChange : renounces)
    (amendment : renounces → ordinarilyReformed)
    (reading : ∀ w, quotesHeavenlyGrace w → renounces → receivesGrace) :
    (namesVirtueInDefinition printWitness ∧ namesVirtueInDefinition shorter) ∧ (ordinarilyReformed ∧ receivesGrace) ∧ printWitness ≠ shorter ∧ ¬ (∀ w, (¬ namesGraceInDefinition w) → ¬ quotesHeavenlyGrace w) := by
  refine ⟨verbal,⟨amendment caseOfChange,reading shorter homily.2 caseOfChange⟩,?_,?_⟩
  · intro same
    exact absence (same ▸ addition)
  · intro excludes
    exact excludes shorter absence homily.2

end Lombard
