import Scholasticism.Lombard.GraceVirtueAndExerciseArguments
namespace Lombard

/-- II.28.1–3. SCTA pl-l2d28c1-d1e108, pl-l2d28c2-d1e105, pl-l2d28c3-d1e108, pl-l2d28c3-d1e111, pl-l2d28c3-d1e114, pl-l2d28c3-d1e118, pl-l2d28c3-d1e121. The possibility of avoiding wrongdoing under aid fails to establish an unaided possibility. -/
theorem avoidability_with_aid_does_not_entail_avoidability_without_aid {Course : Type}
    (possible avoids aided : Course → Prop)
    (accountable : ∃ c, possible c ∧ avoids c)
    (necessity : ∀ c, possible c → avoids c → aided c) :
    (∃ c, possible c ∧ avoids c ∧ aided c) ∧ ¬ (∃ c, possible c ∧ avoids c ∧ ¬ aided c) := by
  obtain ⟨c, openCourse, succeeds⟩ := accountable
  exact ⟨⟨c, openCourse, succeeds, necessity c openCourse succeeds⟩, fun ⟨other, allowed, safe, alone⟩ => alone (necessity other allowed safe)⟩

/-- II.28.3 §§2–4. SCTA pl-l2d28c3-d1e124, pl-l2d28c3-d1e129, pl-l2d28c3-d1e132, pl-l2d28c3-d1e135. Both believing and doing good are ours as voluntary acts and gifts as to preparation. -/
theorem the_human_subject_of_belief_can_also_be_the_recipient_of_its_divine_gift {Act : Type}
    (belief : Act)
    (willed prepared ours given : Act → Prop)
    (consent : willed belief)
    (gift : prepared belief)
    (humanity : ∀ a, willed a → ours a)
    (grace : ∀ a, prepared a → given a) :
    (ours belief ∧ given belief) ∧ ¬ (∀ a, ours a → ¬ given a) := by
  have human := humanity belief consent
  have divine := grace belief gift
  exact ⟨⟨human, divine⟩, fun exclusive => exclusive belief human divine⟩

/-- II.28.3 §5. SCTA pl-l2d28c3-d1e139, pl-l2d28c3-d1e142. Natural receptivity in a person still lacking the gift is a counterexample to universal sufficiency. -/
theorem a_natural_capacity_for_faith_does_not_of_itself_supply_actual_faith {Person : Type}
    (unprepared : Person)
    (apt given believes : Person → Prop)
    (nature : apt unprepared)
    (absence : ¬ given unprepared)
    (actuality : ∀ p, believes p → given p) :
    apt unprepared ∧ ¬ (∀ p, apt p → believes p) := by
  exact ⟨nature, fun sufficient => absence (actuality unprepared (sufficient unprepared nature))⟩

/-- II.29.1 §§1–2. SCTA pl-l2d29c1-d1e108, pl-l2d29c1-d1e111. Distinguish operating grace as preparation from liberation of a will already enslaved. -/
theorem a_need_for_preparation_before_the_fall_does_not_presuppose_enslavement_to_sin {State : Type}
    (original : State)
    (needsPreparation needsRelease enslaved : State → Prop)
    (incomplete : needsPreparation original)
    (innocence : ¬ enslaved original)
    (release : ∀ s, needsRelease s → enslaved s) :
    needsPreparation original ∧ ¬ (∀ s, needsPreparation s → needsRelease s) := by
  exact ⟨incomplete, fun all => innocence (release original (all original incomplete))⟩

/-- II.29.3–5. SCTA pl-l2d29c3-d1e108, pl-l2d29c4-d1e108, pl-l2d29c5-d1e108. The exclusion and the conditional promise concern different courses. -/
theorem barring_the_unworthy_from_the_tree_does_not_remove_the_promise_to_the_obedient {Course : Type}
    (upright fallen : Course)
    (perseveres access lives : Course → Prop)
    (constancy : perseveres upright)
    (promise : ∀ c, perseveres c → access c ∧ lives c)
    (barred : ¬ access fallen) :
    lives upright ∧ fallen ≠ upright := by
  have faithful := promise upright constancy
  exact ⟨faithful.2, fun same => barred (same ▸ faithful.1)⟩

/-- II.29.6 §§1–2. SCTA pl-l2d29c6-d1e108, pl-l2d29c6-d1e111, pl-l2d29c6-d1e116, pl-l2d29c6-d1e120. A proposed requirement of repeated eating defeats the inference from one eating to settled immortality. -/
theorem one_eating_of_the_tree_need_not_confer_the_effect_assigned_to_repeated_eating {Course : Type}
    (garden : Course)
    (ate repeated secured : Course → Prop)
    (permittedFruit : ate garden)
    (once : ¬ repeated garden)
    (condition : ∀ c, secured c → repeated c) :
    ate garden ∧ ¬ (∀ c, ate c → secured c) := by
  exact ⟨permittedFruit, fun all => once (condition garden (all garden permittedFruit))⟩

/-- II.29. The two quotations given as Augustine come from the same paragraph of the sermon of Quodvultdeus, in the opposite order. The sermon names chastity, temperance, charity, and immortality before describing their loss. The inference from deprivation to previous possession concerns these gifts. SCTA pl-l2d29c2-d1e124. -/
theorem the_sermons_account_of_stripping_adam_distinguishes_original_possession_of_the_named_gifts_from_their_loss {Stage Gift : Type}
    (first fallen : Stage)
    (chastity temperance charity immortality : Gift)
    (lost : Gift → Prop)
    (has : Stage → Gift → Prop)
    (chaste : lost chastity)
    (temperate : lost temperance)
    (love : lost charity)
    (life : lost immortality)
    (deprivation : ∀ g, lost g → (has first g ∧ ¬ has fallen g)) :
    (has first chastity ∧ has first temperance ∧ has first charity ∧ has first immortality) ∧ (¬ has fallen chastity ∧ ¬ has fallen temperance ∧ ¬ has fallen charity ∧ ¬ has fallen immortality) ∧ (first ≠ fallen ∧ ¬ (∀ t, ¬ has t charity)) := by
  have chastityCase := deprivation chastity chaste
  have temperanceCase := deprivation temperance temperate
  have charityCase := deprivation charity love
  have immortalCase := deprivation immortality life
  have temporal := loss_at_the_fall_does_not_exclude_prior_virtue first fallen (fun t => has t charity) charityCase.1 charityCase.2
  exact ⟨⟨chastityCase.1,temperanceCase.1,charityCase.1,immortalCase.1⟩,⟨chastityCase.2,temperanceCase.2,charityCase.2,immortalCase.2⟩,temporal⟩

/-- II.29. Quaracchi I p.457 prints caritate, in keeping with the homily’s explicit love. The Aquinas Latin and Leonine V p.423 print claritate. Both scholastic texts attest chastity and temperance. Treating brightness as a third explicit textual witness to charity needs a separate premise. SCTA pl-l2d29c2-d1e124. -/
theorem the_homily_as_quoted_in_the_two_scholastic_works_identifies_two_virtues_in_common_but_only_one_quotation_explicitly_names_charity {Quality : Type}
    (chastity temperance charity brightness : Quality)
    (lombard aquinas : Quality → Prop)
    (lword : ∀ x, lombard x ↔ (x = chastity ∨ x = temperance ∨ x = charity))
    (aword : ∀ x, aquinas x ↔ (x = chastity ∨ x = temperance ∨ x = brightness))
    (dist1 : charity ≠ chastity)
    (dist2 : charity ≠ temperance)
    (dist3 : charity ≠ brightness) :
    (lombard chastity ∧ aquinas chastity ∧ lombard temperance ∧ aquinas temperance) ∧ (lombard charity ∧ aquinas brightness ∧ ¬ aquinas charity) ∧ ¬ (∀ x, lombard x → aquinas x) := by
  have inMaster := (lword charity).2 (Or.inr (Or.inr rfl))
  have missing : ¬ aquinas charity := fun h => ((aword charity).1 h).elim dist1 (fun rest => rest.elim dist2 dist3)
  exact ⟨⟨(lword chastity).2 (Or.inl rfl),(aword chastity).2 (Or.inl rfl),(lword temperance).2 (Or.inr (Or.inl rfl)),(aword temperance).2 (Or.inr (Or.inl rfl))⟩,⟨inMaster,(aword brightness).2 (Or.inr (Or.inr rfl)),missing⟩,fun all => missing (all charity inMaster)⟩

/-- II.29. Ambrose Ep.49.2 appeals to the mind’s adherence to God in an account about solitude. In On Psalm 118 IV.3 Adam before and after the fall is the voice of verse 25. Lombard adds to the earlier description of beatitude the premise that this degree of beatitude requires virtue. The two reasons have distinguishable conclusions. SCTA pl-l2d29c2-d1e127. -/
theorem ambroses_account_of_adams_adherence_and_his_reading_of_the_psalm_supply_distinct_reasons_for_the_masters_judgment_about_virtue {State : Type}
    (first fall : State)
    (adheres sins blessed hasVirtue : State → Prop)
    (attachment : adheres first)
    (fidelity : ∀ s, adheres s → ¬ sins s)
    (transgression : sins fall)
    (psalm : blessed first)
    (requirement : ∀ s, blessed s → hasVirtue s) :
    (adheres first ∧ ¬ sins first ∧ ¬ adheres fall) ∧ (blessed first ∧ hasVirtue first) ∧ (first ≠ fall ∧ ¬ (∀ s, ¬ hasVirtue s)) := by
  have faithful := fidelity first attachment
  have virtue := requirement first psalm
  exact ⟨⟨attachment,faithful,fun h => fidelity fall h transgression⟩,⟨psalm,virtue⟩,fun same => faithful (same.symm ▸ transgression),fun none => none first virtue⟩

/-- II.28. Lombard rejects the obtaining of first grace by preceding merits. Augustine reports the rival account in Retractations I.9.3. From the earlier necessity of consent and help for meritorious action and the meaning of first help, temporal priority for a meritorious claim is impossible. SCTA pl-l2d28c1-d1e111. -/
theorem an_act_that_requires_grace_to_be_meritorious_cannot_earn_the_first_help_before_that_help_is_received {Act : Type}
    (first : Nat)
    (whenAct : Act → Nat)
    (merits consents helped : Act → Prop)
    (voluntary : ∀ x, merits x → consents x)
    (need : ∀ x, merits x → helped x)
    (firstHelp : ∀ x, helped x → first ≤ whenAct x) :
    (∀ x, merits x → consents x ∧ first ≤ whenAct x) ∧ ¬ (∃ x, merits x ∧ whenAct x < first) ∧ (∀ x, whenAct x < first → ¬ merits x) := by
  have assisted := meritorious_act_requires_consent_and_aid merits consents helped voluntary need
  have order : ∀ x, merits x → consents x ∧ first ≤ whenAct x := by
    intro x h
    have access := assisted.1 x h
    exact ⟨access.1, firstHelp x access.2⟩
  have excluded := fun x (before : whenAct x < first) (merit : merits x) => (Nat.not_le_of_gt before) (order x merit).2
  exact ⟨order,fun ⟨x,m,t⟩ => excluded x t m,excluded⟩

/-- II.28. Augustine, On Heresies 88 and On the Grace of Christ I.29.30, takes easier as a comparison with another successful course at greater difficulty. Under that express reading the availability of the unaided performance belongs to the rival interpretation, whereas the Master asserts assistance is necessary. SCTA pl-l2d28c2-d1e105. -/
theorem a_difference_in_ease_between_two_successful_courses_already_assumes_the_disputed_unaided_success {Course : Type}
    (possible fulfills helped : Course → Prop)
    (difficulty : Course → Nat)
    (answerable : ∃ x, possible x ∧ fulfills x)
    (necessary : ∀ x, possible x → fulfills x → helped x) :
    (∃ x, possible x ∧ fulfills x ∧ helped x) ∧ ¬ (∃ x y, possible x ∧ fulfills x ∧ helped x ∧ possible y ∧ fulfills y ∧ ¬ helped y ∧ difficulty x < difficulty y) := by
  have outcomes := avoidability_with_aid_does_not_entail_avoidability_without_aid possible fulfills helped answerable necessary
  refine ⟨outcomes.1, ?_⟩
  rintro ⟨_, y, _, _, _, can, does, without, _⟩
  exact outcomes.2 ⟨y, can, does, without⟩

/-- II.28. The full prayer argument is intact in SCTA, Magister and the Quaracchi print I, p.453 §254. Lombard follows Augustine On Heresies 88.4. The omissions and displaced words in the Vetera Novis transcription obscure both the premise about charity and the first class of petition. SCTA pl-l2d28c2-d1e105. -/
theorem the_prayers_for_conversion_growth_and_perseverance_require_each_of_the_named_goods_to_be_askable_as_a_divine_gift {Person Gift : Type}
    (resister faithful : Person)
    (conversion increase perseverance : Gift)
    (asksGod canReceiveFromGod exclusivelySelf : Person → Gift → Prop)
    (firstPetition : asksGod resister conversion)
    (growthPetition : asksGod faithful increase)
    (lastPetition : asksGod faithful perseverance)
    (sound : ∀ p g, asksGod p g → canReceiveFromGod p g)
    (exclusive : ∀ p g, exclusivelySelf p g → ¬ canReceiveFromGod p g) :
    (canReceiveFromGod resister conversion ∧ canReceiveFromGod faithful increase ∧ canReceiveFromGod faithful perseverance) ∧ (¬ exclusivelySelf resister conversion ∧ ¬ exclusivelySelf faithful increase ∧ ¬ exclusivelySelf faithful perseverance) ∧ ¬ (∀ p g, asksGod p g → exclusivelySelf p g) := by
  have converts := sound resister conversion firstPetition
  have grows := sound faithful increase growthPetition
  have lasts := sound faithful perseverance lastPetition
  have notAlone := fun p g (gift : canReceiveFromGod p g) (h : exclusivelySelf p g) => exclusive p g h gift
  exact ⟨⟨converts,grows,lasts⟩,⟨notAlone resister conversion converts,notAlone faithful increase grows,notAlone faithful perseverance lasts⟩,fun all => notAlone resister conversion converts (all resister conversion firstPetition)⟩

/-- II.28. Lombard attributes the closing formula to Jerome writing to Damasus. The extant Profession of Faith is by Pelagius, addressed to Innocent and delivered after his death to Zosimus. Augustine quotes the same opening sentence and distinguishes two interpretations of the aid acknowledged. SCTA pl-l2d28c4-d1e108. -/
theorem the_profession_that_we_always_need_help_leaves_open_whether_the_help_acknowledged_includes_a_gift_of_charity {Reading : Type}
    (instruction inner : Reading)
    (grantsTeaching grantsCharity admitsHelp : Reading → Prop)
    (outward : grantsTeaching instruction)
    (limit : ¬ grantsCharity instruction)
    (inward : grantsCharity inner)
    (generalTeaching : ∀ r, grantsTeaching r → admitsHelp r)
    (generalCharity : ∀ r, grantsCharity r → admitsHelp r) :
    (admitsHelp instruction ∧ admitsHelp inner) ∧ instruction ≠ inner ∧ ¬ (∀ r, admitsHelp r → grantsCharity r) ∧ ¬ (∀ r, admitsHelp r → ¬ grantsCharity r) := by
  have first := generalTeaching instruction outward
  have second := generalCharity inner inward
  exact ⟨⟨first,second⟩, fun e => limit (e.symm ▸ inward),fun h => limit (h instruction first),fun h => h inner second inward⟩

/-- II.28. Augustine’s Retractations I.9.4 supplies two consecutive claims. The will is active in both sin and upright living. The mortal will needs liberation and assistance to live rightly. The qualification is retained in the Master’s quotation, whereas Aquinas I.82.2 s.c. uses the common agency to argue about necessity. SCTA pl-l2d28c3-d1e114. -/
theorem the_will_by_which_one_can_sin_or_live_rightly_needs_liberation_and_help_to_live_rightly {Course : Type}
    (wrong good : Course)
    (possible sins upright voluntary freed helped : Course → Prop)
    (acts : sins wrong ∧ upright good)
    (opposed : ∀ x, sins x → ¬ upright x)
    (agency : ∀ x, sins x ∨ upright x → voluntary x)
    (openGood : possible good)
    (liberation : ∀ x, upright x → freed x)
    (assistance : ∀ x, upright x → helped x) :
    (voluntary wrong ∧ voluntary good ∧ wrong ≠ good) ∧ (freed good ∧ helped good) ∧ ¬ (∃ x, possible x ∧ upright x ∧ ¬ helped x) ∧ ¬ (∀ x, voluntary x → upright x) := by
  have willWrong := agency wrong (Or.inl acts.1)
  have willGood := agency good (Or.inr acts.2)
  have notRight := opposed wrong acts.1
  have distinct : wrong ≠ good := fun eq => notRight (eq.symm ▸ acts.2)
  have options := avoidability_with_aid_does_not_entail_avoidability_without_aid possible upright helped ⟨good,openGood,acts.2⟩ (fun x _ h => assistance x h)
  exact ⟨⟨willWrong,willGood,distinct⟩,⟨liberation good acts.2,assistance good acts.2⟩,options.2,fun all => notRight (all wrong willWrong)⟩

/-- II.28. The Master restricts the maxim about inability to the hypothetical case Augustine was arguing against: an intrinsically bad nature that was never good and could never will good. This is a conditional use against the two-natures teaching, without an assertion of the existence of such a nature. SCTA pl-l2d28c3-d1e121. -/
theorem the_hypothetical_nature_which_could_never_will_good_lacks_the_condition_for_personal_blame_for_its_omission {Subject Origin : Type}
    (supposed : Subject)
    (darkness : Origin)
    (fromOrigin : Subject → Origin → Prop)
    (goodByChoice canWillGood didGood blamedForOmission : Subject → Prop)
    (hypothesis : fromOrigin supposed darkness → ¬ canWillGood supposed)
    (act : ∀ x, didGood x → goodByChoice x)
    (choice : ∀ x, goodByChoice x → canWillGood x)
    (imputation : ∀ x, blamedForOmission x → canWillGood x) :
    (fromOrigin supposed darkness → ¬ didGood supposed ∧ ¬ blamedForOmission supposed) ∧ (blamedForOmission supposed → ¬ fromOrigin supposed darkness) := by
  have excluded : fromOrigin supposed darkness → ¬ didGood supposed ∧ ¬ blamedForOmission supposed := by
    intro origin
    have unable := hypothesis origin
    exact ⟨fun done => unable (choice supposed (act supposed done)),fun charge => unable (imputation supposed charge)⟩
  exact ⟨excluded,fun charge origin => (excluded origin).2 charge⟩

/-- II.28. Pelagius extends a maxim about personal omission to infants. In Retractations I.15.5–6 Augustine answers expressly from the ancestor who really could have kept the command; the Master’s immediate response instead recovers the original anti-Manichaean scope. SCTA pl-l2d28c3-d1e118. -/
theorem the_objection_about_infants_conflates_blame_for_a_personal_omission_with_liability_by_origin {Person : Type}
    (infant ancestor : Person)
    (couldObey disobeyed ownFault liable : Person → Prop)
    (descends : Person → Person → Prop)
    (infantCapacity : ¬ couldObey infant)
    (first : couldObey ancestor ∧ disobeyed ancestor)
    (lineage : descends infant ancestor)
    (personal : ∀ x, ownFault x → couldObey x)
    (origin : ∀ x y, descends x y → couldObey y → disobeyed y → liable x) :
    (¬ ownFault infant ∧ liable infant) ∧ (ancestor ≠ infant ∧ couldObey ancestor ∧ disobeyed ancestor) ∧ ¬ (∀ x, liable x → ownFault x) := by
  have noPersonal : ¬ ownFault infant := fun h => infantCapacity (personal infant h)
  have byOrigin := origin infant ancestor lineage first.1 first.2
  have distinct : ancestor ≠ infant := fun equality => infantCapacity (equality ▸ first.1)
  exact ⟨⟨noPersonal,byOrigin⟩,⟨distinct,first⟩,fun all => noPersonal (all infant byOrigin)⟩

end Lombard
