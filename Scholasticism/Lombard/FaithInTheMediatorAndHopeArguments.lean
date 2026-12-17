import Scholasticism.Lombard.FaithAssentAndUnderstandingArguments
namespace Lombard

/-- III.25.1–3. The teacher’s explicit article and the learner’s veiled adherence. SCTA pl-l3d25c2-d1e115, pl-l3d25c2-d1e118, pl-l3d25c2-d1e121. -/
theorem veiled_assent_through_a_teacher_can_reach_an_article_the_learner_cannot_enumerate {Person Article : Type}
    (simple teacher : Person)
    (article : Article)
    (teaches believes lists : Person → Article → Prop)
    (trusts : Person → Person → Prop)
    (adherence : trusts simple teacher)
    (doctrine : teaches teacher article)
    (reception : ∀ p q a, trusts p q → teaches q a → believes p a)
    (limited : ¬ lists simple article) :
    believes simple article ∧ ¬ (∀ p a, believes p a → lists p a) := by
  have hearing := reception simple teacher article adherence doctrine
  exact ⟨hearing, fun all => limited (all simple article hearing)⟩

/-- III.25.4. Distinguish adherence to the event from knowledge of its date. SCTA pl-l3d25c4-d1e115, pl-l3d25c4-d1e127, pl-l3d25c4-d1e142, pl-l3d25c4-d1e155. -/
theorem cornelius_can_hold_the_incarnation_without_knowing_whether_it_is_already_past {Person : Type}
    (cornelius : Person)
    (accepts knowsFulfilled instructed : Person → Prop)
    (prior : accepts cornelius)
    (uncertain : ¬ knowsFulfilled cornelius)
    (preaching : ∀ p, accepts p → ¬ knowsFulfilled p → instructed p) :
    instructed cornelius ∧ ¬ (∀ p, accepts p → knowsFulfilled p) := by
  exact ⟨preaching cornelius prior uncertain, fun all => uncertain (all cornelius prior)⟩

/-- III.25.5. Necessary companionship does not make unformed faith and hope sufficient for charity. SCTA pl-l3d25c5-d1e133, pl-l3d25c5-d1e158. -/
theorem necessary_companions_of_charity_need_not_by_themselves_suffice_for_charity {Person : Type}
    (unformed : Person)
    (believes expects loves : Person → Prop)
    (accompany : ∀ p, loves p → believes p ∧ expects p)
    (assent : believes unformed)
    (expectation : expects unformed)
    (absence : ¬ loves unformed) :
    (∀ p, loves p → believes p ∧ expects p) ∧ ¬ (∀ p, believes p → expects p → loves p) := by
  exact ⟨accompany, fun enough => absence (enough unformed assent expectation)⟩

/-- III.26.2–3. Independent temporal and evaluative restrictions narrow the domain of hope. SCTA pl-l3d26c2-d1e115, pl-l3d26c3-d1e115, pl-l3d26c3-d1e118, pl-l3d26c3-d1e121, pl-l3d26c3-d1e128. -/
theorem a_past_good_or_another_persons_evil_can_be_believed_without_being_hoped_for {Object : Type}
    (passion harm : Object)
    (believed future good hoped :  Object → Prop)
    (belief : believed passion ∧ believed harm)
    (past : ¬ future passion)
    (evil : ¬ good harm)
    (character : ∀ x, hoped x → future x ∧ good x) :
    (believed passion ∧ ¬ hoped passion) ∧ (believed harm ∧ ¬ hoped harm) := by
  exact ⟨⟨belief.1, fun h => past (character passion h).1⟩, belief.2, fun h => evil (character harm h).2⟩

/-- III.26.4–5. Ordinary expectation can survive under a condition that excludes the virtue’s epistemic mode. SCTA pl-l3d26c4-d1e115, pl-l3d26c4-d1e118, pl-l3d26c5-d1e115. -/
theorem ordinary_expectation_of_resurrection_does_not_entail_faith_without_vision {Person : Type}
    (blessed : Person)
    (expects seesClearly faithVirtue : Person → Prop)
    (futureEvent : expects blessed)
    (vision : seesClearly blessed)
    (proper : ∀ p, faithVirtue p → ¬ seesClearly p) :
    ¬ faithVirtue blessed ∧ ¬ (∀ p, expects p → faithVirtue p) := by
  have complete : ¬ faithVirtue blessed := fun h => proper blessed h vision
  exact ⟨complete, fun all => complete (all blessed futureEvent)⟩

/-- III.25. Apply the distinction used for Christ’s apparently doubtful request in III.17. SCTA pl-l3d25c3-d1e121, pl-l3d25c3-d1e131. -/
theorem johns_question_does_not_by_itself_prove_ignorance_of_the_descent {Speaker : Type}
    (john : Speaker)
    (questioned appearsToDoubt trulyDoubts : Speaker → Prop)
    (query : questioned john)
    (appearance : appearsToDoubt john)
    (compassion : ¬ trulyDoubts john) :
    ¬ (∀ p, appearsToDoubt p → trulyDoubts p) ∧ ¬ (∀ p, questioned p → trulyDoubts p) := by
  have form := speech_that_appears_to_express_doubt_need_not_signify_actual_doubt john appearsToDoubt trulyDoubts appearance compassion
  exact ⟨form, fun rule => compassion (rule john query)⟩

/-- III.25. If equality in the present measure implied equality in permanence, the continuing charity of the blessed would entail the continuance of faith in the same sense. SCTA pl-l3d25c5-d1e115, pl-l3d25c5-d1e118. -/
theorem equality_in_the_present_measure_of_faith_and_charity_does_not_entail_equal_permanence {Virtue : Type}
    (faith charity : Virtue)
    (measure : Virtue → Nat)
    (remainsInVision : Virtue → Prop)
    (present : measure faith = measure charity)
    (passes : ¬ remainsInVision faith)
    (endures : remainsInVision charity) :
    ¬ (∀ x y, measure x = measure y → (remainsInVision x ↔ remainsInVision y)) := by
  exact fun transfer => passes ((transfer faith charity present).2 endures)

/-- III.26. The school tests the inference from believing the future resurrection by considering belief that it is past after judgment. SCTA pl-l3d26c4-d1e118. -/
theorem changing_from_future_to_past_does_not_restore_the_virtue_of_faith_where_the_event_is_clearly_known {Stage : Type}
    (before after : Stage)
    (assents clear hasFaith future past : Stage → Prop)
    (anticipation : future before ∧ assents before)
    (memory : past after ∧ assents after)
    (knowledge : clear before ∧ clear after)
    (mode : ∀ s, hasFaith s → ¬ clear s) :
    ((assents before ∧ ¬ hasFaith before) ∧ (assents after ∧ ¬ hasFaith after)) ∧ (future before ∧ past after) ∧ ¬ (∀ t, assents t → hasFaith t) := by
  have noBefore : ¬ hasFaith before := fun h => mode before h knowledge.1
  have noAfter : ¬ hasFaith after := fun h => mode after h knowledge.2
  exact ⟨⟨⟨anticipation.2, noBefore⟩, memory.2, noAfter⟩, ⟨anticipation.1, memory.1⟩, fun all => noAfter (all after memory.2)⟩

/-- III.25. Augustine argues from Cornelius’s prayer to some prior faith and from the mission of Peter against salvation without faith in Christ. SCTA pl-l3d25c4-d1e142, pl-l3d25c4-d1e155. -/
theorem augustines_two_inferences_from_corneliuss_prayer_and_peters_mission_have_different_conclusions {Person : Type}
    (cornelius : Person)
    (invokes hasFaith knowsFulfilled : Person → Prop)
    (peterSent salvationWithoutChrist : Prop)
    (prayer : invokes cornelius)
    (invocation : ∀ p, invokes p → hasFaith p)
    (beforeTeaching : ¬ knowsFulfilled cornelius)
    (mission : peterSent)
    (augustinianConditional : salvationWithoutChrist → ¬ peterSent) :
    (hasFaith cornelius ∧ ¬ knowsFulfilled cornelius) ∧ ¬ salvationWithoutChrist ∧ ¬ (∀ p, hasFaith p → knowsFulfilled p) := by
  have faith := invocation cornelius prayer
  exact ⟨⟨faith, beforeTeaching⟩, fun alternative => augustinianConditional alternative mission, fun all => beforeTeaching (all cornelius faith)⟩

/-- III.26. The definition allows merits to precede the expected good even when they do not precede this act of hope. The absence of merit on both timings leaves the expectation open to the charge of presumption. SCTA pl-l3d26c1-d1e115. -/
theorem distinguishing_merit_before_the_good_from_merit_before_the_act_of_hope {Person : Type}
    (expecter : Person)
    (expects grace meritBeforeHope meritBeforeGood hope presumptuous : Person → Prop)
    (expectsGood : expects expecter)
    (gift : grace expecter)
    (laterMerit : meritBeforeGood expecter)
    (noneEarlier : ¬ meritBeforeHope expecter)
    (account : ∀ p, hope p ↔ (expects p ∧ grace p ∧ (meritBeforeHope p ∨ meritBeforeGood p)))
    (warning : ∀ p, expects p → ¬ meritBeforeHope p → ¬ meritBeforeGood p → presumptuous p) :
    hope expecter ∧ ¬ (∀ p, hope p → meritBeforeHope p) ∧ (∀ p, expects p → ¬ meritBeforeHope p → ¬ meritBeforeGood p → presumptuous p ∧ ¬ hope p) := by
  have genuine := (account expecter).2 ⟨expectsGood, gift, Or.inr laterMerit⟩
  refine ⟨genuine, fun all => noneEarlier (all expecter genuine), ?_⟩
  intro p expecting noFirst noSecond
  refine ⟨warning p expecting noFirst noSecond, ?_⟩
  intro hopeful
  exact ((account p).1 hopeful).2.2.elim noFirst noSecond

/-- III.26. Augustine identifies a feature common to faith and hope and adds that believing extends to the affairs of others. Lombard retains the distinct restrictions on proper hope. SCTA pl-l3d26c2-d1e118, pl-l3d26c3-d1e125. -/
theorem faith_and_hope_agree_on_what_is_unseen_without_agreeing_on_all_their_objects {Object : Type}
    (passion harm : Object)
    (believed hoped visible future good anothers : Object → Prop)
    (belief : believed passion ∧ believed harm)
    (unseenFaith : ∀ x, believed x → ¬ visible x)
    (unseenHope : ∀ x, hoped x → ¬ visible x)
    (past : ¬ future passion)
    (evil : ¬ good harm)
    (elsewhere : anothers harm)
    (character : ∀ x, hoped x → future x ∧ good x) :
    (∀ x, visible x → ¬ believed x ∧ ¬ hoped x) ∧ (∃ x, anothers x ∧ believed x ∧ ¬ visible x ∧ ¬ hoped x) ∧ ¬ (∀ x, believed x → hoped x) := by
  obtain ⟨pastCase, otherCase⟩ := a_past_good_or_another_persons_evil_can_be_believed_without_being_hoped_for passion harm believed future good hoped belief past evil character
  refine ⟨fun x seen => ⟨fun f => unseenFaith x f seen, fun h => unseenHope x h seen⟩, ?_, ?_⟩
  · exact ⟨harm, elsewhere, otherCase.1, unseenFaith harm otherCase.1, otherCase.2⟩
  · exact fun same => pastCase.2 (same passion pastCase.1)

/-- III.25. Hebrews’ two requirements for one who approaches God are combined with Augustine’s account of deliverance through the mediator, covering those who lived before his advent. SCTA pl-l3d25c1-d1e118, pl-l3d25c1-d1e124, pl-l3d25c1-d1e128, pl-l3d25c1-d1e131, pl-l3d25c1-d1e155, pl-l3d25c1-d1e179. -/
theorem the_generality_of_hebrews_on_god_and_reward_does_not_dispense_with_faith_in_the_mediator {Person : Type}
    (saved approaches believesGod believesReward mediatorFaith : Person → Prop)
    (access : ∀ p, saved p → approaches p)
    (hebrews : ∀ p, approaches p → believesGod p ∧ believesReward p)
    (remedy : ∀ p, saved p → mediatorFaith p) :
    (∀ p, saved p → believesGod p ∧ believesReward p ∧ mediatorFaith p) ∧ (∀ p, believesGod p ∧ believesReward p ∧ ¬ mediatorFaith p → ¬ saved p) ∧ ((∀ p, believesGod p → believesReward p → saved p) → (∀ p, believesGod p → believesReward p → mediatorFaith p)) := by
  refine ⟨?_, fun p bare life => bare.2.2 (remedy p life), fun suff p theism reward => remedy p (suff p theism reward)⟩
  intro p life
  obtain ⟨theism, reward⟩ := hebrews p (access p life)
  exact ⟨theism, reward, remedy p life⟩

/-- III.25. The Incarnation, death and resurrection are prospective for the ancient faithful and accomplished for later believers. Both await the judgment of the same mediator. SCTA pl-l3d25c1-d1e131, pl-l3d25c1-d1e161. -/
theorem the_two_generations_believe_in_the_same_mediator_with_distinct_temporal_judgments_about_the_same_events {Era Event Person : Type}
    (earlier later : Era)
    (birth death rising lastAssize : Event)
    (mediator : Person)
    (believedAsFuture believedAsPast : Era → Event → Prop)
    (subject : Event → Person)
    (first : ∀ e, (e = birth ∨ e = death ∨ e = rising) → believedAsFuture earlier e)
    (laterProfession : ∀ e, (e = birth ∨ e = death ∨ e = rising) → believedAsPast later e)
    (incompatible : ∀ t e, believedAsPast t e → ¬ believedAsFuture t e)
    (commonExpectation : believedAsFuture earlier lastAssize ∧ believedAsFuture later lastAssize)
    (onePerson : ∀ e, (e = birth ∨ e = death ∨ e = rising ∨ e = lastAssize) → subject e = mediator) :
    (∀ e, (e = birth ∨ e = death ∨ e = rising) → believedAsFuture earlier e ∧ believedAsPast later e ∧ subject e = subject lastAssize) ∧ (believedAsFuture earlier lastAssize ∧ believedAsFuture later lastAssize) ∧ ¬ (∀ e, believedAsFuture earlier e → believedAsFuture later e) := by
  refine ⟨?_, commonExpectation, ?_⟩
  · intro e event
    have four : e = birth ∨ e = death ∨ e = rising ∨ e = lastAssize := by rcases event with h | h | h <;> simp [h]
    exact ⟨first e event, laterProfession e event, (onePerson e four).trans (onePerson lastAssize (Or.inr (Or.inr (Or.inr rfl)))).symm⟩
  · intro same
    exact incompatible later birth (laterProfession birth (Or.inl rfl)) (same birth (first birth (Or.inl rfl)))

/-- III.25. Gregory takes those before and after Christ in the procession as two groups of the elect petitioning the same mediator for salvation. The identification of historical groups is an interpretive premise. SCTA pl-l3d25c1-d1e167. -/
theorem gregory_reads_the_two_groups_around_christ_as_directing_the_same_petition_to_one_recipient {Group Era Person : Type}
    (front rear : Group)
    (ancient later : Era)
    (christ : Person)
    (signifies : Group → Era)
    (addresses : Group → Person)
    (petitions : Era → Person → Prop)
    (typology : signifies front = ancient ∧ signifies rear = later)
    (acclamation : addresses front = christ ∧ addresses rear = christ)
    (reading : ∀ g, petitions (signifies g) (addresses g))
    (periods : ancient ≠ later) :
    (petitions ancient christ ∧ petitions later christ) ∧ front ≠ rear ∧ (∃ p, petitions ancient p ∧ petitions later p) := by
  have earlier := reading front
  have following := reading rear
  rw [typology.1, acclamation.1] at earlier
  rw [typology.2, acclamation.2] at following
  exact ⟨⟨earlier, following⟩, fun same => periods (typology.1.symm.trans ((congrArg signifies same).trans typology.2)), ⟨christ, earlier, following⟩⟩

/-- III.25. With Trinitarian faith held fixed, the four-article and two-article proposals admit different explicit profession profiles. This comparison does not establish that either minimum is definitive. SCTA pl-l3d25c3-d1e115, pl-l3d25c3-d1e118, pl-l3d25c3-d1e121. -/
theorem the_two_reported_measures_of_explicit_faith_before_the_advent_have_different_article_requirements {Person : Type}
    (hearer : Person)
    (trinity birth death rising lastAssize fourProposal twoProposal : Person → Prop)
    (four : ∀ p, fourProposal p ↔ (trinity p ∧ birth p ∧ death p ∧ rising p ∧ lastAssize p))
    (two : ∀ p, twoProposal p ↔ (trinity p ∧ birth p ∧ lastAssize p))
    (hypothesis : trinity hearer ∧ birth hearer ∧ lastAssize hearer)
    (unprofessed : ¬ death hearer) :
    (∀ p, fourProposal p → twoProposal p) ∧ (twoProposal hearer ∧ ¬ fourProposal hearer) ∧ ¬ (∀ p, twoProposal p → fourProposal p) := by
  have shorter := (two hearer).2 hypothesis
  have longer : ¬ fourProposal hearer := fun yes => unprofessed ((four hearer).1 yes).2.2.1
  refine ⟨?_, ⟨shorter, longer⟩, fun all => longer (all hearer shorter)⟩
  intro p yes
  obtain ⟨tri, born, _, _, last⟩ := (four p).1 yes
  exact (two p).2 ⟨tri, born, last⟩

/-- III.26. For the resurrection of Christ’s body, present clear knowledge and future bodily realization answer different questions. The expectation expressed in the psalm is consistent with that difference. SCTA pl-l3d26c4-d1e118. -/
theorem the_future_resurrection_can_be_clearly_known_without_being_already_possessed {Person Good : Type}
    (christ : Person)
    (resurrection : Good)
    (clear possessed expects : Person → Good → Prop)
    (downToBeGiven : Person → Good → Prop)
    (vision : clear christ resurrection)
    (future : ¬ possessed christ resurrection)
    (awaited : downToBeGiven christ resurrection)
    (anticipation : ∀ p g, downToBeGiven p g → ¬ possessed p g → expects p g) :
    (clear christ resurrection ∧ expects christ resurrection ∧ ¬ possessed christ resurrection) ∧ ¬ (∀ p g, clear p g → possessed p g) := by
  have expectation := anticipation christ resurrection awaited future
  exact ⟨⟨vision,expectation,future⟩,fun already => future (already christ resurrection vision)⟩

/-- III.26. The text distinguishes ordinary expectation from faith and hope as virtues. Christ sees clearly, enjoys God and still expects future resurrection. Aquinas formalizes two different exclusion tests in his parallel discussion. SCTA pl-l3d26c4-d1e118. -/
theorem present_fruition_and_clear_knowledge_exclude_the_two_theological_virtues_on_distinct_grounds {Person Good : Type}
    (christ : Person)
    (fruition resurrection : Good)
    (possesses expects : Person → Good → Prop)
    (seesClearly faithVirtue hopeVirtue : Person → Prop)
    (knowledge : seesClearly christ)
    (future : expects christ resurrection)
    (enjoyment : possesses christ fruition)
    (bodily : ¬ possesses christ resurrection)
    (faith : ∀ p, faithVirtue p → ¬ seesClearly p)
    (hope : ∀ p, hopeVirtue p → ¬ possesses p fruition) :
    (¬ faithVirtue christ ∧ ¬ hopeVirtue christ) ∧ (fruition ≠ resurrection ∧ expects christ resurrection) ∧ ¬ (∀ p, expects p resurrection → hopeVirtue p) := by
  have known := ordinary_expectation_of_resurrection_does_not_entail_faith_without_vision christ (fun p => expects p resurrection) seesClearly faithVirtue future knowledge faith
  have possession : ¬ hopeVirtue christ := fun h => hope christ h enjoyment
  exact ⟨⟨known.1,possession⟩,⟨fun same => bodily (same ▸ enjoyment),future⟩,fun universal => possession (universal christ future)⟩

/-- III.26. The initial prayer of Psalm 30 is attributed to Christ. The ordinary and great glosses treat the shared voice of Christ and his members. Its first-person form alone does not identify theological hope in each speaker. SCTA pl-l3d26c4-d1e118. -/
theorem a_common_psalmic_voice_can_belong_to_head_and_members_without_giving_each_the_same_mode_of_hope {Person : Type}
    (head member : Person)
    (voicesPrayer enjoysGod theologicalHope : Person → Prop)
    (psalm : voicesPrayer head ∧ voicesPrayer member)
    (already : enjoysGod head)
    (pilgrim : theologicalHope member)
    (properHope : ∀ p, theologicalHope p → ¬ enjoysGod p) :
    (voicesPrayer head ∧ voicesPrayer member ∧ head ≠ member) ∧ (¬ theologicalHope head ∧ theologicalHope member) ∧ ¬ (∀ p, voicesPrayer p → theologicalHope p) := by
  have excluded : ¬ theologicalHope head := fun h => properHope head h already
  exact ⟨⟨psalm.1,psalm.2,fun same => excluded (same ▸ pilgrim)⟩,⟨excluded,pilgrim⟩,fun general => excluded (general head psalm.1)⟩

/-- III.26. The return to the question refers to Christ’s clear sight of the things believed and his present enjoyment of God, alongside the still future resurrection of his body. Charity remains. The opening objection cannot count either absent wayfaring virtue as required in this state. SCTA pl-l3d26c4-d1e115, pl-l3d26c4-d1e118. -/
theorem the_vision_and_fruition_of_christ_resolve_the_opening_objection_about_a_fullness_that_includes_charity {Person Gift Good : Type}
    (christ : Person)
    (faithGift hopeGift charity : Gift)
    (fruition resurrection : Good)
    (possesses expects : Person → Good → Prop)
    (seesClearly : Person → Prop)
    (hasGift : Person → Gift → Prop)
    (required : Gift → Prop)
    (full : Prop)
    (knowledge : seesClearly christ)
    (future : expects christ resurrection)
    (enjoyment : possesses christ fruition)
    (bodily : ¬ possesses christ resurrection)
    (faith : ∀ p, hasGift p faithGift → ¬ seesClearly p)
    (hope : ∀ p, hasGift p hopeGift → ¬ possesses p fruition)
    (plenitude : full)
    (coverage : full → ∀ g, required g → hasGift christ g)
    (love : hasGift christ charity) :
    (full ∧ hasGift christ charity) ∧ (¬ hasGift christ faithGift ∧ ¬ hasGift christ hopeGift) ∧ (¬ required faithGift ∧ ¬ required hopeGift) ∧ (fruition ≠ resurrection ∧ expects christ resurrection) := by
  have virtues := present_fruition_and_clear_knowledge_exclude_the_two_theological_virtues_on_distinct_grounds christ fruition resurrection possesses expects seesClearly (fun p => hasGift p faithGift) (fun p => hasGift p hopeGift) knowledge future enjoyment bodily faith hope
  have question := the_objection_about_fullness_requires_faith_or_hope_to_belong_to_the_gifts_demanded_in_the_state_in_question faithGift hopeGift charity required (hasGift christ) full coverage love virtues.1.1 virtues.1.2
  exact ⟨⟨plenitude,love⟩,virtues.1,question.2.1 plenitude,virtues.2.1⟩

/-- III.26. The Master allows faith and theological hope to the earlier patriarchs because open vision of God was still a future good for them. Their transition at the Passion differs from Christ’s clear knowledge and enjoyment while his own resurrection was yet future. SCTA pl-l3d26c5-d1e115. -/
theorem the_patriarchs_waiting_for_clear_vision_and_christ_awaiting_resurrection_do_not_await_the_same_unpossessed_good {Person Stage Good : Type}
    (christ patriarch : Person)
    (before after : Stage)
    (divineVision rising : Good)
    (possesses expects : Person → Stage → Good → Prop)
    (seesGod : Person → Stage → Prop)
    (waits : expects patriarch before divineVision)
    (privation : ¬ possesses patriarch before divineVision)
    (release : possesses patriarch after divineVision)
    (fruition : possesses christ before divineVision)
    (awaitsBody : expects christ before rising)
    (bodyFuture : ¬ possesses christ before rising)
    (vision : ∀ p t, seesGod p t ↔ possesses p t divineVision) :
    (expects patriarch before divineVision ∧ ¬ seesGod patriarch before ∧ seesGod patriarch after) ∧ (seesGod christ before ∧ expects christ before rising ∧ ¬ possesses christ before rising) ∧ (divineVision ≠ rising ∧ before ≠ after ∧ patriarch ≠ christ) := by
  have noView : ¬ seesGod patriarch before := fun h => privation ((vision patriarch before).1 h)
  refine ⟨⟨waits,noView,(vision patriarch after).2 release⟩,⟨(vision christ before).2 fruition,awaitsBody,bodyFuture⟩,?_,?_,?_⟩
  · intro same
    exact bodyFuture (same ▸ fruition)
  · intro same
    exact privation (same ▸ release)
  · intro same
    exact privation (same ▸ fruition)

end Lombard
