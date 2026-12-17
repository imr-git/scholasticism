import Scholasticism.Lombard.DeathAndPersonalUnionArguments
namespace Lombard

/-- III.23.3–6. Under Lombard’s preferred persistence account, one quality can be unformed at an earlier stage and virtuous later. SCTA pl-l3d23c3-d1e112, pl-l3d23c3-d1e137, pl-l3d23c3-d1e161, pl-l3d23c4-d1e115, pl-l3d23c4-d1e124, pl-l3d23c4-d1e128, pl-l3d23c5-d1e115. -/
theorem persisting_assent_can_become_virtuous_when_charity_supervenes {Time : Type}
    (before after : Time)
    (assent charity virtuous : Time → Prop)
    (continuous : assent before ∧ assent after)
    (formerly : ¬ charity before)
    (gift : charity after)
    (criterion : ∀ t, virtuous t ↔ assent t ∧ charity t) :
    (assent before ∧ ¬ virtuous before) ∧ virtuous after := by
  exact ⟨⟨continuous.1, fun v => formerly ((criterion before).1 v).2⟩, (criterion after).2 ⟨continuous.2, gift⟩⟩

/-- III.23.7–8. The reflexively evident act of belief differs from its unseen object. SCTA pl-l3d23c7-d1e115, pl-l3d23c7-d1e118, pl-l3d23c7-d1e127, pl-l3d23c7-d1e143, pl-l3d23c7-d1e152, pl-l3d23c7-d1e158, pl-l3d23c7-d1e167, pl-l3d23c8-d1e112, pl-l3d23c9-d1e158. -/
theorem awareness_of_ones_own_faith_does_not_make_its_object_visible {Item : Type}
    (habit article : Item)
    (seen believed : Item → Prop)
    (reflection : seen habit)
    (assent : believed article)
    (proper : ∀ x, believed x → ¬ seen x) :
    habit ≠ article ∧ (∃ x, believed x ∧ ¬ seen x) := by
  have unseen := proper article assent
  exact ⟨fun eq => unseen (eq ▸ reflection), ⟨article, assent, unseen⟩⟩

/-- III.23.8–9. One-way dependence of hopeful expectation on belief and a separate necessity of charity for virtuous faith. SCTA pl-l3d23c8-d1e112, pl-l3d23c8-d1e130, pl-l3d23c8-d1e148, pl-l3d23c9-d1e115, pl-l3d23c9-d1e118, pl-l3d23c9-d1e140, pl-l3d23c9-d1e152. -/
theorem the_priority_of_believing_for_hoping_does_not_reverse_charitys_role_in_living_faith {Object : Type}
    (feared : Object)
    (believe hope : Object → Prop)
    (charity formedFaith : Prop)
    (precondition : ∀ x, hope x → believe x)
    (expected : believe feared)
    (unwelcome : ¬ hope feared)
    (form : formedFaith → charity) :
    (∀ x, hope x → believe x) ∧ ¬ (∀ x, believe x → hope x) ∧ (¬ charity → ¬ formedFaith) := by
  exact ⟨precondition, fun all => unwelcome (all feared expected), fun absent formed => absent (form formed)⟩

/-- III.24.1–2. A present sign and the object of the assent occasioned by it have different epistemic profiles. SCTA pl-l3d24c1-d1e115, pl-l3d24c1-d1e121, pl-l3d24c1-d1e136, pl-l3d24c1-d1e143, pl-l3d24c2-d1e115, pl-l3d24c2-d1e118. -/
theorem seeing_a_sign_can_support_belief_in_something_the_senses_do_not_reach {Object : Type}
    (sign mystery : Object)
    (visible believed : Object → Prop)
    (grounds : Object → Object → Prop)
    (appearance : visible sign)
    (hidden : ¬ visible mystery)
    (evidence : grounds sign mystery)
    (response : ∀ x y, visible x → grounds x y → believed y) :
    (believed mystery ∧ ¬ visible mystery) ∧ sign ≠ mystery := by
  exact ⟨⟨response sign mystery appearance evidence, hidden⟩, fun eq => hidden (eq ▸ appearance)⟩

/-- III.24.3. Partial grasp and full knowledge have different roles in belief. SCTA pl-l3d24c3-d1e115, pl-l3d24c3-d1e118, pl-l3d24c3-d1e133, pl-l3d24c3-d1e146, pl-l3d24c3-d1e155, pl-l3d24c3-d1e164, pl-l3d24c3-d1e167, pl-l3d24c3-d1e170, pl-l3d24c3-d1e179, pl-l3d24c3-d1e183. -/
theorem one_can_believe_with_partial_understanding_before_full_knowledge {Object : Type}
    (mystery : Object)
    (believed someGrasp fullyKnown : Object → Prop)
    (faith : believed mystery)
    (preaching : ∀ x, believed x → someGrasp x)
    (incomplete : ¬ fullyKnown mystery) :
    someGrasp mystery ∧ ¬ (∀ x, believed x → fullyKnown x) ∧ ¬ (∀ x, believed x → ¬ someGrasp x) := by
  have meaning := preaching mystery faith
  exact ⟨meaning, fun all => incomplete (all mystery faith), fun all => all mystery faith meaning⟩

/-- III.23. The same hearer can falsify two implications. SCTA pl-l3d23c4-d1e115, pl-l3d23c4-d1e121, pl-l3d23c4-d1e124, pl-l3d23c4-d1e128. -/
theorem assenting_to_what_god_says_does_not_alone_establish_adherence_by_love {Person : Type}
    (hearer : Person)
    (assents recognizes adheres : Person → Prop)
    (testimony : assents hearer)
    (recognition : recognizes hearer)
    (withoutLove : ¬ adheres hearer) :
    ¬ (∀ p, assents p → adheres p) ∧ ¬ (∀ p, recognizes p → adheres p) := by
  exact ⟨fun suffice => withoutLove (suffice hearer testimony), fun suffice => withoutLove (suffice hearer recognition)⟩

/-- III.23. Each individual has a habit of faith, common to the faithful by kind. SCTA pl-l3d23c6-d1e124, pl-l3d23c6-d1e127. -/
theorem distinct_habits_of_one_kind_account_for_the_common_faith_of_two_believers {Person Habit Kind : Type}
    (first second : Person)
    (habit : Person → Habit)
    (bearer : Habit → Person)
    (kind : Habit → Kind)
    (distinct : first ≠ second)
    (held : ∀ p, bearer (habit p) = p)
    (faith : kind (habit first) = kind (habit second)) :
    habit first ≠ habit second ∧ (∃ x y, x ≠ y ∧ kind x = kind y) := by
  have apart : habit first ≠ habit second := by
    intro equal
    exact distinct ((held first).symm.trans ((congrArg bearer equal).trans (held second)))
  exact ⟨apart, ⟨habit first, habit second, apart, faith⟩⟩

/-- III.23. The account of what is unseen is restricted by what it pertains to religion to believe. The cited harmless ignorance supplies the counterexample to unrestricted religious obligation. SCTA pl-l3d23c2-d1e115. -/
theorem a_harmlessly_unknown_unseen_fact_excludes_making_all_the_unseen_articles_of_required_faith {Object : Type}
    (ordinary article : Object)
    (visible ignored required deviatesThroughIgnorance : Object → Prop)
    (hidden : ¬ visible ordinary)
    (ignorance : ignored ordinary)
    (harmless : ¬ deviatesThroughIgnorance ordinary)
    (obligation : ∀ x, required x → ignored x → deviatesThroughIgnorance x)
    (articleOfFaith : required article)
    (unseen : ¬ visible article) :
    (∃ x, ¬ visible x ∧ ¬ required x) ∧ ¬ (∀ x, ¬ visible x → required x) ∧ article ≠ ordinary ∧ ¬ visible article := by
  have optional : ¬ required ordinary := fun need => harmless (obligation ordinary need ignorance)
  exact ⟨⟨ordinary, hidden, optional⟩, fun all => optional (all ordinary hidden), fun same => optional (same ▸ articleOfFaith), unseen⟩

/-- III.23. Hebrews 11:1 can supply a description shared by faith and hope, or a proper description of faith as foundation. Neither construction identifies their acts or licenses living faith without hope and charity. Compare pl-l3d23c8-d1e112, pl-l3d23c8-d1e130, and pl-l3d23c8-d1e148. SCTA pl-l3d23c8-d1e127. -/
theorem the_two_readings_of_hebrews_preserve_both_the_distinction_of_faith_from_hope_and_their_coexistence {Virtue Object : Type}
    (faith hope : Virtue)
    (unwelcome : Object)
    (act : Virtue → Object → Prop)
    (broad foundation : Virtue → Prop)
    (living hopeful loving : Prop)
    (shared : broad faith ∧ broad hope)
    (proper : foundation faith ∧ ¬ foundation hope)
    (presupposes : ∀ x, act hope x → act faith x)
    (believed : act faith unwelcome)
    (unhoped : ¬ act hope unwelcome)
    (charity : living → loving)
    (together : living → hopeful) :
    (broad faith ∧ broad hope ∧ faith ≠ hope) ∧ (foundation faith ∧ ¬ foundation hope) ∧ ¬ (∀ x, act faith x → act hope x) ∧ (living → hopeful ∧ loving) := by
  have comparison := the_priority_of_believing_for_hoping_does_not_reverse_charitys_role_in_living_faith unwelcome (act faith) (act hope) loving living presupposes believed unhoped charity
  refine ⟨⟨shared.1, shared.2, ?_⟩, proper, comparison.2.1, fun life => ⟨together life, charity life⟩⟩
  intro same
  exact proper.2 (same ▸ proper.1)

/-- III.23. The creed names the content under the term faith. The individual can recognize his own inward faith and another person cannot directly inspect it. SCTA pl-l3d23c3-d1e118, pl-l3d23c3-d1e127, pl-l3d23c3-d1e130. -/
theorem the_creed_and_the_inward_faith_of_the_believer_can_share_a_name_while_only_the_believer_sees_that_habit {Person Item : Type}
    (believer neighbor : Person)
    (habit article : Item)
    (sees : Person → Item → Prop)
    (believesArticle namedFaith : Item → Prop)
    (distinct : neighbor ≠ believer)
    (inward : sees believer habit)
    (privateToBeliever : ∀ p, sees p habit → p = believer)
    (profession : believesArticle article)
    (hidden : ∀ i, believesArticle i → ¬ sees believer i)
    (usage : namedFaith habit ∧ namedFaith article) :
    (namedFaith habit ∧ namedFaith article ∧ habit ≠ article) ∧ ¬ sees neighbor habit ∧ ¬ (∀ i j, namedFaith i → namedFaith j → i = j) := by
  have objects := awareness_of_ones_own_faith_does_not_make_its_object_visible habit article (sees believer) believesArticle inward profession hidden
  exact ⟨⟨usage.1, usage.2, objects.1⟩, fun viewing => distinct (privateToBeliever neighbor viewing), fun same => objects.1 (same habit article usage.1 usage.2)⟩

/-- III.23. The definition of believing as thinking with assent has a one-way implication from believing to considering. Augustine’s case of considering while withholding assent supplies a test. SCTA pl-l3d23c9-d1e164. -/
theorem thinking_without_assent_excludes_the_converse_of_augustines_definition_of_belief {Act : Type}
    (examination : Act)
    (considers assents believes : Act → Prop)
    (account : ∀ x, believes x ↔ (considers x ∧ assents x))
    (considered : considers examination)
    (withheld : ¬ assents examination) :
    (∀ x, believes x → considers x) ∧ (considers examination ∧ ¬ believes examination) ∧ ¬ (∀ x, considers x → believes x) := by
  have noBelief : ¬ believes examination := fun belief => withheld ((account examination).1 belief).2
  exact ⟨fun x h => ((account x).1 h).1, ⟨considered, noBelief⟩, fun reverse => noBelief (reverse examination considered)⟩

/-- III.23. Paul’s foundation is interpreted as Christ received through faith working by love. Assent with fear and without love is considered separately. SCTA pl-l3d23c3-d1e137, pl-l3d23c3-d1e146, pl-l3d23c3-d1e152, pl-l3d23c3-d1e161. -/
theorem the_foundation_identified_with_faith_working_through_love_excludes_the_trembling_assent_of_the_demons {Bearer : Type}
    (demon : Bearer)
    (assents loves livingFaith hasFoundation perishes : Bearer → Prop)
    (trembling : assents demon)
    (withoutLove : ¬ loves demon)
    (living : ∀ x, livingFaith x ↔ (assents x ∧ loves x))
    (basis : ∀ x, hasFoundation x → livingFaith x)
    (security : ∀ x, hasFoundation x → ¬ perishes x) :
    (assents demon ∧ ¬ hasFoundation demon) ∧ ¬ (∀ x, assents x → hasFoundation x) ∧ (∀ x, hasFoundation x → loves x ∧ ¬ perishes x) := by
  have absent : ¬ hasFoundation demon := fun h => withoutLove ((living demon).1 (basis demon h)).2
  exact ⟨⟨trembling, absent⟩, fun all => absent (all demon trembling), fun x h => ⟨((living x).1 (basis x h)).2, security x h⟩⟩

/-- III.23. The question goes back to the plenitude of grace in III.13. Absence of a gift defeats fullness under the additional premise that this gift is necessary in the very state being assessed. Possession of charity is common ground in the question. SCTA pl-l3d23c1-d1e115. -/
theorem the_objection_about_fullness_requires_faith_or_hope_to_belong_to_the_gifts_demanded_in_the_state_in_question {Gift : Type}
    (faith hope charity : Gift)
    (required possessed : Gift → Prop)
    (full : Prop)
    (criterion : full → ∀ g, required g → possessed g)
    (love : possessed charity)
    (noFaith : ¬ possessed faith)
    (noHope : ¬ possessed hope) :
    ((required faith ∨ required hope) → ¬ full) ∧ (full → ¬ required faith ∧ ¬ required hope) ∧ (charity ≠ faith ∧ charity ≠ hope) := by
  constructor
  · intro need plenitude
    rcases need with f | h
    · exact noFaith (criterion plenitude faith f)
    · exact noHope (criterion plenitude hope h)
  · refine ⟨fun plenitude => ⟨fun f => noFaith (criterion plenitude faith f),fun h => noHope (criterion plenitude hope h)⟩,?_,?_⟩
    · intro same
      exact noFaith (same ▸ love)
    · intro same
      exact noHope (same ▸ love)

/-- III.23. The opening cites Romans 12:3 to direct the inquiry into faith. In his separate Pauline commentary the Master distinguishes measured gifts received through faith from faith itself bestowed in a measure. Augustine, Letter 194.3.9–10, distinguishes the faithful prayer of the publican from an imagined earlier deserving act for first faith. SCTA pl-l3d23c1-d1e118. -/
theorem pauls_measure_can_concern_gifts_received_through_faith_without_making_the_first_faith_a_reward_for_an_earlier_work {Act Gift : Type}
    (first : Nat)
    (petition : Act)
    (remission : Gift)
    (time : Act → Nat)
    (merit willing faithful : Act → Prop)
    (secures : Act → Gift → Prop)
    (voluntary : ∀ x, merit x → willing x)
    (requiresFaith : ∀ x, merit x → faithful x)
    (arrival : ∀ x, faithful x → first ≤ time x)
    (prayer : merit petition)
    (mercy : secures petition remission) :
    (willing petition ∧ first ≤ time petition ∧ secures petition remission) ∧ ¬ (∃ x, merit x ∧ time x < first) ∧ ¬ (∀ x g, merit x → secures x g → time x < first) := by
  have order := an_act_that_requires_grace_to_be_meritorious_cannot_earn_the_first_help_before_that_help_is_received first time merit willing faithful voluntary requiresFaith arrival
  have witness := order.1 petition prayer
  exact ⟨⟨witness.1,witness.2,mercy⟩,order.2.1,fun earlier => Nat.not_lt_of_ge witness.2 (earlier petition remission prayer mercy)⟩

/-- III.23. The opening words on believing that this is Christ correspond to Augustine Sermon 144.2.2. Tractate on John 29.6 contrasts believing a speaker with believing in him and gives Paul and Peter. The Master combines both in his three constructions and specifies divine love, adherence and incorporation. SCTA pl-l3d23c4-d1e115, pl-l3d23c4-d1e121, pl-l3d23c4-d1e124. -/
theorem the_trust_given_to_an_apostles_words_and_the_demons_recognition_of_christ_test_different_uses_of_belief {Person : Type}
    (apostle christ faithfulHearer demon : Person)
    (trust identifies movesTo : Person → Person → Prop)
    (hoped loved member : Person → Prop)
    (apostolic : trust faithfulHearer apostle)
    (humanWitness : ¬ movesTo faithfulHearer apostle)
    (speech : trust demon christ)
    (confession : identifies demon christ)
    (noLove : ¬ loved demon)
    (adhesion : ∀ p, movesTo p christ → loved p ∧ hoped p ∧ member p)
    (response : ∀ p, movesTo p christ → trust p christ) :
    (∀ p, movesTo p christ → trust p christ ∧ hoped p ∧ member p) ∧ ¬ (∀ p w, trust p w → movesTo p w) ∧ ¬ (∀ p, identifies p christ → movesTo p christ) ∧ (trust faithfulHearer apostle ∧ ¬ movesTo faithfulHearer apostle) := by
  have absence : ¬ movesTo demon christ := fun h => noLove (adhesion demon h).1
  have division := assenting_to_what_god_says_does_not_alone_establish_adherence_by_love demon (fun p => trust p christ) (fun p => identifies p christ) (fun p => movesTo p christ) speech confession absence
  exact ⟨fun p h => ⟨response p h,(adhesion p h).2⟩,fun rule => division.1 (fun p h => rule p christ h),division.2,⟨apostolic,humanWitness⟩⟩

/-- III.23. Lombard permits persistence and replacement as accounts of the passage from unformed to formed faith. He prefers persistence. Two constructions distinguish unchanged articles and transition to virtue from numerical identity of the habit. The Summa II–II.4.4 adds an argument for one habit from its specifying object and considers an additional opinion. SCTA pl-l3d23c5-d1e115. -/
theorem persistence_and_replacement_of_the_habit_can_agree_on_every_article_believed_and_on_the_new_presence_of_charity {Habit Article Time : Type}
    (old replacement : Habit)
    (before after : Time)
    (article : Article)
    (content : Habit → Article → Prop)
    (believes : Time → Article → Prop)
    (assents charity virtuous : Time → Prop)
    (different : old ≠ replacement)
    (agreement : ∀ art, content old art ↔ content replacement art)
    (initial : ∀ art, believes before art ↔ content old art)
    (unchanged : ∀ art, believes after art ↔ believes before art)
    (profession : believes before article)
    (act : ∀ t, believes t article → assents t)
    (formerly : ¬ charity before)
    (gift : charity after)
    (criterion : ∀ t, virtuous t ↔ (assents t ∧ charity t)) :
    (∃ h, h = old ∧ (∀ art, believes after art ↔ content h art)) ∧ (∃ h, h ≠ old ∧ (∀ art, believes after art ↔ content h art)) ∧ ((assents before ∧ ¬ virtuous before) ∧ virtuous after) := by
  have afterProfession := (unchanged article).2 profession
  have transition := persisting_assent_can_become_virtuous_when_charity_supervenes before after assents charity virtuous ⟨act before profession,act after afterProfession⟩ formerly gift criterion
  have same := fun art => (unchanged art).trans (initial art)
  exact ⟨⟨old,rfl,same⟩,⟨replacement,Ne.symm different,fun art => (same art).trans (agreement art)⟩,transition⟩

/-- III.23. Gregory explains that Thomas saw the man and confessed divinity in the one whom he addressed. Different respects of the one appearing subject do not give two personal subjects. SCTA pl-l3d23c7-d1e127. -/
theorem the_one_person_whom_thomas_addresses_can_be_seen_as_man_and_confessed_as_god_under_distinct_respects {Person Respect : Type}
    (christ : Person)
    (humanity divinity : Respect)
    (seen confessed believed : Person → Respect → Prop)
    (appearance : seen christ humanity)
    (profession : confessed christ divinity)
    (faith : ∀ p r, confessed p r → believed p r)
    (unseen : ∀ p r, believed p r → ¬ seen p r) :
    (seen christ humanity ∧ believed christ divinity ∧ ¬ seen christ divinity) ∧ humanity ≠ divinity ∧ (∃ p, (∃ r, seen p r) ∧ (∃ r, believed p r)) := by
  have belief := faith christ divinity profession
  have hides := unseen christ divinity belief
  exact ⟨⟨appearance,belief,hides⟩,(fun same => hides (same ▸ appearance)),⟨christ,⟨humanity,appearance⟩,⟨divinity,belief⟩⟩⟩

/-- III.23. Augustine distinguishes intellectual awareness of one’s faith from retaining an image of an absent body, composing an image of what was never seen, and recognizing another’s animation from motion by analogy with one’s own case. SCTA pl-l3d23c7-d1e143, pl-l3d23c7-d1e152. -/
theorem intellectual_awareness_of_present_faith_differs_from_recollection_of_a_body_and_inference_to_anothers_life {Item : Type}
    (ownFaith rememberedBody imaginedBody otherSoul : Item)
    (intellectuallyPresent retained composed inferredFromMotion bodilySeen : Item → Prop)
    (first : intellectuallyPresent ownFaith ∧ ¬ retained ownFaith ∧ ¬ composed ownFaith ∧ ¬ inferredFromMotion ownFaith ∧ ¬ bodilySeen ownFaith)
    (memory : retained rememberedBody)
    (formation : composed imaginedBody)
    (analogy : inferredFromMotion otherSoul ∧ ¬ bodilySeen otherSoul) :
    (ownFaith ≠ rememberedBody ∧ ownFaith ≠ imaginedBody ∧ ownFaith ≠ otherSoul) ∧ (intellectuallyPresent ownFaith ∧ ¬ bodilySeen ownFaith) ∧ ¬ (∀ x, ¬ bodilySeen x → inferredFromMotion x) := by
  have nr := first.2.1
  have nc := first.2.2.1
  have ni := first.2.2.2.1
  have nb := first.2.2.2.2
  exact ⟨⟨(fun same => nr (same ▸ memory)),(fun same => nc (same ▸ formation)),(fun same => ni (same ▸ analogy.1))⟩,⟨first.1,nb⟩,fun infer => ni (infer ownFaith nb)⟩

/-- III.23. Augustine’s contrast between the believer who becomes an unbeliever and faith’s fulfillment in vision is explicit immediately after the Master’s Trinitarian quotation; Lombard then quotes Tractate 40.9 on knowing through belief. SCTA pl-l3d23c7-d1e143, pl-l3d23c7-d1e158. -/
theorem the_loss_of_belief_and_its_fulfillment_in_vision_are_different_endings_for_the_same_temporal_mode_of_knowing {Stage Content : Type}
    (initial lapses seesLater : Stage)
    (truth : Content)
    (believed seen affirms : Stage → Content → Prop)
    (early : believed initial truth)
    (loss : ¬ affirms lapses truth)
    (fulfilled : seen seesLater truth)
    (faithAssents : ∀ s x, believed s x → affirms s x)
    (visionAssents : ∀ s x, seen s x → affirms s x)
    (proper : ∀ s x, believed s x → ¬ seen s x) :
    (¬ believed lapses truth ∧ ¬ believed seesLater truth) ∧ (¬ affirms lapses truth ∧ affirms seesLater truth) ∧ initial ≠ seesLater ∧ lapses ≠ seesLater := by
  have noBelief : ¬ believed lapses truth := fun h => loss (faithAssents lapses truth h)
  have complete := visionAssents seesLater truth fulfilled
  have changed : ¬ believed seesLater truth := fun h => proper seesLater truth h fulfilled
  exact ⟨⟨noBelief,changed⟩,⟨loss,complete⟩,(fun same => changed (same ▸ early)),fun same => loss (same ▸ complete)⟩

/-- III.23. Lombard interprets Hebrews 11:1 as argumentum or convictio. From the presence of faith he infers there is something not apparent, given that faith actually has an object and its proper object is unseen. SCTA pl-l3d23c7-d1e115, pl-l3d23c7-d1e167. -/
theorem an_actual_instance_of_faith_in_the_proper_sense_entails_an_unseen_object_under_the_intentionality_premise {Item Act : Type}
    (actual : Act)
    (habit : Item)
    (ofFaith : Act → Prop)
    (hasObject : Act → Item → Prop)
    (seen believed : Item → Prop)
    (occurs : ofFaith actual)
    (intentional : ∀ x, ofFaith x → ∃ y, hasObject x y)
    (assent : ∀ x y, ofFaith x → hasObject x y → believed y)
    (proper : ∀ y, believed y → ¬ seen y)
    (reflection : seen habit) :
    (∃ y, hasObject actual y ∧ believed y ∧ ¬ seen y ∧ habit ≠ y) ∧ ¬ (∀ y, seen y) := by
  obtain ⟨object,refers⟩ := intentional actual occurs
  have faith := assent actual object occurs refers
  have scope := awareness_of_ones_own_faith_does_not_make_its_object_visible habit object seen believed reflection faith proper
  exact ⟨⟨object,refers,faith,proper object faith,scope.1⟩,fun obvious => proper object faith (obvious object)⟩

/-- III.24. The voice which reaches the ear occasions assent, whereas the faith itself belongs to the heart. Augustine illustrates the distinction by the audible word for believing and the act it signifies. SCTA pl-l3d24c3-d1e118. -/
theorem the_sound_of_the_preaching_and_the_inward_faith_it_engenders_are_distinct_objects_of_apprehension {Object : Type}
    (spokenWord faith :  Object)
    (audible heard inward : Object → Prop)
    (occasions : Object → Object → Prop)
    (voice : audible spokenWord ∧ heard spokenWord)
    (preached : occasions spokenWord faith)
    (heart : inward faith)
    (scope : ∀ x, heard x → audible x)
    (unsounded : ¬ audible faith) :
    (spokenWord ≠ faith ∧ ¬ heard faith) ∧ (∃ x, heard x ∧ occasions x faith) ∧ ¬ (∀ x y, heard x → occasions x y → heard y) ∧ inward faith := by
  have unheard := fun h => unsounded (scope faith h)
  exact ⟨⟨(fun same => unsounded (same ▸ voice.1)),unheard⟩,⟨spokenWord,voice.2,preached⟩,(fun all => unheard (all spokenWord faith voice.2 preached)),heart⟩

/-- III.24. Augustine’s hearer must understand the preacher’s language to credit this preaching. Isaiah 7:9 is then read of the understanding that follows assent. The two ends of the ordering are different acts. SCTA pl-l3d24c3-d1e133, pl-l3d24c3-d1e164, pl-l3d24c3-d1e179. -/
theorem understanding_the_preachers_language_and_understanding_more_through_faith_do_not_impose_a_circle_of_temporal_priority
    (graspOfWords assent deeperUnderstanding : Nat)
    (language : graspOfWords < assent)
    (growth : assent < deeperUnderstanding) :
    (graspOfWords < deeperUnderstanding ∧ graspOfWords ≠ deeperUnderstanding) ∧ ¬ (assent < graspOfWords) ∧ ¬ (deeperUnderstanding < assent) := by
  omega

/-- III.24. Ambrose uses John 8:31–32 and 1 Corinthians 12 to distinguish belief from immediate knowledge. His positive clause states the presence of faith and prudence with knowledge. The Master formulates a priority relation. SCTA pl-l3d24c3-d1e155. -/
theorem ambroses_concomitance_of_faith_with_knowledge_does_not_of_itself_yield_the_priority_stated_in_the_scholastic_excerpt {Stage : Type}
    (instruction mature : Stage)
    (faith knowledge prudent earlierFaith : Stage → Prop)
    (believer : faith instruction ∧ ¬ knowledge instruction)
    (maturity : knowledge mature)
    (ambrose : ∀ t, knowledge t → faith t ∧ prudent t)
    (master : ∀ t, knowledge t → earlierFaith t) :
    (faith mature ∧ prudent mature ∧ earlierFaith mature) ∧ ¬ (∀ t, faith t → knowledge t) ∧ (∃ prior : Stage → Prop, (∀ t, knowledge t → faith t ∧ prudent t) ∧ ¬ (∀ t, knowledge t → prior t)) := by
  have joint := ambrose mature maturity
  exact ⟨⟨joint.1,joint.2,master mature maturity⟩,(fun all => believer.2 (all instruction believer.1)),⟨(fun _ => False),ambrose,fun all => all mature maturity⟩⟩

/-- III.24. Augustine links future clear vision to fitness of heart, and cleansing to an earlier love through faith. This preserves the possibility of loving in the present without yet possessing clear vision. SCTA pl-l3d24c3-d1e167, pl-l3d24c3-d1e170. -/
theorem seeing_god_with_a_purified_heart_requires_an_earlier_love_through_faith_without_requiring_prior_clear_vision {Stage : Type}
    (now later : Stage)
    (sees clearlyFit : Stage → Prop)
    (lovesByFaith : Stage → Prop)
    (prior : Stage → Stage → Prop)
    (presentLove : lovesByFaith now)
    (presentLimit : ¬ sees now)
    (promise : sees later)
    (blessing : ∀ t, sees t → clearlyFit t)
    (cleansing : ∀ t, clearlyFit t → ∃ s, prior s t ∧ lovesByFaith s) :
    (clearlyFit later ∧ (∃ s, prior s later ∧ lovesByFaith s)) ∧ (now ≠ later ∧ lovesByFaith now) ∧ ¬ (∀ t, lovesByFaith t → sees t) := by
  have fitness := blessing later promise
  exact ⟨⟨fitness,cleansing later fitness⟩,⟨(fun same => presentLimit (same ▸ promise)),presentLove⟩,fun all => presentLimit (all now presentLove)⟩

/-- III.24. The Master’s quotation closes with a believer who does not yet know. Augustine VIII.4.6 actually describes believing what one does not yet see. The two wordings require distinct qualifications. SCTA pl-l3d24c3-d1e179, pl-l3d24c3-d1e183. -/
theorem the_faith_which_hopes_for_and_loves_its_object_can_include_some_understanding_before_either_full_knowledge_or_sight {Object : Type}
    (beloved : Object)
    (believes grasps fullyKnows sees hopesFor loves : Object → Prop)
    (faith : believes beloved)
    (meaning : ∀ x, believes x → grasps x)
    (notComplete : ¬ fullyKnows beloved)
    (notVisible : ¬ sees beloved)
    (response : hopesFor beloved ∧ loves beloved) :
    (grasps beloved ∧ hopesFor beloved ∧ loves beloved) ∧ (¬ fullyKnows beloved ∧ ¬ sees beloved) ∧ ¬ (∀ x, believes x → ¬ grasps x) ∧ ¬ (∀ x, loves x → sees x) := by
  have understanding := one_can_believe_with_partial_understanding_before_full_knowledge beloved believes grasps fullyKnows faith meaning notComplete
  exact ⟨⟨understanding.1,response.1,response.2⟩,⟨notComplete,notVisible⟩,understanding.2.2,fun all => notVisible (all beloved response.2)⟩

end Lombard
