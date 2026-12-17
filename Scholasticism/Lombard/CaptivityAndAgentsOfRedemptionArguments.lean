import Scholasticism.Lombard.TwoWillsAndMeritArguments
namespace Lombard

/-- III.19.1–4. The debt grounding captivity can be remitted before temporal suffering ends. SCTA pl-l3d19c1-d1e120, pl-l3d19c1-d1e136, pl-l3d19c1-d1e139, pl-l3d19c1-d1e164, pl-l3d19c1-d1e179, pl-l3d19c3-d1e114, pl-l3d19c4-d1e114. -/
theorem remission_breaks_captivity_grounded_in_debt_without_removing_all_temporal_suffering {Person : Type}
    (believer : Person)
    (remitted debt captive suffers : Person → Prop)
    (pardon : remitted believer)
    (release : ∀ p, remitted p → ¬ debt p)
    (title : ∀ p, captive p → debt p)
    (temporal : suffers believer) :
    (¬ captive believer ∧ suffers believer) ∧ ¬ (∀ p, remitted p → ¬ suffers p) := by
  have freedom : ¬ captive believer := fun h => release believer pardon (title believer h)
  exact ⟨⟨freedom, temporal⟩, fun all => all believer pardon temporal⟩

/-- III.19.6. Earlier divine love and the later end of human enmity are compatible. SCTA pl-l3d19c6-d1e117, pl-l3d19c6-d1e142, pl-l3d19c7-d1e130. -/
theorem reconciliation_can_end_human_enmity_while_divine_love_precedes_and_survives_it {Time : Type}
    (before after : Time)
    (loved sinful hostile reconciled : Time → Prop)
    (charity : ∀ t, loved t)
    (old : sinful before)
    (enmity : ∀ t, sinful t → hostile t)
    (remission : reconciled after)
    (peace : ∀ t, reconciled t → ¬ hostile t) :
    (loved before ∧ hostile before) ∧ (loved after ∧ ¬ hostile after) := by
  exact ⟨⟨charity before, enmity before old⟩, charity after, peace after remission⟩

/-- III.20.2–4. Distinct grounds concern the captive’s desert and the captor’s lack of title. SCTA pl-l3d20c2-d1e114, pl-l3d20c3-d1e129, pl-l3d20c4-d1e114, pl-l3d20c4-d1e120. -/
theorem just_permission_of_a_captivity_does_not_give_the_captor_a_just_claim {Case : Type}
    (captivity : Case)
    (deserved permitted wrongsCaptive justTitle : Case → Prop)
    (culpability : deserved captivity)
    (government : ∀ c, deserved c → permitted c)
    (fraud : wrongsCaptive captivity)
    (right : ∀ c, justTitle c → ¬ wrongsCaptive c) :
    (permitted captivity ∧ ¬ justTitle captivity) ∧ ¬ (∀ c, permitted c → justTitle c) := by
  have allowed := government captivity culpability
  have noClaim : ¬ justTitle captivity := fun h => right captivity h fraud
  exact ⟨⟨allowed, noClaim⟩, fun all => noClaim (all captivity allowed)⟩

/-- III.20.5–6. Applying I.48.2 to the occurrence of a good outcome through a wrongful act. SCTA pl-l3d20c5-d1e120, pl-l3d20c5-d1e123, pl-l3d20c5-d1e127, pl-l3d20c5-d1e136, pl-l3d20c6-d1e114, pl-l3d20c6-d1e117, pl-l3d20c6-d1e132, pl-l3d20c6-d1e135. -/
theorem the_betrayal_and_the_passion_can_differ_although_the_betrayal_brings_about_the_passion {Action : Type}
    (passion fault : Action)
    (occurs positiveWill prevents authors permits : Action → Prop)
    (brings : Action → Action → Prop)
    (redemption : positiveWill passion)
    (actual : occurs fault)
    (notAuthor : ¬ authors fault)
    (creation : ∀ a, positiveWill a → authors a)
    (prevention : ∀ a, prevents a → ¬ occurs a)
    (permission : permits fault)
    (outcome : brings fault passion) :
    (brings fault passion ∧ passion ≠ fault) ∧ ¬ (∀ x y, brings x y → positiveWill y → positiveWill x) := by
  have distinction := willing_the_redemptive_passion_does_not_include_willing_the_culpable_act passion fault occurs positiveWill prevents authors permits redemption actual notAuthor creation prevention permission
  exact ⟨⟨outcome, distinction.2.2⟩, fun all => distinction.2.1 (all fault passion outcome distinction.1)⟩

/-- III.19. Augustine locates the relevant commonalities in mortality shared with humanity and justice shared with God. SCTA pl-l3d19c7-d1e120, pl-l3d19c7-d1e126. -/
theorem mortality_and_justice_give_distinct_respects_of_likeness_to_the_mediators_two_extremes {Profile : Type}
    (assumedHumanity mortalSinner divineNature : Profile)
    (mortal just : Profile → Prop)
    (mediator : mortal assumedHumanity ∧ just assumedHumanity)
    (human : mortal mortalSinner ∧ ¬ just mortalSinner)
    (divine : ¬ mortal divineNature ∧ just divineNature) :
    assumedHumanity ≠ mortalSinner ∧ assumedHumanity ≠ divineNature ∧ (∃ p, mortal p ∧ just p) := by
  exact ⟨fun h => human.2 (h ▸ mediator.2), fun h => divine.1 (h ▸ mediator.1), ⟨assumedHumanity, mediator⟩⟩

/-- III.20. Lombard explicitly distinguishes the sufficiency of the price from its saving effect for the elect. SCTA pl-l3d20c5-d1e117. -/
theorem universal_sufficiency_and_delimited_efficacy_of_the_offering_have_different_scopes {Person : Type}
    (outside : Person)
    (sufficient effective elect : Person → Prop)
    (price : ∀ p, sufficient p)
    (fruit : ∀ p, effective p ↔ elect p)
    (outsideElect : ¬ elect outside) :
    (∀ p, elect p → effective p ∧ sufficient p) ∧ (∃ p, sufficient p ∧ ¬ effective p) := by
  exact ⟨fun p h => ⟨(fruit p).2 h, price p⟩, ⟨outside, price outside, fun h => outsideElect ((fruit outside).1 h)⟩⟩

/-- III.19. Lombard argues for the two conditions of a just human victory over bondage. SCTA pl-l3d19c2-d1e114. -/
theorem the_just_mode_of_victory_requires_a_human_victor_and_the_divine_work_of_preserving_him {Victor : Type}
    (christ : Victor)
    (justVictory human subjectToSin divinelyKept : Victor → Prop)
    (victory : justVictory christ)
    (justice : ∀ x, justVictory x → human x)
    (defeatOfBondage : ∀ x, justVictory x → ¬ subjectToSin x)
    (withoutProtection : ∀ x, human x → ¬ divinelyKept x → subjectToSin x) :
    human christ ∧ ¬ subjectToSin christ ∧ divinelyKept christ := by
  have man := justice christ victory
  have free := defeatOfBondage christ victory
  exact ⟨man, free, Classical.byContradiction (fun unkept => free (withoutProtection christ man unkept))⟩

/-- III.20. Augustine distinguishes subjection to the captor from exclusion of divine governance. SCTA pl-l3d20c2-d1e114. -/
theorem the_captive_and_captor_depend_on_one_giver_of_life_even_during_the_permitted_captivity {Being : Type}
    (human captor : Being)
    (alive underGovernance underCaptor : Being → Prop)
    (life : alive human)
    (captorLives : alive captor)
    (vivifier : ∀ b, alive b → underGovernance b)
    (captivity : underCaptor human) :
    (underGovernance human ∧ underGovernance captor) ∧ ¬ (∀ b, underCaptor b → ¬ underGovernance b) := by
  have governed := vivifier human life
  exact ⟨⟨governed, vivifier captor captorLives⟩, fun absolute => absolute human captivity governed⟩

/-- III.20. Lombard distinguishes power over alternative means from the fittingness of the death of Christ as assurance of divine love. SCTA pl-l3d20c1-d1e117. -/
theorem another_possible_means_of_liberation_is_compatible_with_the_special_fittingness_of_the_chosen_means {Means : Type}
    (chosen alternative : Means)
    (canLiberate showsLove : Means → Prop)
    (fitness : Means → Nat)
    (chosenMeans : canLiberate chosen)
    (otherMeans : canLiberate alternative)
    (difference : chosen ≠ alternative)
    (manifestation : showsLove chosen)
    (comparison : ∀ m, canLiberate m → fitness m ≤ fitness chosen) :
    (showsLove chosen ∧ canLiberate chosen) ∧ (∃ m, canLiberate m ∧ m ≠ chosen ∧ fitness m ≤ fitness chosen) ∧ ¬ (∀ m, canLiberate m → m = chosen) := by
  exact ⟨⟨manifestation, chosenMeans⟩, ⟨alternative, otherMeans, Ne.symm difference, comparison alternative otherMeans⟩, fun onlyOne => difference (onlyOne alternative otherMeans).symm⟩

/-- III.19. Lombard requires distinct termini of mediation, then locates the mediation in the humanity. SCTA pl-l3d19c7-d1e120. -/
theorem the_words_identity_of_divinity_with_the_father_excludes_a_mediation_between_two_distinct_deities {Person Nature : Type}
    (father word : Person)
    (divinity : Person → Nature)
    (mediatesBetween : Nature → Nature → Prop)
    (one : divinity father = divinity word)
    (extremes : ∀ a b, mediatesBetween a b → a ≠ b) :
    ¬ mediatesBetween (divinity word) (divinity father) ∧ ¬ mediatesBetween (divinity father) (divinity word) := by
  exact ⟨fun middle => extremes _ _ middle one.symm, fun middle => extremes _ _ middle one⟩

/-- III.19. Romans 3:22–25 is interpreted through Numbers 21:9 and John 3:14–15. Augustine contrasts the types of life granted. Wisdom 16:7 supplies an independent check distinguishing the sign seen and the giver of the healing. These are different roles even where the prescribed act of looking is present. SCTA pl-l3d19c1-d1e136, pl-l3d19c1-d1e139. -/
theorem the_raised_serpent_and_the_crucified_one_share_a_pattern_of_looking_while_their_promised_benefits_differ {Case Object Benefit : Type}
    (wilderness passion : Case)
    (bronze giver : Object)
    (temporal eternal : Benefit)
    (promised : Case → Benefit)
    (signSeen principalHealer : Case → Object)
    (lookingToWhatIsRaised : Case → Prop)
    (israel : lookingToWhatIsRaised wilderness)
    (faith : lookingToWhatIsRaised passion)
    (oldGift : promised wilderness = temporal)
    (newGift : promised passion = eternal)
    (duration : temporal ≠ eternal)
    (seen : signSeen wilderness = bronze)
    (saved : principalHealer wilderness = giver)
    (source : bronze ≠ giver) :
    (lookingToWhatIsRaised wilderness ∧ lookingToWhatIsRaised passion ∧ promised wilderness ≠ promised passion) ∧ signSeen wilderness ≠ principalHealer wilderness ∧ ¬ (∀ x y, lookingToWhatIsRaised x → lookingToWhatIsRaised y → promised x = promised y) ∧ ¬ (∀ x, lookingToWhatIsRaised x → signSeen x = principalHealer x) := by
  have different : promised wilderness ≠ promised passion := fun e => duration (oldGift.symm.trans (e.trans newGift))
  have separate : signSeen wilderness ≠ principalHealer wilderness := fun e => source (seen.symm.trans (e.trans saved))
  exact ⟨⟨israel,faith,different⟩,separate,fun all => different (all wilderness passion israel faith),fun all => separate (all wilderness israel)⟩

/-- III.19. Lombard contrasts Peter’s denial at a maidservant’s challenge with his fidelity under interrogation after the Passion. Matthew 10:18 supplies the prediction about rulers and kings, and Acts 5 the narrative before the council. Binding the strong man changes the outcome of a trial without abolishing temptation. SCTA pl-l3d19c1-d1e139, pl-l3d19c1-d1e164. -/
theorem peters_refusal_to_yield_before_the_council_shows_that_a_permitted_trial_need_not_repeat_his_denial {Trial : Type}
    (courtyard council : Trial)
    (pressured consentsToDenial guiltyOfYielding denies : Trial → Prop)
    (firstPressure : pressured courtyard)
    (firstDenial : denies courtyard)
    (yielded : ∀ t, denies t → consentsToDenial t)
    (secondPressure : pressured council)
    (steadfast : ¬ consentsToDenial council)
    (assent : ∀ t, guiltyOfYielding t → consentsToDenial t) :
    (pressured courtyard ∧ consentsToDenial courtyard) ∧ (pressured council ∧ ¬ denies council ∧ ¬ guiltyOfYielding council) ∧ courtyard ≠ council ∧ ¬ (∀ t, pressured t → guiltyOfYielding t) := by
  have later := an_unconsented_suggestion_does_not_entail_the_sin_of_the_person_tempted council pressured consentsToDenial guiltyOfYielding secondPressure steadfast assent
  have yieldedFirst := yielded courtyard firstDenial
  have noDenial := fun (h : denies council) => steadfast (yielded council h)
  exact ⟨⟨firstPressure,yieldedFirst⟩,⟨secondPressure,noDenial,later.1⟩,fun e => steadfast (e ▸ yieldedFirst),later.2⟩

/-- III.19. Two Augustinian texts follow the opening words about Christ’s free death. De peccatorum meritis II.31.51 gives obedience and absence of fault. Sermon 130.2 gives the captor who spills an innocent person’s blood and is ordered to release his debtors. The Master’s Hebrews gloss retains the command expressly; the Sentences reports its effect. SCTA pl-l3d19c1-d1e179. -/
theorem the_release_of_the_debtors_and_the_death_of_the_innocent_do_not_make_his_personal_debt_the_ground_of_either {Person : Type}
    (christ believer : Person)
    (owesDeath suffersDeath voluntarilyDies remitted outstanding held suffers : Person → Prop)
    (innocent : ¬ owesDeath christ)
    (obedience : voluntarilyDies christ)
    (death : ∀ p, voluntarilyDies p → suffersDeath p)
    (forgiven : remitted believer)
    (cancels : ∀ p, remitted p → ¬ outstanding p)
    (chain : ∀ p, held p → outstanding p)
    (affliction : suffers believer) :
    (suffersDeath christ ∧ voluntarilyDies christ ∧ ¬ owesDeath christ) ∧ (¬ outstanding believer ∧ ¬ held believer ∧ suffers believer) ∧ ¬ (∀ p, suffersDeath p → owesDeath p) ∧ ¬ (∀ p, remitted p → ¬ suffers p) := by
  have freedom := remission_breaks_captivity_grounded_in_debt_without_removing_all_temporal_suffering believer remitted outstanding held suffers forgiven cancels chain affliction
  have dies := death christ obedience
  exact ⟨⟨dies,obedience,innocent⟩,⟨cancels believer forgiven,freedom.1⟩,fun all => innocent (all christ dies),freedom.2⟩

/-- III.19. The partial release of the soul and the awaited redemption of the body concern different things. The parallel in the Master’s commentary on Rom 6:6,12 explains reign by obedience through consent; Augustine De nuptiis I.25.28 also distinguishes the remaining inclination, absence of imputation, and obedience to its desires. SCTA pl-l3d19c3-d1e114. -/
theorem a_surviving_inclination_without_consent_can_coexist_with_release_from_its_rule_before_the_body_is_redeemed {Stage : Type}
    (before present final : Stage)
    (strength : Stage → Nat)
    (liable consents reigns mortal : Stage → Prop)
    (weakened : strength present < strength before)
    (residual : 0 < strength present)
    (release : ¬ liable present)
    (resists : ¬ consents present)
    (rule : ∀ t, reigns t → consents t)
    (now : mortal present)
    (last : ¬ mortal final) :
    (strength present ≠ 0 ∧ ¬ liable present ∧ ¬ reigns present) ∧ (mortal present ∧ present ≠ final) ∧ ¬ (∀ t, strength t ≠ 0 → reigns t) ∧ ¬ (∀ t, ¬ reigns t → ¬ mortal t) := by
  have residualState := release_of_liability_and_a_weakened_inclination_do_not_require_extinction before present strength liable weakened residual release
  have free : ¬ reigns present := fun h => resists (rule present h)
  have different : present ≠ final := fun h => last (h ▸ now)
  exact ⟨⟨residualState.1,residualState.2.1,free⟩,⟨now,different⟩,fun h => free (h present residualState.1),fun h => h present free now⟩

/-- III.19. Lombard restricts the temporal penalty wholly remitted in baptism to that owed for sin. The reduced satisfaction enjoined in penance requires the help of Christ’s passion for its sufficiency. Neither proposition removes bodily mortality, which the preceding chapter defers to its destruction at the resurrection. SCTA pl-l3d19c4-d1e114. -/
theorem the_full_release_of_baptismal_satisfaction_and_the_assisted_satisfaction_of_penance_do_not_remove_present_mortality {Case : Type}
    (baptized penitent : Case)
    (pardoned owes held mortal contribution sufficient : Case → Prop)
    (assessed outstanding : Case → Nat)
    (baptism : pardoned baptized)
    (remission : ∀ x, pardoned x → ¬ owes x)
    (claim : ∀ x, held x → owes x)
    (present : mortal baptized)
    (cleared : outstanding baptized = 0)
    (lessened : outstanding penitent < assessed penitent)
    (effective : sufficient penitent)
    (needed : ∀ x, sufficient x → contribution x) :
    (¬ held baptized ∧ mortal baptized ∧ outstanding baptized = 0) ∧ (outstanding penitent < assessed penitent ∧ contribution penitent) ∧ ¬ (∀ x, outstanding x = 0 → ¬ mortal x) ∧ ¬ (∃ x, sufficient x ∧ ¬ contribution x) := by
  have freed := remission_breaks_captivity_grounded_in_debt_without_removing_all_temporal_suffering baptized pardoned owes held mortal baptism remission claim present
  exact ⟨⟨freed.1.1,freed.1.2,cleared⟩,⟨lessened,needed penitent effective⟩,fun h => h baptized cleared present,fun ⟨x,hx,alone⟩ => alone (needed x hx)⟩

/-- III.19. The close of III.19.4 narrows prior sins in Romans 3:25–26 to the just before the advent. At that verse Lombard’s own gloss first gives divine patience toward sinners and then distinguishes the two effects for the fathers. Actual punishment can be absent before the vision is received. SCTA pl-l3d19c4-d1e114. -/
theorem the_fathers_could_have_forgiveness_of_every_fault_before_they_received_both_effects_of_pardon {Stage Fault : Type}
    (waiting admitted : Stage)
    (pardoned : Stage → Fault → Prop)
    (suffersActual seesGod fullEffect : Stage → Prop)
    (forgiven : ∀ f, pardoned waiting f)
    (free : ¬ suffersActual waiting)
    (deferred : ¬ seesGod waiting)
    (sight : seesGod admitted)
    (rest : ¬ suffersActual admitted)
    (two : ∀ t, fullEffect t ↔ ¬ suffersActual t ∧ seesGod t) :
    (∀ f, pardoned waiting f) ∧ (¬ suffersActual waiting ∧ ¬ fullEffect waiting) ∧ (fullEffect admitted ∧ waiting ≠ admitted) ∧ ¬ (∀ t, (∀ f, pardoned t f) → fullEffect t) := by
  have incomplete : ¬ fullEffect waiting := fun h => deferred ((two waiting).1 h).2
  have complete : fullEffect admitted := (two admitted).2 ⟨rest,sight⟩
  have stages : waiting ≠ admitted := fun h => deferred (h.symm ▸ sight)
  exact ⟨forgiven,⟨free,incomplete⟩,⟨complete,stages⟩,fun h => incomplete (h waiting forgiven)⟩

/-- III.19. Job’s wished-for arbiter is identified christologically by the testimony of 1 Timothy 2:5, as in the Master’s Pauline gloss. The wish supplies a description of the office; no bearer follows from wishing alone. SCTA pl-l3d19c6-d1e117. -/
theorem jobs_wish_describes_the_needed_office_while_the_pauline_identification_supplies_the_one_who_fills_it {Person : Type}
    (christ : Person)
    (arbiter makesPeace : Person → Prop)
    (wishesForArbiter : Prop)
    (wish : wishesForArbiter)
    (paul : arbiter christ)
    (one : ∀ p, arbiter p → p = christ)
    (office : ∀ p, arbiter p → makesPeace p) :
    (wishesForArbiter ∧ makesPeace christ ∧ (∀ p, arbiter p → makesPeace p ∧ p = christ)) ∧ ¬ (∀ description : Person → Prop, wishesForArbiter → ∃ x, description x) := by
  refine ⟨⟨wish,office christ paul,fun p holds => ⟨office p holds,one p holds⟩⟩,?_⟩
  intro wishSuffices
  obtain ⟨_,impossible⟩ := wishSuffices (fun _ => False) wish
  exact impossible

/-- III.19. The Master joins Augustine’s prior love in Tractate 110.6 to the account of hostile fault and remission in Trinity XIII.16.21. The former source itself distinguishes what God made from what the sinner did, retaining the created good amid the offense. SCTA pl-l3d19c6-d1e117, pl-l3d19c6-d1e142. -/
theorem reconciliation_by_the_remission_of_fault_changes_the_hostility_arising_from_the_persons_work_while_the_created_good_is_loved {Time Aspect : Type}
    (before after : Time)
    (work fault : Aspect)
    (made : Aspect → Prop)
    (cherished repugnant : Time → Aspect → Prop)
    (sinful hostile reconciled : Time → Prop)
    (creation : made work)
    (love : ∀ t x, made x → cherished t x)
    (sin : sinful before)
    (offense : ∀ t, sinful t → repugnant t fault ∧ hostile t)
    (mercy : reconciled after)
    (peace : ∀ t, reconciled t → ¬ repugnant t fault ∧ ¬ hostile t)
    (unspoilt : ∀ t, ¬ repugnant t work) :
    (cherished before work ∧ repugnant before fault ∧ work ≠ fault) ∧ (cherished after work ∧ ¬ repugnant after fault) ∧ (hostile before ∧ ¬ hostile after) ∧ ¬ (∀ t, hostile t → ¬ cherished t work) := by
  have stages := reconciliation_can_end_human_enmity_while_divine_love_precedes_and_survives_it before after (fun t => cherished t work) sinful hostile reconciled (fun t => love t work creation) sin (fun t h => (offense t h).2) mercy (fun t h => (peace t h).2)
  have different : work ≠ fault := fun same => unspoilt before (same.symm ▸ (offense before sin).1)
  exact ⟨⟨stages.1.1,(offense before sin).1,different⟩,⟨stages.2.1,(peace after mercy).1⟩,⟨stages.1.2,stages.2.2⟩,fun all => all before stages.1.2 stages.1.1⟩

/-- III.19. The Father and Spirit share the redemptive power. Only the Son fulfills those acts of human obedience in himself. The name redeemer can therefore follow common power or the combination of power and personal obedience. 2 Corinthians 5:19 raises the objection about the Father. SCTA pl-l3d19c5-d1e117, pl-l3d19c5-d1e126, pl-l3d19c6-d1e145, pl-l3d19c6-d1e152. -/
theorem the_shared_power_of_reconciling_and_the_personal_performance_of_obedience_account_for_two_uses_of_redeemer {Person : Type}
    (father son spirit : Person)
    (power obedient incarnate mediates calledByPower proper : Person → Prop)
    (common : power father ∧ power son ∧ power spirit)
    (onlySon : ∀ p, obedient p ↔ p = son)
    (bodily : ¬ incarnate father)
    (office : ∀ p, mediates p → incarnate p)
    (usage : ∀ p, power p → calledByPower p)
    (properUse : ∀ p, proper p ↔ (power p ∧ obedient p))
    (different : father ≠ son ∧ spirit ≠ son) :
    (calledByPower father ∧ calledByPower spirit ∧ proper son) ∧ (¬ proper father ∧ ¬ proper spirit ∧ (∀ p, proper p → p = son)) ∧ (∃ p, power p ∧ ¬ mediates p) := by
  have counterexample := common_power_and_singular_mediation father power mediates incarnate common.1 bodily office
  have unique : ∀ p, proper p → p = son := fun p properHere => (onlySon p).1 ((properUse p).1 properHere).2
  exact ⟨⟨usage father common.1,usage spirit common.2.2,(properUse son).2 ⟨common.2.1,(onlySon son).2 rfl⟩⟩,⟨fun h => different.1 (unique father h),fun h => different.2 (unique spirit h),unique⟩,counterexample⟩

/-- III.19. Vigilius, Against Eutyches V.15, distinguishes what is joined in the one person and the later reconciliation of believers by his death. The final clause on believing, loving and imitating comes from Augustine on Galatians §24. SCTA pl-l3d19c7-d1e126. -/
theorem the_two_natures_joined_in_the_mediator_precede_the_believers_reconciliation_in_the_argument_against_eutyches {Person Nature : Type}
    (son : Person)
    (human divine : Nature)
    (bears : Person → Nature → Prop)
    (joinedIn : Person → Nature → Nature → Prop)
    (believes loves imitates healed reconciled : Person → Prop)
    (mediation : joinedIn son human divine)
    (union : ∀ p h d, joinedIn p h d → bears p h ∧ bears p d)
    (grounds : human ≠ divine)
    (reception : ∀ p, believes p → loves p → imitates p → healed p)
    (restoration : ∀ p, joinedIn son human divine → healed p → reconciled p) :
    (bears son human ∧ bears son divine ∧ ¬ (∀ n m, bears son n → bears son m → n = m)) ∧ (∀ p, believes p → loves p → imitates p → healed p ∧ reconciled p) := by
  have both := union son human divine mediation
  refine ⟨⟨both.1,both.2,fun only => grounds (only human divine both.1 both.2)⟩,?_⟩
  intro p faith charity imitation
  have healing := reception p faith charity imitation
  exact ⟨healing,restoration p mediation healing⟩

end Lombard
