import Scholasticism.Lombard.InstitutionAndPrefigurationArguments
namespace Lombard

/-- IV.3.1–2. Sufficiency of prescribed washing and words supplies a counterexample to requiring every adornment. SCTA pl-l4d3c1-d1e118, pl-l4d3c1-d1e121, pl-l4d3c1-d1e131, pl-l4d3c2-d1e118, pl-l4d3c2-d1e121. -/
theorem the_absence_of_baptismal_ornament_does_not_entail_the_absence_of_baptism {Rite : Type}
    (plain : Rite)
    (water words valid ornament : Rite → Prop)
    (matter : water plain)
    (form : words plain)
    (unadorned : ¬ ornament plain)
    (sufficient : ∀ x, water x → words x → valid x) :
    valid plain ∧ ¬ (∀ x, valid x → ornament x) := by
  have sacrament := sufficient plain matter form
  exact ⟨sacrament, fun requirement => unadorned (requirement plain sacrament)⟩

/-- IV.3.3–4. The three relations signified by Christ as the anointed identify Son, Father, and Spirit. SCTA pl-l4d3c3-d1e112, pl-l4d3c4-d1e130. -/
theorem the_name_of_the_anointed_can_indicate_three_distinct_personal_roles {Person : Type}
    (son father spirit : Person)
    (indicated anointed anointer instrument : Person → Prop)
    (sonMeaning : anointed son)
    (fatherMeaning : anointer father)
    (spiritMeaning : instrument spirit)
    (subjectRule : ∀ x, anointed x → indicated x)
    (agentRule : ∀ x, anointer x → indicated x)
    (meansRule : ∀ x, instrument x → indicated x) :
    indicated son ∧ indicated father ∧ indicated spirit := by
  exact ⟨subjectRule son sonMeaning, agentRule father fatherMeaning, meansRule spirit spiritMeaning⟩

/-- IV.3.5. An attested earlier use excludes the postresurrection commission as the first institution. SCTA pl-l4d3c5-d1e115, pl-l4d3c5-d1e118, pl-l4d3c5-d1e121, pl-l4d3c5-d1e125, pl-l4d3c5-d1e128. -/
theorem apostolic_baptism_before_the_passion_excludes_first_institution_after_the_resurrection {Stage : Type}
    (judea : Stage)
    (operative instituted : Stage → Prop)
    (firstAtCommission : Prop)
    (ministry : operative judea)
    (presupposition : ∀ t, operative t → instituted t)
    (lateDating : firstAtCommission → ¬ instituted judea) :
    instituted judea ∧ ¬ firstAtCommission := by
  have established := presupposition judea ministry
  exact ⟨established, fun late => lateDating late established⟩

/-- IV.3.8. The final Passover grounds the date of expiry of the legal rites on Lombard’s account. SCTA pl-l4d3c8-d1e115, pl-l4d3c8-d1e118. -/
theorem christs_observance_of_passover_excludes_the_expiry_of_all_legal_observances_before_the_passion {Stage : Type}
    (eve : Stage)
    (christObserved lawful : Stage → Prop)
    (expiredBeforePassion : Prop)
    (passover : christObserved eve)
    (rightAction : ∀ t, christObserved t → lawful t)
    (priorAbolition : expiredBeforePassion → ¬ lawful eve) :
    lawful eve ∧ ¬ expiredBeforePassion := by
  have permitted := rightAction eve passover
  exact ⟨permitted, fun expired => priorAbolition expired permitted⟩

/-- IV.4.1. Distinguish initial remission from ultimate salvation in the exegesis of the saying about the elect. SCTA pl-l4d4c1-d1e115, pl-l4d4c1-d1e118, pl-l4d4c1-d1e124. -/
theorem present_remission_does_not_entail_final_salvation_from_the_universality_of_infant_baptism {Person : Type}
    (child : Person)
    (baptizedInfant remitted finallySaved : Person → Prop)
    (recipient : baptizedInfant child)
    (universality : ∀ p, baptizedInfant p → remitted p)
    (finalLoss : ¬ finallySaved child) :
    remitted child ∧ ¬ (∀ p, remitted p → finallySaved p) := by
  have clean := universality child recipient
  exact ⟨clean, fun all => finalLoss (all child clean)⟩

/-- IV.4.2–3. A feigned reception followed by sincere conversion separates the timing of the sign and its fruit. SCTA pl-l4d4c2-d1e115, pl-l4d4c2-d1e118, pl-l4d4c2-d1e127, pl-l4d4c2-d1e137, pl-l4d4c2-d1e143, pl-l4d4c2-d1e170. -/
theorem a_recipient_may_retain_the_outward_baptism_while_its_saving_fruit_is_delayed {Stage : Type}
    (reception confession : Stage)
    (sign feigns fruitful : Stage → Prop)
    (outward : sign reception)
    (pretence : feigns reception)
    (barrier : ∀ t, feigns t → ¬ fruitful t)
    (laterGift : fruitful confession) :
    sign reception ∧ ¬ fruitful reception ∧ fruitful confession := by
  exact ⟨outward, barrier reception pretence, laterGift⟩

/-- IV.4.4. The freely given grace described in IV.1.5 has a witness in the willing person prevented from receiving water. SCTA pl-l4d4c4-d1e115, pl-l4d4c4-d1e118, pl-l4d4c4-d1e127, pl-l4d4c4-d1e131, pl-l4d4c4-d1e150, pl-l4d4c4-d1e171, pl-l4d4c4-d1e175, pl-l4d4c4-d1e178, pl-l4d4c4-d1e184, pl-l4d4c4-d1e187, pl-l4d4c4-d1e196, pl-l4d4c4-d1e199, pl-l4d4c4-d1e209, pl-l4d4c4-d1e215, pl-l4d4c4-d1e221, pl-l4d4c4-d1e224. -/
theorem necessity_and_the_desire_for_baptism_instantiate_the_freedom_of_the_giver {Case : Type}
    (catechumen : Case)
    (water willing unable grace : Case → Prop)
    (instituted : Prop)
    (ordinance : instituted)
    (desire : willing catechumen)
    (prevented : unable catechumen)
    (gift : ∀ x, willing x → unable x → grace x)
    (absence : ∀ x, unable x → ¬ water x) :
    instituted ∧ ¬ (∀ x, grace x → water x) := by
  exact a_divinely_instituted_means_of_grace_does_not_limit_the_giver_to_that_means catechumen grace water instituted ordinance (gift catechumen desire prevented) (absence catechumen prevented)

/-- IV.4.4. The correction concerning the thief does not invalidate an independent witness. SCTA pl-l4d4c4-d1e131, pl-l4d4c4-d1e153, pl-l4d4c4-d1e162. -/
theorem uncertainty_about_the_thiefs_baptism_does_not_remove_the_independent_case_of_valentinian {Person : Type}
    (valentinian : Person)
    (desired prevented receivedGrace baptized : Person → Prop)
    (intention : desired valentinian)
    (unfulfilled : prevented valentinian)
    (testimony : ∀ p, desired p → prevented p → receivedGrace p)
    (absence : ∀ p, prevented p → ¬ baptized p) :
    ∃ p, receivedGrace p ∧ ¬ baptized p := by
  exact ⟨valentinian, testimony valentinian intention unfulfilled, absence valentinian unfulfilled⟩

/-- IV.4.5–7. Release of outstanding satisfaction supplies a new benefit in someone already justified. SCTA pl-l4d4c5-d1e115, pl-l4d4c5-d1e118, pl-l4d4c5-d1e121, pl-l4d4c6-d1e112, pl-l4d4c6-d1e115, pl-l4d4c6-d1e124, pl-l4d4c6-d1e127, pl-l4d4c7-d1e115. -/
theorem new_baptismal_benefits_are_possible_for_one_whose_guilt_was_already_remitted {Stage : Type}
    (before after : Stage)
    (remitted owesSatisfaction : Stage → Prop)
    (already : remitted before)
    (debt : owesSatisfaction before)
    (release : ¬ owesSatisfaction after) :
    remitted before ∧ before ≠ after := by
  refine ⟨already, ?_⟩
  intro same
  exact release (same ▸ debt)

/-- IV.4.7. The reported gift-and-use distinction allows a child to have a gift without exercising it. SCTA pl-l4d4c7-d1e125, pl-l4d4c7-d1e128, pl-l4d4c7-d1e131, pl-l4d4c7-d1e144. -/
theorem possession_of_a_gift_in_infancy_can_precede_its_free_exercise {Person : Type}
    (child : Person)
    (gift mature exercises : Person → Prop)
    (endowment : gift child)
    (infancy : ¬ mature child)
    (agency : ∀ p, exercises p → mature p) :
    gift child ∧ ¬ (∀ p, gift p → exercises p) := by
  exact ⟨endowment, fun all => infancy (agency child (all child endowment))⟩

/-- IV.3. What opens heaven in the comparison with circumcision. SCTA pl-l4d3c9-d1e115, pl-l4d3c9-d1e118. -/
theorem the_same_offering_can_open_heaven_for_recipients_of_either_rite {History Event : Type}
    (old newEra : History)
    (offering : Event)
    (openedBy : History → Event → Prop)
    (rite : History → Event)
    (oldRite : rite old ≠ offering)
    (newRite : rite newEra ≠ offering)
    (counterfactual : openedBy old offering)
    (passion : openedBy newEra offering) :
    ∃ e, openedBy old e ∧ openedBy newEra e ∧ rite old ≠ e ∧ rite newEra ≠ e := by
  exact ⟨offering, counterfactual, passion, oldRite, newRite⟩

/-- IV.4. Why the baptized infant is counted among the faithful. SCTA pl-l4d4c4-d1e233, pl-l4d4c4-d1e243, pl-l4d4c4-d1e246. -/
theorem the_sacramental_name_faithful_does_not_entail_the_infants_present_act_of_believing {Person : Type}
    (infant : Person)
    (baptized calledFaithful assents : Person → Prop)
    (reception : baptized infant)
    (usage : ∀ p, baptized p → calledFaithful p)
    (noAct : ¬ assents infant) :
    calledFaithful infant ∧ ¬ (∀ p, calledFaithful p → assents p) := by
  have title := usage infant reception
  exact ⟨title, fun general => noAct (general infant title)⟩

/-- IV.3. Lombard gives both an analogy of washing and an argument about the availability of water. SCTA pl-l4d3c6-d1e115. -/
theorem the_choice_of_a_common_baptismal_matter_can_avoid_a_barrier_at_a_particular_place {Place Liquid : Type}
    (place : Place)
    (water wine : Liquid)
    (available : Place → Liquid → Prop)
    (validMatter : Liquid → Prop)
    (supply : available place water)
    (shortage : ¬ available place wine)
    (institution : validMatter water)
    (onlyWater : ∀ l, validMatter l → l = water) :
    (∃ l, available place l ∧ validMatter l) ∧ water ≠ wine ∧ ¬ validMatter wine := by
  have distinct : water ≠ wine := fun same => shortage (same ▸ supply)
  exact ⟨⟨water, supply, institution⟩, distinct, fun h => distinct (onlyWater wine h).symm⟩

/-- IV.4. The authority called Augustine in IV.4 is Fulgentius, De fide ad Petrum XXVII, rule XXIV. Lombard’s quotation gives eternal punishment without the treatise’s mention of fire. Compare II.33 c.2 §5 on original fault alone. SCTA pl-l4d4c4-d1e236. -/
theorem the_enduring_punishment_in_the_baptismal_citation_does_not_entail_the_penalty_of_material_fire {Person Penalty : Type}
    (child : Person)
    (loss fire remorse : Penalty)
    (ownConsent actual inherited unbaptized : Person → Prop)
    (imposed : Person → Penalty → Prop)
    (perpetual : Penalty → Prop)
    (caseData : unbaptized child ∧ inherited child ∧ ¬ actual child)
    (action : ∀ p, ownConsent p → actual p)
    (lossImposed : imposed child loss)
    (enduring : perpetual loss)
    (alone : ∀ mode, imposed child mode → mode = loss ∨ actual child)
    (fireSeparate : fire ≠ loss)
    (remorseSeparate : remorse ≠ loss) :
    (∃ p, unbaptized p ∧ inherited p ∧ ¬ ownConsent p ∧ (∃ mode, imposed p mode ∧ perpetual mode) ∧ ¬ imposed p fire) ∧ ¬ (∀ p, (∃ mode, imposed p mode ∧ perpetual mode) → imposed p fire) := by
  obtain ⟨noConsent, _, penalty, noFire, _⟩ := where_original_fault_alone_is_charged_the_loss_of_vision_excludes_material_fire_and_remorse child loss fire remorse ownConsent actual inherited imposed perpetual caseData.2.1 caseData.2.2 action lossImposed enduring alone fireSeparate remorseSeparate
  exact ⟨⟨child, caseData.1, caseData.2.1, noConsent, penalty, noFire⟩, fun general => noFire (general child penalty)⟩

/-- IV.3. Gregory gives two ecclesial customs distinct significations, and the Latin homily on the baptismal mystery supplies a second application of the threefold sign. SCTA pl-l4d3c7-d1e115, pl-l4d3c7-d1e118, pl-l4d3c7-d1e131, pl-l4d3c7-d1e143, pl-l4d3c7-d1e152. -/
theorem the_two_customs_of_immersion_allow_one_baptism_to_express_more_than_one_mystery {Rite Mystery : Type}
    (single tripleRite : Rite)
    (unity persons burial : Mystery)
    (baptism triple followsCustom : Rite → Prop)
    (signifies : Rite → Mystery → Prop)
    (rites : baptism single ∧ baptism tripleRite)
    (once : ¬ triple single)
    (three : triple tripleRite)
    (localRule : ∀ r, followsCustom r → triple r)
    (oneSign : ∀ r, baptism r → ¬ triple r → signifies r unity)
    (threeSigns : ∀ r, baptism r → triple r → signifies r persons ∧ signifies r burial)
    (differentMysteries : persons ≠ burial) :
    (signifies single unity ∧ signifies tripleRite persons ∧ signifies tripleRite burial) ∧ (∃ r, baptism r ∧ ¬ followsCustom r) ∧ ¬ (∀ r x y, signifies r x → signifies r y → x = y) := by
  have localCase := valid_single_immersion_and_local_custom single baptism followsCustom triple rites.1 once localRule
  have both := threeSigns tripleRite rites.2 three
  exact ⟨⟨oneSign single rites.1 once, both⟩, localCase, fun unique => differentMysteries (unique tripleRite persons burial both.1 both.2)⟩

/-- IV.4. Augustine invites the opponents to choose between no present remission and instantaneous remission followed by return. The later remedy and absence of rebaptism follow on either branch. SCTA pl-l4d4c2-d1e146, pl-l4d4c2-d1e161. -/
theorem both_branches_of_the_baptismal_dilemma_require_a_remedy_without_a_second_baptism {Case : Type}
    (recipient : Case)
    (instantPardon oldDebtReturns debtPersists needsRemedy hasBaptism repeatRite : Case → Prop)
    (cases : instantPardon recipient ∨ ¬ instantPardon recipient)
    (onPardon : ∀ p, instantPardon p → oldDebtReturns p)
    (onDelay : ∀ p, ¬ instantPardon p → debtPersists p)
    (returnedDebt : ∀ p, oldDebtReturns p → needsRemedy p)
    (unforgivenDebt : ∀ p, debtPersists p → needsRemedy p)
    (givenRite : hasBaptism recipient)
    (unrepeatable : ∀ p, hasBaptism p → ¬ repeatRite p) :
    (oldDebtReturns recipient ∨ debtPersists recipient) ∧ (needsRemedy recipient ∧ ¬ repeatRite recipient) := by
  have alternatives : oldDebtReturns recipient ∨ debtPersists recipient := cases.elim (fun yes => Or.inl (onPardon recipient yes)) (fun no => Or.inr (onDelay recipient no))
  exact ⟨alternatives, alternatives.elim (returnedDebt recipient) (unforgivenDebt recipient), unrepeatable recipient givenRite⟩

/-- IV.4. The hypothesis distinguishes a deed committed before the rite, remission at that instant, and new liability for that same deed just after it. Its construction reconciles two cited biblical formulations. SCTA pl-l4d4c2-d1e146. -/
theorem on_the_instantaneous_pardon_hypothesis_an_old_debt_can_be_counted_again_after_the_rite {Deed Stage : Type}
    (priorDeed : Deed)
    (instant subsequent : Stage)
    (inPast : Deed → Prop)
    (remitted chargeable : Deed → Stage → Prop)
    (pastDeed : inPast priorDeed)
    (breadth : ∀ x, inPast x → remitted x instant)
    (pardon : ∀ x t, remitted x t → ¬ chargeable x t)
    (returnUnderHatred : ∀ x, remitted x instant → chargeable x subsequent) :
    (remitted priorDeed instant ∧ ¬ chargeable priorDeed instant ∧ chargeable priorDeed subsequent) ∧ instant ≠ subsequent ∧ ¬ (∀ x, chargeable x subsequent → ¬ inPast x) := by
  have forgiven := breadth priorDeed pastDeed
  have free := pardon priorDeed instant forgiven
  have restored := returnUnderHatred priorDeed forgiven
  exact ⟨⟨forgiven, free, restored⟩, fun same => free (same ▸ restored), fun onlyNew => onlyNew priorDeed restored pastDeed⟩

/-- IV.4. Lombard answers from Augustine on the existing baptism becoming fruitful at sincere confession. The obstacle and later remission refer to one sacramental reception. SCTA pl-l4d4c2-d1e161, pl-l4d4c2-d1e170, pl-l4d4c7-d1e118. -/
theorem when_sincerity_removes_the_impediment_the_same_baptism_can_bear_its_fruit_without_repetition {Stage Rite : Type}
    (reception conversion : Stage)
    (firstRite : Rite)
    (held : Stage → Rite → Prop)
    (feigns sincere : Stage → Prop)
    (bearsFruit : Stage → Rite → Prop)
    (repeated : Stage → Prop)
    (original : held reception firstRite)
    (retained : held conversion firstRite)
    (pretence : feigns reception)
    (barrier : ∀ t, feigns t → ¬ bearsFruit t firstRite)
    (reform : sincere conversion)
    (released : ∀ t, held t firstRite → sincere t → bearsFruit t firstRite)
    (oneRite : ∀ t, held t firstRite → ¬ repeated t) :
    (held reception firstRite ∧ ¬ bearsFruit reception firstRite) ∧ (held conversion firstRite ∧ bearsFruit conversion firstRite ∧ ¬ repeated conversion) ∧ reception ≠ conversion := by
  have later := released conversion retained reform
  have stages := a_recipient_may_retain_the_outward_baptism_while_its_saving_fruit_is_delayed reception conversion (fun t => held t firstRite) feigns (fun t => bearsFruit t firstRite) original pretence barrier later
  exact ⟨⟨stages.1, stages.2.1⟩, ⟨retained, stages.2.2, oneRite conversion retained⟩, fun same => stages.2.1 (same ▸ later)⟩

/-- IV.4. Lombard’s first reading of Galatians restricts baptism in Christ to those conformed in dying to sin. His further reading distinguishes sacramental clothing common to recipients and sanctification of life. SCTA pl-l4d4c3-d1e115, pl-l4d4c3-d1e118, pl-l4d4c3-d1e121. -/
theorem the_two_readings_of_putting_on_christ_distinguish_conformity_in_grace_and_reception_of_the_sign {Person : Type}
    (insincere : Person)
    (baptized conforms indwelt outwardClothing : Person → Prop)
    (external : baptized insincere)
    (obstacle : ¬ indwelt insincere)
    (sign : ∀ p, baptized p → outwardClothing p)
    (grace : ∀ p, conforms p → indwelt p) :
    (∀ p, baptized p ∧ conforms p → indwelt p) ∧ (outwardClothing insincere ∧ ¬ conforms insincere) ∧ ¬ (∀ p, baptized p → indwelt p) := by
  exact ⟨fun p h => grace p h.2, ⟨sign insincere external, fun h => obstacle (grace insincere h)⟩, fun all => obstacle (all insincere external)⟩

/-- IV.4. Lombard gives baptism in the permanently insincere a signified object by comparison with what the same rite would effect without the obstruction. The signified condition need never obtain in the actual case. SCTA pl-l4d4c7-d1e118, pl-l4d4c7-d1e121. -/
theorem an_impeded_baptism_can_signify_the_good_it_would_bring_in_an_unimpeded_reception {Case Good : Type}
    (blocked unobstructed : Case)
    (remission : Good)
    (sameRite : Case → Case → Prop)
    (alwaysFeigns : Case → Prop)
    (produces signifies : Case → Good → Prop)
    (comparison : sameRite blocked unobstructed)
    (pretence : alwaysFeigns blocked)
    (obstruction : ∀ s, alwaysFeigns s → ¬ produces s remission)
    (normalEffect : produces unobstructed remission)
    (reading : ∀ s t x, sameRite s t → produces t x → signifies s x) :
    (signifies blocked remission ∧ ¬ produces blocked remission) ∧ blocked ≠ unobstructed ∧ ¬ (∀ s x, signifies s x → produces s x) := by
  have signified := reading blocked unobstructed remission comparison normalEffect
  have absent := obstruction blocked pretence
  exact ⟨⟨signified, absent⟩, fun same => absent (same ▸ normalEffect), fun all => absent (all blocked remission signified)⟩

/-- IV.4. Lombard explains why temporal penal conditions can remain by the dependence of victory upon a contest that immediate immortality would remove. SCTA pl-l4d4c6-d1e124, pl-l4d4c6-d1e127. -/
theorem immediate_immortality_at_baptism_would_remove_the_mortal_contest_and_its_possible_victory {State : Type}
    (present immediateImmortality : State)
    (immortal hasContest wins : State → Prop)
    (mortalCombat : hasContest present)
    (glorified : immortal immediateImmortality)
    (absence : ∀ s, immortal s → ¬ hasContest s)
    (victory : ∀ s, wins s → hasContest s) :
    (¬ hasContest immediateImmortality ∧ ¬ wins immediateImmortality) ∧ ¬ immortal present ∧ present ≠ immediateImmortality := by
  have peaceful := absence immediateImmortality glorified
  exact ⟨⟨peaceful, fun h => peaceful (victory immediateImmortality h)⟩, fun h => absence present h mortalCombat, fun same => peaceful (same ▸ mortalCombat)⟩

/-- IV.4. Lombard distinguishes a wrongly anticipated temporal reward from the life promised beyond present suffering. SCTA pl-l4d4c6-d1e127. -/
theorem the_motive_to_receive_baptism_for_immediate_ease_differs_from_its_promised_good {Good : Type}
    (temporalEase eternalLife : Good)
    (perishes promisedUltimate : Good → Prop)
    (takenAsPrice : Good → Prop)
    (earthly : perishes temporalEase)
    (kingdom : promisedUltimate eternalLife)
    (lasting : ∀ g, promisedUltimate g → ¬ perishes g)
    (mistakenExpectation : takenAsPrice temporalEase) :
    (takenAsPrice temporalEase ∧ ¬ promisedUltimate temporalEase) ∧ temporalEase ≠ eternalLife ∧ ¬ (∀ g, takenAsPrice g → promisedUltimate g) := by
  have different : ¬ promisedUltimate temporalEase := fun h => lasting temporalEase h earthly
  exact ⟨⟨mistakenExpectation, different⟩, fun same => different (same ▸ kingdom), fun all => different (all temporalEase mistakenExpectation)⟩

/-- IV.3. Lombard identifies the sacrament as the outward washing accomplished with the element under prescribed words. Augustine distinguishes the passing sound from the abiding power. SCTA pl-l4d3c1-d1e118, pl-l4d3c1-d1e121, pl-l4d3c2-d1e115. -/
theorem the_same_water_can_be_used_in_a_sacramental_washing_and_in_one_without_the_prescribed_words {Case Water : Type}
    (spoken silent : Case)
    (liquid : Case → Water)
    (washed words sacrament : Case → Prop)
    (sameWater : liquid spoken = liquid silent)
    (twoWashings : washed spoken ∧ washed silent)
    (difference : words spoken ∧ ¬ words silent)
    (constitution : ∀ x, sacrament x ↔ washed x ∧ words x) :
    (sacrament spoken ∧ ¬ sacrament silent) ∧ ¬ (∀ x y, liquid x = liquid y → washed x → washed y → (sacrament x ↔ sacrament y)) := by
  have rite := (constitution spoken).2 ⟨twoWashings.1, difference.1⟩
  have missing : ¬ sacrament silent := fun h => difference.2 ((constitution silent).1 h).2
  exact ⟨⟨rite, missing⟩, fun fixesRite => missing ((fixesRite spoken silent sameWater twoWashings.1 twoWashings.2).1 rite)⟩

/-- IV.3. Nicholass reply treats both the Trinitarian and the Christ-name formula as received baptism and excludes repetition in the reported case. SCTA pl-l4d3c3-d1e118. -/
theorem accepting_either_baptismal_invocation_in_nicholass_case_excludes_a_second_baptism_on_either_ground {Person : Type}
    (recipient : Person)
    (namedTrinity namedChrist received mayRepeat : Person → Prop)
    (report : namedTrinity recipient ∨ namedChrist recipient)
    (firstForm : ∀ p, namedTrinity p → received p)
    (secondForm : ∀ p, namedChrist p → received p)
    (oneBaptism : ∀ p, received p → ¬ mayRepeat p) :
    received recipient ∧ ¬ mayRepeat recipient ∧ ¬ (namedChrist recipient ∧ mayRepeat recipient) := by
  have actual := report.elim (firstForm recipient) (secondForm recipient)
  have exclusion := oneBaptism recipient actual
  exact ⟨actual, exclusion, fun both => exclusion both.2⟩

/-- IV.3. Ambrose infers three persons signified by naming the Anointed. This inference is about what is signified, even when only one of the persons is expressly named. SCTA pl-l4d3c3-d1e112, pl-l4d3c4-d1e118, pl-l4d3c4-d1e130, pl-l4d3c4-d1e137. -/
theorem naming_the_anointed_can_signify_each_person_without_pronouncing_each_personal_name {Person : Type}
    (son father spirit : Person)
    (spoken indicated anointed anointer instrument : Person → Prop)
    (utterance : ∀ p, spoken p ↔ p = son)
    (distinct : father ≠ son ∧ spirit ≠ son)
    (subject : anointed son)
    (agent : anointer father)
    (unction : instrument spirit)
    (subjectRule : ∀ x, anointed x → indicated x)
    (agentRule : ∀ x, anointer x → indicated x)
    (meansRule : ∀ x, instrument x → indicated x) :
    (indicated son ∧ indicated father ∧ indicated spirit) ∧ (spoken son ∧ ¬ spoken father ∧ ¬ spoken spirit) ∧ ¬ (∀ p, indicated p → spoken p) := by
  have three := the_name_of_the_anointed_can_indicate_three_distinct_personal_roles son father spirit indicated anointed anointer instrument subject agent unction subjectRule agentRule meansRule
  have noFather : ¬ spoken father := fun h => distinct.1 ((utterance father).1 h)
  have noSpirit : ¬ spoken spirit := fun h => distinct.2 ((utterance spirit).1 h)
  exact ⟨three, ⟨(utterance son).2 rfl, noFather, noSpirit⟩, fun all => noFather (all father three.2.1)⟩

/-- IV.3. Lombard narrows Ambroses warning about an empty mystery when the names are pronounced. Incorrect belief about divine power and the intention to baptize are distinct predicates. SCTA pl-l4d3c4-d1e118, pl-l4d3c4-d1e137, pl-l4d3c4-d1e140. -/
theorem ambroses_warning_about_three_names_is_restricted_by_lombard_to_absence_of_baptismal_intention {Act : Type}
    (empty sincere : Act)
    (fullExterior mistaken intendsBaptism valid : Act → Prop)
    (forms : fullExterior empty ∧ fullExterior sincere)
    (error : mistaken empty ∧ mistaken sincere)
    (intentions : ¬ intendsBaptism empty ∧ intendsBaptism sincere)
    (necessary : ∀ x, valid x → intendsBaptism x)
    (sufficient : ∀ x, fullExterior x → intendsBaptism x → valid x) :
    (mistaken empty ∧ ¬ valid empty) ∧ (mistaken sincere ∧ valid sincere) ∧ ¬ (∀ x, mistaken x → ¬ valid x) ∧ ¬ (∀ x, fullExterior x → valid x) := by
  have absent : ¬ valid empty := fun h => intentions.1 (necessary empty h)
  have present := sufficient sincere forms.2 intentions.2
  exact ⟨⟨error.1, absent⟩, ⟨error.2, present⟩, (fun rule => rule sincere error.2 present), fun alone => absent (alone empty forms.1)⟩

/-- IV.3. Lombard retains one name in the invocation while expressly naming three persons, and treats an alteration to the plural names as a change to the prescribed form. SCTA pl-l4d3c4-d1e146. -/
theorem the_singular_invocation_can_name_each_person_while_the_plural_departs_from_the_prescribed_form {Rite : Type}
    (singular plural : Rite)
    (threePersonalNames oneInvocation preservesForm valid : Rite → Prop)
    (persons : threePersonalNames singular ∧ threePersonalNames plural)
    (number : oneInvocation singular ∧ ¬ oneInvocation plural)
    (ritualForm : ∀ x, threePersonalNames x → (preservesForm x ↔ oneInvocation x))
    (essential : ∀ x, valid x → preservesForm x) :
    (preservesForm singular ∧ ¬ preservesForm plural) ∧ ¬ valid plural ∧ ¬ (∀ x, threePersonalNames x → preservesForm x) := by
  have prescribed := (ritualForm singular persons.1).2 number.1
  have departed : ¬ preservesForm plural := fun h => number.2 ((ritualForm plural persons.2).1 h)
  exact ⟨⟨prescribed, departed⟩, (fun h => departed (essential plural h)), fun all => departed (all plural persons.2)⟩

/-- IV.3. Ambrose argues for the Trinity being designated when the Father or the Spirit is named. The Father has a Son and the Spirit of his mouth; the Spirit proceeds from the Father and belongs to the Son. SCTA pl-l4d3c4-d1e115, pl-l4d3c4-d1e130, pl-l4d3c4-d1e137. -/
theorem naming_father_or_spirit_can_designate_all_three_persons_through_their_distinct_relations {Person : Type}
    (father son spirit : Person)
    (indicates : Person → Person → Prop)
    (sonOf breathOf proceedsFrom spiritOf : Person → Person → Prop)
    (selfName : ∀ p, indicates p p)
    (generation : sonOf son father)
    (breath : breathOf spirit father)
    (procession : proceedsFrom spirit father)
    (belonging : spiritOf spirit son)
    (fatherMeaning : ∀ p q, sonOf q p ∨ breathOf q p → indicates p q)
    (spiritMeaning : ∀ p q, proceedsFrom p q ∨ spiritOf p q → indicates p q) :
    (indicates father father ∧ indicates father son ∧ indicates father spirit) ∧ (indicates spirit father ∧ indicates spirit son ∧ indicates spirit spirit) := by
  exact ⟨⟨selfName father, fatherMeaning father son (Or.inl generation), fatherMeaning father spirit (Or.inr breath)⟩, ⟨spiritMeaning spirit father (Or.inl procession), spiritMeaning spirit son (Or.inr belonging), selfName spirit⟩⟩

/-- IV.4. Cyprian’s illustration concerns the thief confessing when crucified. Augustine distinguishes his reason for execution from the moment when he believed. In De anima Augustine also credits his confession with the measure of a martyr. SCTA pl-l4d4c4-d1e131, pl-l4d4c4-d1e150. -/
theorem the_thiefs_confession_during_punishment_can_reach_the_measure_of_witness_without_becoming_the_cause_of_his_sentence {Person : Type}
    (thief : Person)
    (punishedForCrime punishedForChrist confessesDuring witnessMeasure : Person → Prop)
    (crime : punishedForCrime thief)
    (causeRule : ∀ p, punishedForCrime p → ¬ punishedForChrist p)
    (confession : confessesDuring thief)
    (weight : witnessMeasure thief) :
    (confessesDuring thief ∧ ¬ punishedForChrist thief) ∧ ¬ (∀ p, witnessMeasure p → punishedForChrist p) := by
  have cause := causeRule thief crime
  exact ⟨⟨confession,cause⟩,fun universal => cause (universal thief weight)⟩

/-- IV.4. Augustine judges the material absence of baptism uncertain. The promise and the confession remain fixed whether prior baptism is affirmed or denied, and neither assignment alters the independent Valentinian evidence in the Master. SCTA pl-l4d4c4-d1e131, pl-l4d4c4-d1e153, pl-l4d4c4-d1e162. -/
theorem the_promised_paradise_and_the_cause_of_the_thiefs_execution_leave_his_prior_water_baptism_undetermined {Person : Type}
    (thief : Person)
    (punishedForCrime punishedForChrist confessesDuring witnessMeasure : Person → Prop)
    (valentinian : Person)
    (desired prevented receivedGrace baptized : Person → Prop)
    (crime : punishedForCrime thief)
    (causeRule : ∀ p, punishedForCrime p → ¬ punishedForChrist p)
    (confession : confessesDuring thief)
    (weight : witnessMeasure thief)
    (promise : receivedGrace thief)
    (different : thief ≠ valentinian)
    (intention : desired valentinian)
    (blocked : prevented valentinian)
    (testimony : ∀ p, desired p → prevented p → receivedGrace p)
    (absence : ∀ p, prevented p → ¬ baptized p) :
    (receivedGrace thief ∧ confessesDuring thief ∧ ¬ punishedForChrist thief) ∧ (∃ recorded : Person → Prop, ∃ unrecorded : Person → Prop, recorded thief ∧ ¬ unrecorded thief ∧ (∀ p, p ≠ thief → (recorded p ↔ unrecorded p)) ∧ ¬ recorded valentinian ∧ ¬ unrecorded valentinian) ∧ (∃ p, receivedGrace p ∧ ¬ baptized p) := by
  have cause := the_thiefs_confession_during_punishment_can_reach_the_measure_of_witness_without_becoming_the_cause_of_his_sentence thief punishedForCrime punishedForChrist confessesDuring witnessMeasure crime causeRule confession weight
  have independent := uncertainty_about_the_thiefs_baptism_does_not_remove_the_independent_case_of_valentinian valentinian desired prevented receivedGrace baptized intention blocked testimony absence
  have notSame : valentinian ≠ thief := fun same => different same.symm
  refine ⟨⟨promise,cause.1⟩,?_,independent⟩
  refine ⟨(fun p => p = thief ∨ baptized p),(fun p => p ≠ thief ∧ baptized p),Or.inl rfl,(fun h => h.1 rfl),?_,?_,?_⟩
  · intro p h
    exact ⟨fun hp => ⟨h,hp.resolve_left h⟩,fun hp => Or.inr hp.2⟩
  · exact fun h => (absence valentinian blocked) (h.resolve_left notSame)
  · exact fun h => (absence valentinian blocked) h.2

/-- IV.4. Ambrose appeals to the crown of catechumen martyrs to defeat the objection based simply on the absence of solemn baptism. Granting that exception does not settle the case of a catechumen prevented without martyrdom. SCTA pl-l4d4c4-d1e162, pl-l4d4c4-d1e196, pl-l4d4c4-d1e209. -/
theorem the_martyr_exception_refutes_a_universal_water_requirement_while_further_evidence_is_needed_for_the_prevented_nonmartyr {Person : Type}
    (martyr prevented : Person)
    (water diesForFaith devotion : Person → Prop)
    (noWater : ¬ water martyr ∧ ¬ water prevented)
    (blood : diesForFaith martyr)
    (other : ¬ diesForFaith prevented)
    (will : devotion prevented) :
    ∃ narrower : Person → Prop, ∃ extended : Person → Prop, (narrower martyr ∧ extended martyr) ∧ (¬ (∀ p, narrower p → water p) ∧ ¬ (∀ p, extended p → water p)) ∧ (¬ narrower prevented ∧ extended prevented) := by
  let narrow : Person → Prop := fun p => water p ∨ diesForFaith p
  let broad : Person → Prop := fun p => narrow p ∨ devotion p
  have witness : narrow martyr := Or.inr blood
  have second : broad martyr := Or.inl witness
  exact ⟨narrow,broad,⟨witness,second⟩,⟨fun h => noWater.1 (h martyr witness),fun h => noWater.1 (h martyr second)⟩,⟨fun h => h.elim noWater.2 other,Or.inr will⟩⟩

/-- IV.4. Gennadius c.74 states the restrictive catechumen rule, the exception and its rationale. Lombard distinguishes inability from having had time for the rite. Under his reading the narrower universal and his own account disagree on the willing prevented nonmartyr. SCTA pl-l4d4c4-d1e196, pl-l4d4c4-d1e209, pl-l4d4c4-d1e215, pl-l4d4c4-d1e221. -/
theorem the_masters_time_qualification_to_the_catechumen_rule_changes_its_verdict_on_the_willing_adult_prevented_without_martyrdom {Person : Type}
    (martyr prevented : Person)
    (water diesForFaith devotion catechumen able saved : Person → Prop)
    (noWater : ¬ water martyr ∧ ¬ water prevented)
    (blood : diesForFaith martyr)
    (other : ¬ diesForFaith prevented)
    (will : devotion prevented)
    (preparation : catechumen prevented)
    (unable : ¬ able prevented)
    (gift : ∀ p, catechumen p → devotion p → ¬ able p → saved p) :
    (saved prevented ∧ ¬ (∀ p, catechumen p → ¬ water p → saved p → diesForFaith p)) ∧ (∃ narrower : Person → Prop, ∃ extended : Person → Prop, (narrower martyr ∧ extended martyr) ∧ (¬ (∀ p, narrower p → water p) ∧ ¬ (∀ p, extended p → water p)) ∧ (¬ narrower prevented ∧ extended prevented)) := by
  have savedHere := gift prevented preparation will unable
  have qualified := the_martyr_exception_refutes_a_universal_water_requirement_while_further_evidence_is_needed_for_the_prevented_nonmartyr martyr prevented water diesForFaith devotion noWater blood other will
  exact ⟨⟨savedHere,fun rule => other (rule prevented preparation noWater.2 savedHere)⟩,qualified⟩

/-- IV.4. John 3:5 can be read as excluding the able despiser or as requiring the regeneration ordinarily given in water. The first excludes a deliberate refusal; the second can hold for the willing person prevented from receiving the outward rite. SCTA pl-l4d4c4-d1e171, pl-l4d4c4-d1e175. -/
theorem the_two_readings_of_rebirth_in_john_distinguish_the_despisers_opportunity_and_the_prevented_persons_regeneration {Person : Type}
    (prevented despiser : Person)
    (water willing unable contempt reborn enters : Person → Prop)
    (instituted : Prop)
    (ordinance : instituted)
    (desire : willing prevented)
    (blocked : unable prevented)
    (grace : ∀ p, willing p → unable p → enters p)
    (absence : ∀ p, unable p → ¬ water p)
    (refusal : contempt despiser ∧ ¬ unable despiser)
    (precept : ∀ p, contempt p → ¬ unable p → ¬ enters p)
    (regeneration : ∀ p, enters p → reborn p) :
    (¬ enters despiser ∧ (enters prevented ∧ reborn prevented ∧ ¬ water prevented)) ∧ (instituted ∧ ¬ (∀ p, enters p → water p)) ∧ prevented ≠ despiser := by
  have counter := necessity_and_the_desire_for_baptism_instantiate_the_freedom_of_the_giver prevented water willing unable enters instituted ordinance desire blocked grace absence
  have admitted := grace prevented desire blocked
  have excluded := precept despiser refusal.1 refusal.2
  exact ⟨⟨excluded,admitted,regeneration prevented admitted,absence prevented blocked⟩,counter,fun same => excluded (same ▸ admitted)⟩

/-- IV.4. The gloss on Hebrews 6 explains baptism in water, penance and blood by cleansing. Lombard and his Pauline gloss reserve the strict rite to washing in water with words and distinguish a common effect from repetition of the rite. SCTA pl-l4d4c4-d1e175, pl-l4d4c4-d1e178. -/
theorem calling_water_blood_and_penance_baptisms_for_a_common_effect_does_not_make_three_celebrations_of_the_water_rite {Mode : Type}
    (washing martyrdom penance : Mode)
    (hasWater hasWords cleanses namedBaptism strictRite : Mode → Prop)
    (washingSign : strictRite washing)
    (matter : ∀ m, strictRite m → hasWater m ∧ hasWords m)
    (differentMeans : ¬ hasWater martyrdom ∧ ¬ hasWater penance)
    (gifts : cleanses washing ∧ cleanses martyrdom ∧ cleanses penance)
    (extended : ∀ m, cleanses m → namedBaptism m) :
    (namedBaptism washing ∧ namedBaptism martyrdom ∧ namedBaptism penance) ∧ (strictRite washing ∧ ¬ strictRite martyrdom ∧ ¬ strictRite penance) ∧ ¬ (∀ m, namedBaptism m → strictRite m) := by
  have names := And.intro (extended washing gifts.1) (And.intro (extended martyrdom gifts.2.1) (extended penance gifts.2.2))
  have blood : ¬ strictRite martyrdom := fun h => differentMeans.1 (matter martyrdom h).1
  have sorrow : ¬ strictRite penance := fun h => differentMeans.2 (matter penance h).1
  exact ⟨names,⟨washingSign,blood,sorrow⟩,fun rule => blood (rule martyrdom names.2.1)⟩

/-- IV.4. Cornelius receives the gift before water but then receives baptism. Simon has the outward washing without its inward profit. The contrasting directions and the prohibition of contempt explain why earlier grace does not make the subsequent visible rite dispensable. SCTA pl-l4d4c4-d1e131, pl-l4d4c4-d1e224. -/
theorem cornelius_and_simon_witness_opposite_directions_of_separation_between_the_visible_rite_and_the_inward_gift {Stage : Type}
    (corneliusBefore corneliusAfter simon : Stage)
    (washed inner profits commanded : Stage → Prop)
    (priorGift : inner corneliusBefore ∧ ¬ washed corneliusBefore)
    (precedes : washed corneliusAfter ∧ commanded corneliusAfter)
    (simonCase : washed simon ∧ ¬ inner simon)
    (fruit : ∀ s, profits s → inner s)
    (gift : ∀ s, inner s → profits s) :
    (profits corneliusBefore ∧ ¬ washed corneliusBefore ∧ washed corneliusAfter ∧ commanded corneliusAfter) ∧ (washed simon ∧ ¬ profits simon) ∧ (¬ (∀ s, washed s → inner s) ∧ ¬ (∀ s, inner s → washed s)) := by
  have early := gift corneliusBefore priorGift.1
  have barren : ¬ profits simon := fun h => simonCase.2 (fruit simon h)
  exact ⟨⟨early,priorGift.2,precedes⟩,⟨simonCase.1,barren⟩,⟨fun rule => simonCase.2 (rule simon simonCase.1),fun rule => priorGift.2 (rule corneliusBefore priorGift.1)⟩⟩

/-- IV.4. Ambrosiaster reads Romans 11:29 as permitting mercy even without public signs of grief and retains heartfelt profession. Lombard interprets the exemption under exterior satisfaction and requires interior sorrow for the adult’s renewal. SCTA pl-l4d4c6-d1e115. -/
theorem the_exemption_from_exterior_lament_does_not_remove_the_hearts_profession_or_the_masters_requirement_of_interior_sorrow {Person : Type}
    (convert : Person)
    (adult renewed publicLament inwardSorrow heartfeltProfession : Person → Prop)
    (caseGiven : adult convert ∧ renewed convert ∧ ¬ publicLament convert)
    (profession : ∀ p, adult p → renewed p → heartfeltProfession p)
    (interior : ∀ p, adult p → renewed p → inwardSorrow p) :
    (heartfeltProfession convert ∧ inwardSorrow convert ∧ ¬ publicLament convert) ∧ ¬ (∀ p, adult p → ¬ publicLament p → ¬ renewed p) ∧ ¬ (∀ p, inwardSorrow p → publicLament p) := by
  have interiorAct := interior convert caseGiven.1 caseGiven.2.1
  have publicTest : ¬ (∀ p, adult p → ¬ publicLament p → ¬ renewed p) := fun rule => rule convert caseGiven.1 caseGiven.2.2 caseGiven.2.1
  exact ⟨⟨profession convert caseGiven.1 caseGiven.2.1,interiorAct,caseGiven.2.2⟩,publicTest,fun rule => caseGiven.2.2 (rule convert interiorAct)⟩

/-- IV.4. The 1916 print and Magister have divine judgment before baptism and also ecclesial judgment after reception. SCTA reads indicio in the second place. The distinct temporal predicates keep the earlier standing from depending on its later outward recognition. SCTA pl-l4d4c6-d1e115. -/
theorem ecclesial_recognition_after_baptism_can_be_new_while_the_already_justified_person_was_inside_in_the_divine_judgment {Stage : Type}
    (before after : Stage)
    (justified washed divineRecognition churchRecognition : Stage → Prop)
    (faith : justified before ∧ justified after)
    (difference : ¬ washed before ∧ washed after)
    (divine : ∀ s, justified s → divineRecognition s)
    (rite : ∀ s, washed s → churchRecognition s)
    (publicBoundary : ¬ churchRecognition before) :
    (divineRecognition before ∧ ¬ churchRecognition before) ∧ (divineRecognition after ∧ churchRecognition after) ∧ before ≠ after ∧ ¬ (∀ s, divineRecognition s → churchRecognition s) := by
  have prior := divine before faith.1
  have later := divine after faith.2
  exact ⟨⟨prior,publicBoundary⟩,⟨later,rite after difference.2⟩,fun same => difference.1 (same ▸ difference.2),fun coincide => publicBoundary (coincide before prior)⟩

/-- IV.4. The sacrament can signify the remission already obtained by faith while causing the release of the still outstanding temporal debt. The rule that it signifies its effects does not reverse into a rule that all its objects of signification first begin at the rite. SCTA pl-l4d4c7-d1e115. -/
theorem the_same_washing_can_signify_a_prior_remission_and_cause_the_release_of_a_still_outstanding_debt {Stage Good : Type}
    (before after : Stage)
    (priorPardon release : Good)
    (remitted owesSatisfaction : Stage → Prop)
    (signifies newlyGives : Good → Prop)
    (past : remitted before)
    (debt : owesSatisfaction before)
    (waived : ¬ owesSatisfaction after)
    (previousSign : signifies priorPardon)
    (priorGood : remitted before → ¬ newlyGives priorPardon)
    (releaseRule : owesSatisfaction before → ¬ owesSatisfaction after → newlyGives release)
    (effectRule : ∀ g, newlyGives g → signifies g) :
    (signifies priorPardon ∧ ¬ newlyGives priorPardon) ∧ (signifies release ∧ newlyGives release) ∧ priorPardon ≠ release ∧ before ≠ after ∧ ¬ (∀ g, signifies g → newlyGives g) := by
  have stages := new_baptismal_benefits_are_possible_for_one_whose_guilt_was_already_remitted before after remitted owesSatisfaction past debt waived
  have previous := priorGood stages.1
  have present := releaseRule debt waived
  exact ⟨⟨previousSign,previous⟩,⟨effectRule release present,present⟩,fun same => previous (same ▸ present),stages.2,fun converse => previous (converse priorPardon previousSign)⟩

/-- IV.3. Lombard says the result is the washing in the element. Three cases distinguish adding words to water alone, a washing without those words, and the prescribed washing. Same water and the two sorts of omission show that the element by itself or a verbal occurrence by itself does not identify the rite. SCTA pl-l4d3c1-d1e118, pl-l4d3c1-d1e121, pl-l4d3c1-d1e131. -/
theorem even_with_the_same_words_and_the_same_water_the_washing_still_distinguishes_a_baptism_from_merely_naming_its_material {Case Water : Type}
    (baptism silent noWashing : Case)
    (liquid : Case → Water)
    (washed words sacrament : Case → Prop)
    (shared : liquid baptism = liquid silent)
    (again : liquid baptism = liquid noWashing)
    (washedTwice : washed baptism ∧ washed silent)
    (spoke : words baptism ∧ ¬ words silent)
    (spokenAgain : words noWashing)
    (noAct : ¬ washed noWashing)
    (constitution : ∀ x, sacrament x ↔ (washed x ∧ words x)) :
    (sacrament baptism ∧ ¬ sacrament silent ∧ ¬ sacrament noWashing) ∧ ¬ (∀ x y, liquid x = liquid y → washed x → washed y → (sacrament x ↔ sacrament y)) ∧ ¬ (∀ x y, liquid x = liquid y → words x → words y → (sacrament x ↔ sacrament y)) := by
  have wordCase := the_same_water_can_be_used_in_a_sacramental_washing_and_in_one_without_the_prescribed_words baptism silent liquid washed words sacrament shared washedTwice spoke constitution
  have none : ¬ sacrament noWashing := fun h => noAct ((constitution noWashing).1 h).1
  exact ⟨⟨wordCase.1.1,wordCase.1.2,none⟩,wordCase.2,fun fromWords => none ((fromWords baptism noWashing again spoke.1 spokenAgain).1 wordCase.1.1)⟩

/-- IV.4. In Tractate 80.3 Augustine locates believing, presenting, blessing and washing on the Church’s side while expressly excluding the infant’s present personal assent and profession. The sacramental title faithful still applies to the child in Lombard’s account. Association with an act of faith does not identify the child as the agent. SCTA pl-l4d4c4-d1e233, pl-l4d4c4-d1e246. -/
theorem augustines_infant_example_assigns_belief_to_the_churchs_act_of_presentation_without_requiring_the_child_to_make_that_confession {Person : Type}
    (infant presenter : Person)
    (baptized calledFaithful believes professes : Person → Prop)
    (presentsFor : Person → Person → Prop)
    (cleansed : Person → Prop)
    (reception : baptized infant)
    (usage : ∀ p, baptized p → calledFaithful p)
    (noAssent : ¬ believes infant)
    (noProfession : ¬ professes infant)
    (presentation : presentsFor presenter infant)
    (faith : believes presenter)
    (promised : ∀ x y, believes x → presentsFor x y → baptized y → cleansed y) :
    (calledFaithful infant ∧ cleansed infant ∧ ¬ believes infant ∧ ¬ professes infant) ∧ (∃ p, presentsFor p infant ∧ believes p ∧ p ≠ infant) ∧ ¬ (∀ p, cleansed p → professes p) := by
  have title := the_sacramental_name_faithful_does_not_entail_the_infants_present_act_of_believing infant baptized calledFaithful believes reception usage noAssent
  have clean := promised presenter infant faith presentation reception
  exact ⟨⟨title.1,clean,noAssent,noProfession⟩,⟨presenter,presentation,faith,fun same => noAssent (same ▸ faith)⟩,fun all => noProfession (all infant clean)⟩

end Lombard
