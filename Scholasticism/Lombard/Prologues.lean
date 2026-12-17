import Scholasticism.Lombard.ThingsAndSigns

namespace Lombard.Prologues

/-- I, prologue, pll1prol-cadzdd. The innkeeper can rely on a promise
    for what is spent beyond the initial provision. The inference from the
    parable to the author's own hope requires an analogical premise. -/
theorem the_samaritan_figure_supplies_a_ground_for_hope {P W : Type}
    (keeper author : P) (care labour : W) (extra : P → W → Prop) (promised expects : P → W → Prop)
    (expenditure : extra keeper care) (pledge : ∀ w, extra keeper w → promised keeper w)
    (figure : promised keeper care → promised author labour)
    (trust : ∀ p w, promised p w → expects p w) :
    expects keeper care ∧ expects author labour := by
  have word := pledge care expenditure
  exact ⟨trust _ _ word, trust _ _ (figure word)⟩

/-- I, prologue, pll1prol-qnavet. An opposed pair of preferences can lead
    readers to defend opposed claims about the very same proposition. -/
theorem disagreement_by_preference_does_not_overturn_a_true_claim :
    ∃ (trueOf : Unit → Prop) (assents : Bool → Unit → Prop),
      trueOf () ∧ assents true () ∧ ¬ assents false () ∧
      ¬ (∀ r p, trueOf p → assents r p) :=
  ⟨fun _ => True, fun r _ => r = true, True.intro, rfl, Bool.noConfusion,
    fun all => Bool.noConfusion (all false () True.intro)⟩

/-- I, prologue, pll1prol-nidqhc. The collector's reply to the learned critic
    needs only one real beneficiary; attaching testimony to each included
    saying preserves access to its grounds. -/
theorem the_compilation_serves_a_reader_who_needs_the_collected_witnesses {R S W : Type}
    (reader : R) (needs finds : R → S → Prop) (saying : S) (included : S → Prop)
    (witness : S → W) (cited : W → Prop) (need : needs reader saying)
    (selection : included saying) (access : ∀ r s, needs r s → included s → finds r s)
    (documentation : ∀ s, included s → cited (witness s)) :
    (∃ r s, needs r s ∧ finds r s ∧ cited (witness s)) ∧ ¬ (∀ r s, ¬ (needs r s ∧ finds r s)) := by
  have found := access _ _ need selection
  exact ⟨⟨reader,saying,need,found,documentation _ selection⟩, fun none => none _ _ ⟨need,found⟩⟩

/-- I, prologue, pll1prol-uaqcdp. An entry directing the reader to the
    right chapter succeeds if that chapter contains the object sought. -/
theorem a_prefixed_title_can_locate_a_sought_passage {Q C P : Type}
    (q : Q) (p : P) (entry : Q → C) (chapter : P → C) (contains : C → P → Prop)
    (index : entry q = chapter p) (location : ∀ x, contains (chapter x) x) :
    contains (entry q) p := index ▸ location p

/-- III, prologue, pl-l3prol-d1e112. The order of exposition follows two
    dependencies: to understand reparation one must know what has been
    injured; to understand the sacraments as remedies one needs the repair
    wrought by the Mediator. -/
theorem explaining_sacramental_remedy_presupposes_the_prior_account_of_injury {T : Type}
    (fall restoration remedies : T) (stage : T → Nat) (restores : stage fall < stage restoration)
    (applies : stage restoration < stage remedies) :
    stage fall < stage remedies ∧ ¬ stage remedies ≤ stage fall :=
  ⟨Nat.lt_trans restores applies, Nat.not_le_of_lt (Nat.lt_trans restores applies)⟩

/-- III.1 preface, pl-l3d1prae-d1e114. Galatians 4 specifies two purposes
    of sending the Son. Purpose can extend through an intermediate end. -/
theorem the_mission_orders_redemption_toward_adoption {E : Type}
    (sending redemption adoption : E) (forEnd : E → E → Prop)
    (redeem : forEnd sending redemption) (adopt : forEnd redemption adoption)
    (order : ∀ a b c, forEnd a b → forEnd b c → forEnd a c) :
    forEnd sending redemption ∧ forEnd sending adoption := ⟨redeem, order _ _ _ redeem adopt⟩

/-- III.1 preface, pl-l3d1prae-d1e120. The visible historical appearance
    identifies the sending under discussion. The charity fulfilling a
    command and the coming to pass of the promised redemption ground the
    two predicates drawn from John 1. -/
theorem grace_and_truth_name_distinct_fulfilments_at_the_advent {E : Type}
    (arrival sending : E) (appearance : E → Prop) (fulfilsLaw fulfilsPromise : E → Prop)
    (grace truth : E → Prop) (visible : appearance arrival)
    (mission : ∀ e, appearance e → e = sending) (charity : fulfilsLaw arrival)
    (redemption : fulfilsPromise arrival) (gift : ∀ e, fulfilsLaw e → grace e)
    (fidelity : ∀ e, fulfilsPromise e → truth e) :
    arrival = sending ∧ grace arrival ∧ truth arrival := ⟨mission _ visible, gift _ charity, fidelity _ redemption⟩

/-- IV, prologue, pl-l4prol-d1e112. I.1 distinguished the ranges of things
    and signs. A thing classified for enjoyment or use can still call for
    a distinct account of what it signifies. -/
theorem the_return_to_signs_preserves_the_earlier_account_of_things {X : Type}
    (sign thing : X → Prop) (rite : X) (points : X → X → Prop)
    (things : ∀ x, sign x → thing x) (remainder : ∃ x, thing x ∧ ¬ sign x)
    (sacredSign : sign rite) (reference : ∀ x, sign x → ∃ y, points x y) :
    thing rite ∧ (∃ y, points rite y) ∧ ¬ (∀ x, thing x → sign x) := by
  obtain ⟨asThing, wider⟩ := Lombard.things_extend_beyond_signs thing sign things remainder
  exact ⟨asThing _ sacredSign, reference _ sacredSign, wider⟩

/-- General prologue, pll1prol-qifacc. Faith described as already defended and an earlier witness made newly available to a reader. -/
theorem making_an_existing_testimony_accessible_can_disclose_a_ground_of_faith_already_in_place {Claim Witness Reader : Type}
    (teaching : Claim)
    (source : Witness)
    (student : Reader)
    (supports : Witness → Claim → Prop)
    (presented : Witness → Prop)
    (accessible : Reader → Witness → Prop)
    (alreadyAttested : Claim → Prop)
    (document : supports source teaching)
    (prior : ∀ s p, supports s p → alreadyAttested p)
    (selection : presented source)
    (instruction : ∀ s, presented s → accessible student s) :
    alreadyAttested teaching ∧ (∃ s, supports s teaching ∧ accessible student s) ∧ ¬ (∀ s, accessible student s → ¬ supports s teaching) := by
  have found := instruction source selection
  exact ⟨prior source teaching document, ⟨source, document, found⟩, fun empty => empty source found document⟩

/-- General prologue, pll1prol-qnavet. Hilary and the Pauline warning distinguish true teaching from teachers selected for fitting what the hearer wants. -/
theorem selecting_teachers_only_for_agreement_with_a_preference_cannot_by_itself_establish_their_claim {Claim Teacher : Type}
    (favored rejected : Claim)
    (speaker : Teacher)
    (wanted trueOf : Claim → Prop)
    (teaches : Teacher → Claim → Prop)
    (chosen : Teacher → Prop)
    (desire : wanted favored ∧ ¬ wanted rejected)
    (truths : ¬ trueOf favored ∧ trueOf rejected)
    (teaching : teaches speaker favored)
    (selection : ∀ t p, teaches t p → wanted p → chosen t) :
    (chosen speaker ∧ teaches speaker favored ∧ ¬ trueOf favored) ∧ (trueOf rejected ∧ ¬ wanted rejected) ∧ ¬ (∀ t p, chosen t → teaches t p → trueOf p) := by
  have preferred := selection speaker favored teaching desire.1
  exact ⟨⟨preferred, teaching, truths.1⟩, ⟨truths.2, desire.2⟩, fun enough => truths.1 (enough speaker favored preferred teaching)⟩

/-- General prologue, pll1prol-iqmpdl. The general prologue adopts Hilarys measured way of exposing an error. His original argument combines the unity confessed by Moses with the divinity confessed of the Son. -/
theorem hilarys_confession_of_one_god_and_of_the_sons_deity_excludes_both_separation_of_nature_and_identity_of_persons {Person Nature : Type}
    (father son : Person)
    (divineNature : Nature)
    (hasNature : Person → Nature → Prop)
    (isDivine : Person → Prop)
    (fatherDivine : isDivine father)
    (sonDivine : isDivine son)
    (oneDivinity : ∀ p n, isDivine p → (hasNature p n ↔ n = divineNature))
    (distinction : father ≠ son) :
    (hasNature father divineNature ∧ hasNature son divineNature ∧ father ≠ son) ∧ ¬ (∃ m n, hasNature father m ∧ hasNature son n ∧ m ≠ n) ∧ ¬ (∀ p q, hasNature p divineNature → hasNature q divineNature → p = q) := by
  have fathers := (oneDivinity father divineNature fatherDivine).2 rfl
  have sons := (oneDivinity son divineNature sonDivine).2 rfl
  refine ⟨⟨fathers, sons, distinction⟩, ?_, fun same => distinction (same father son fathers sons)⟩
  rintro ⟨m, n, f, s, separate⟩
  exact separate (((oneDivinity father m fatherDivine).1 f).trans ((oneDivinity son n sonDivine).1 s).symm)

/-- General prologue, pll1prol-nidqhc. Augustines source for Lombards free corrector distinguishes the authority of canonical writing from a human author and gives two admissible grounds of correction. -/
theorem augustines_free_corrector_can_reject_an_authors_error_by_scriptural_or_rational_evidence_without_rejecting_canonical_testimony {Claim : Type}
    (canonicalTeaching humanError unsupportedCharge : Claim)
    (canonical humanWriting establishedFalse shownByScripture shownByReason merePreference shouldRetain correctable : Claim → Prop)
    (scriptural : canonical canonicalTeaching)
    (firm : ∀ p, canonical p → shouldRetain p)
    (author : humanWriting humanError)
    (refuted : establishedFalse humanError)
    (evidence : shownByScripture humanError ∨ shownByReason humanError)
    (correction : ∀ p, humanWriting p → establishedFalse p → (shownByScripture p ∨ shownByReason p) → correctable p)
    (opinion : merePreference unsupportedCharge ∧ ¬ shownByScripture unsupportedCharge ∧ ¬ shownByReason unsupportedCharge)
    (grounds : ∀ p, correctable p → shownByScripture p ∨ shownByReason p) :
    (shouldRetain canonicalTeaching ∧ correctable humanError) ∧ (merePreference unsupportedCharge ∧ ¬ correctable unsupportedCharge) ∧ ¬ (∀ p, merePreference p → correctable p) := by
  have openToCorrection := correction humanError author refuted evidence
  have noGround : ¬ correctable unsupportedCharge := fun charge => (grounds unsupportedCharge charge).elim opinion.2.1 opinion.2.2
  exact ⟨⟨firm canonicalTeaching scriptural, openToCorrection⟩, ⟨opinion.1, noGround⟩, fun enough => noGround (enough unsupportedCharge opinion.1)⟩

/-- General prologue, pll1prol-nidqhc. The compiled authorities can help a reader while the additional wording of their compiler remains answerable to scriptural or rational correction. -/
theorem a_collection_can_be_useful_to_the_reader_and_its_author_while_its_claims_remain_open_to_reasoned_correction {Reader Saying Witness Claim : Type}
    (reader : Reader)
    (needs finds : Reader → Saying → Prop)
    (saying : Saying)
    (included : Saying → Prop)
    (witness : Saying → Witness)
    (cited : Witness → Prop)
    (canonicalTeaching humanError unsupportedCharge : Claim)
    (canonical humanWriting establishedFalse shownByScripture shownByReason merePreference shouldRetain correctable : Claim → Prop)
    (need : needs reader saying)
    (selection : included saying)
    (access : ∀ r s, needs r s → included s → finds r s)
    (documentation : ∀ s, included s → cited (witness s))
    (scriptural : canonical canonicalTeaching)
    (firm : ∀ p, canonical p → shouldRetain p)
    (author : humanWriting humanError)
    (refuted : establishedFalse humanError)
    (evidence : shownByScripture humanError ∨ shownByReason humanError)
    (correction : ∀ p, humanWriting p → establishedFalse p → (shownByScripture p ∨ shownByReason p) → correctable p)
    (opinion : merePreference unsupportedCharge ∧ ¬ shownByScripture unsupportedCharge ∧ ¬ shownByReason unsupportedCharge)
    (grounds : ∀ p, correctable p → shownByScripture p ∨ shownByReason p) :
    (∃ r s, needs r s ∧ finds r s ∧ cited (witness s)) ∧ (shouldRetain canonicalTeaching ∧ correctable humanError) ∧ ¬ (∀ p, merePreference p → correctable p) := by
  have utility := the_compilation_serves_a_reader_who_needs_the_collected_witnesses reader needs finds saying included witness cited need selection access documentation
  have test := augustines_free_corrector_can_reject_an_authors_error_by_scriptural_or_rational_evidence_without_rejecting_canonical_testimony canonicalTeaching humanError unsupportedCharge canonical humanWriting establishedFalse shownByScripture shownByReason merePreference shouldRetain correctable scriptural firm author refuted evidence correction opinion grounds
  exact ⟨utility.1, test.1, test.2.2⟩

/-- General prologue, pll1prol-qnavet. The Pauline designation of a ruler of the worldly need not confer creation or natural deity on its bearer. -/
theorem being_called_god_of_this_age_on_account_of_the_worldly_who_follow_a_tempter_does_not_give_the_tempter_the_work_of_the_creator {Agent Person : Type}
    (creator tempter : Agent)
    (adherent : Person)
    (worldly : Person → Prop)
    (follows : Person → Agent → Prop)
    (calledGodOfAge madeTheWorld trueGod : Agent → Prop)
    (persons : tempter ≠ creator)
    (worldling : worldly adherent)
    (following : follows adherent tempter)
    (appellation : ∀ a p, worldly p → follows p a → calledGodOfAge a)
    (creation : madeTheWorld creator)
    (oneCreator : ∀ a, madeTheWorld a → a = creator)
    (deity : ∀ a, trueGod a → madeTheWorld a) :
    (calledGodOfAge tempter ∧ ¬ madeTheWorld tempter ∧ ¬ trueGod tempter) ∧ madeTheWorld creator ∧ ¬ (∀ a, calledGodOfAge a → madeTheWorld a) := by
  have title := appellation tempter adherent worldling following
  have noCreation : ¬ madeTheWorld tempter := fun act => persons (oneCreator tempter act)
  exact ⟨⟨title,noCreation,fun divine => noCreation (deity tempter divine)⟩,creation,fun all => noCreation (all tempter title)⟩

/-- General prologue, pll1prol-qnavet. A hearer who is prompted towards a preferred falsehood supplies a case of both influence and personal choice. -/
theorem an_influence_on_the_readers_preference_is_compatible_with_the_readers_choosing_a_teacher_for_a_false_claim {Agent Claim Teacher : Type}
    (tempter hearer : Agent)
    (favored rejected : Claim)
    (speaker : Teacher)
    (suggests : Agent → Agent → Claim → Prop)
    (wanted trueOf : Claim → Prop)
    (teaches : Teacher → Claim → Prop)
    (chosen : Teacher → Prop)
    (suggestion : suggests tempter hearer favored)
    (desire : wanted favored ∧ ¬ wanted rejected)
    (truths : ¬ trueOf favored ∧ trueOf rejected)
    (teaching : teaches speaker favored)
    (selection : ∀ t p, teaches t p → wanted p → chosen t) :
    (suggests tempter hearer favored ∧ wanted favored ∧ chosen speaker ∧ ¬ trueOf favored) ∧ (trueOf rejected ∧ ¬ wanted rejected) ∧ ¬ (∀ t p, chosen t → teaches t p → trueOf p) := by
  have choice := selecting_teachers_only_for_agreement_with_a_preference_cannot_by_itself_establish_their_claim favored rejected speaker wanted trueOf teaches chosen desire truths teaching selection
  exact ⟨⟨suggestion,desire.1,choice.1.1,choice.1.2.2⟩,choice.2.1,choice.2.2⟩

/-- General prologue, pll1prol-hidqld. Setting a testimony before others can serve the stated public purpose of a lamp without guaranteeing assent or making the compiler’s reputation its end. -/
theorem a_witness_placed_in_view_of_others_can_answer_the_lamps_purpose_while_leaving_their_assent_open {Witness Reader : Type}
    (testimony : Witness)
    (receptive refractory : Reader)
    (offered : Witness → Prop)
    (canConsult assents : Reader → Witness → Prop)
    (aimsAtDivinePraise aimsAtOwnPraise : Witness → Prop)
    (publication : offered testimony)
    (available : ∀ w r, offered w → canConsult r w)
    (response : assents receptive testimony ∧ ¬ assents refractory testimony)
    (intention : aimsAtDivinePraise testimony)
    (purpose : ∀ w, aimsAtDivinePraise w → ¬ aimsAtOwnPraise w) :
    (canConsult receptive testimony ∧ canConsult refractory testimony) ∧ (assents receptive testimony ∧ ¬ assents refractory testimony) ∧ receptive ≠ refractory ∧ ¬ (∀ r w, canConsult r w → assents r w) ∧ (offered testimony ∧ ¬ aimsAtOwnPraise testimony) := by
  have first := available testimony receptive publication
  have second := available testimony refractory publication
  have different : receptive ≠ refractory := fun same => response.2 (same ▸ response.1)
  exact ⟨⟨first,second⟩,response,different,fun all => response.2 (all refractory testimony second),publication,purpose testimony intention⟩

/-- General prologue, pll1prol-cadzdd. The widow’s gift and the different measure of what she retained. -/
theorem the_smallness_of_the_widows_gift_does_not_show_that_she_kept_a_greater_share_of_her_livelihood {Giver : Type}
    (widow affluent : Giver)
    (amount retained : Giver → Nat)
    (fromNeed : Giver → Prop)
    (coins : amount widow < amount affluent)
    (means : retained widow = 0 ∧ 0 < retained affluent)
    (need : ∀ p, retained p = 0 → fromNeed p) :
    (fromNeed widow ∧ amount widow < amount affluent ∧ retained widow < retained affluent) ∧ ¬ (∀ p q, amount p < amount q → retained q ≤ retained p) := by
  have less : retained widow < retained affluent := means.1 ▸ means.2
  exact ⟨⟨need widow means.1,coins,less⟩,fun all => (Nat.not_le_of_lt less) (all widow affluent coins)⟩

/-- General prologue, pll1prol-cadzdd. The ground of hope coexists with the acknowledged difficulty. -/
theorem a_reason_to_hope_for_recompense_and_a_reason_to_fear_the_labor_can_belong_to_the_same_writer {Person Work : Type}
    (keeper writer : Person)
    (care labor : Work)
    (extra promised expects : Person → Work → Prop)
    (difficult feared undertaken : Work → Prop)
    (expenditure : extra keeper care)
    (pledge : ∀ w, extra keeper w → promised keeper w)
    (figure : promised keeper care → promised writer labor)
    (trust : ∀ p w, promised p w → expects p w)
    (burden : difficult labor)
    (weakness : ∀ w, difficult w → feared w)
    (zeal : ∀ w, expects writer w → difficult w → undertaken w) :
    (expects writer labor ∧ feared labor ∧ undertaken labor) ∧ ¬ (∀ w, undertaken w → ¬ feared w) := by
  have hopes := the_samaritan_figure_supplies_a_ground_for_hope keeper writer care labor extra promised expects expenditure pledge figure trust
  have concern := weakness labor burden
  have acts := zeal labor hopes.2 burden
  exact ⟨⟨hopes.2,concern,acts⟩,fun all => all labor acts concern⟩

/-- General prologue, pll1prol-qnavet. The words of piety and the hearer’s conscience. -/
theorem an_outward_profession_can_survive_the_loss_of_the_conviction_it_appears_to_express {Teacher Claim : Type}
    (speaker : Teacher)
    (profession error : Claim)
    (utters holds spreads : Teacher → Claim → Prop)
    (trueOf pleasing : Claim → Prop)
    (confession : utters speaker profession ∧ trueOf profession)
    (lost : ¬ holds speaker profession)
    (preference : pleasing error ∧ ¬ trueOf error)
    (instruction : ∀ p, pleasing p → utters speaker p)
    (transmission : ∀ p, utters speaker p → ¬ trueOf p → spreads speaker p) :
    (utters speaker profession ∧ ¬ holds speaker profession) ∧ (spreads speaker error ∧ error ≠ profession) ∧ ¬ (∀ p, utters speaker p → holds speaker p) := by
  have taught := instruction error preference.1
  have disseminated := transmission error taught preference.2
  exact ⟨⟨confession.1,lost⟩,⟨disseminated,fun eq => preference.2 (eq ▸ confession.2)⟩,fun all => lost (all profession confession.1)⟩

/-- General prologue, pll1prol-hidqld. Checking the spread of error and exposing testimony. -/
theorem exposing_an_error_can_interrupt_its_further_transmission_without_obliging_every_reader_to_assent {Claim Reader : Type}
    (error witness : Claim)
    (learner resistant : Reader)
    (exposed available : Claim → Prop)
    (canTransmit accepts : Reader → Claim → Prop)
    (intervention : exposed error)
    (effect : ∀ p, exposed p → ¬ canTransmit learner p)
    (publication : available witness)
    (reaction : accepts learner witness ∧ ¬ accepts resistant witness) :
    (¬ canTransmit learner error ∧ available witness) ∧ ¬ (∀ r p, available p → accepts r p) ∧ learner ≠ resistant := by
  have stopped := effect error intervention
  exact ⟨⟨stopped,publication⟩,fun all => reaction.2 (all resistant witness publication),fun eq => reaction.2 (eq ▸ reaction.1)⟩

/-- General prologue, pll1prol-iqmpdl. Use of the author’s own words within the bounds of received testimony. -/
theorem adding_the_compilers_own_words_can_preserve_the_ground_received_from_an_earlier_authority {Text Claim : Type}
    (source exposition : Text)
    (doctrine : Claim)
    (wording : Text → Nat)
    (teaches : Text → Claim → Prop)
    (clarifies : Text → Text → Prop)
    (phrasing : wording exposition ≠ wording source)
    (authority : teaches source doctrine)
    (explanation : clarifies exposition source)
    (preservation : ∀ p q c, clarifies p q → teaches q c → teaches p c) :
    (teaches source doctrine ∧ teaches exposition doctrine) ∧ exposition ≠ source ∧ ¬ (∀ p q, teaches p doctrine → teaches q doctrine → wording p = wording q) := by
  have stated := preservation exposition source doctrine explanation authority
  exact ⟨⟨authority,stated⟩,fun eq => phrasing (congrArg wording eq),fun all => phrasing (all exposition source stated authority)⟩

/-- General prologue, pll1prol-nidqhc. Access to a saying and access to its authority. -/
theorem dispensing_with_a_search_of_the_original_volumes_can_preserve_access_to_the_cited_authority {Reader Saying Witness : Type}
    (reader : Reader)
    (saying : Saying)
    (needs finds : Reader → Saying → Prop)
    (included : Saying → Prop)
    (witness : Saying → Witness)
    (cited : Witness → Prop)
    (mustSearchVolumes : Reader → Saying → Prop)
    (need : needs reader saying)
    (selection : included saying)
    (access : ∀ r s, needs r s → included s → finds r s)
    (documentation : ∀ s, included s → cited (witness s))
    (shortcut : ∀ r s, finds r s → cited (witness s) → ¬ mustSearchVolumes r s) :
    (finds reader saying ∧ cited (witness saying) ∧ ¬ mustSearchVolumes reader saying) ∧ ¬ (∀ r s, needs r s → mustSearchVolumes r s) := by
  have found := access reader saying need selection
  have reference := documentation saying selection
  have shorter := shortcut reader saying found reference
  exact ⟨⟨found,reference,shorter⟩,fun all => shorter (all reader saying need)⟩

end Lombard.Prologues
