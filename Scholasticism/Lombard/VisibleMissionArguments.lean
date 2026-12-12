import Scholasticism.Lombard.SpiritAndOriginArguments
namespace Lombard

/-- I.15.2–4. The interpretation of visible sending transfers common agency to the act of sending. -/
theorem cooperation_in_forming_the_humanity_entails_cooperation_in_this_sending {Person : Type}
    (spirit son : Person)
    (formsHumanity sendsSon : Person → Prop)
    (spiritWorks : formsHumanity spirit)
    (sonWorks : formsHumanity son)
    (mission : ∀ p, formsHumanity p → sendsSon p) :
    sendsSon spirit ∧ sendsSon son := by
  exact ⟨mission spirit spiritWorks, mission son sonWorks⟩

/-- I.15.5. Index agency to the nature under which the work is done. -/
theorem the_servant_form_does_not_supply_the_divine_agency_of_the_assumption {Respect : Type}
    (divine human : Respect)
    (effectsAssumption : Respect → Prop)
    (asGod : effectsAssumption divine)
    (asMan : ¬ effectsAssumption human) :
    divine ≠ human := by
  intro heq
  exact asMan (heq ▸ asGod)

/-- I.15.9. A personal condition distinguishes invisible mission from bare manifestation. -/
theorem being_made_known_is_insufficient_to_call_the_father_sent {Person : Type}
    (father : Person)
    (known fromAnother sent : Person → Prop)
    (manifest : known father)
    (underived : ¬ fromAnother father)
    (origin : ∀ p, sent p → fromAnother p) :
    ∃ p, known p ∧ ¬ sent p := by
  exact ⟨father, manifest, fun h => underived (origin father h)⟩

/-- I.15.10. The Son sent by the Father shares the Father’s divine nature. -/
theorem a_mission_can_manifest_origin_without_inferior_nature {Person Nature : Type}
    (father son : Person)
    (sends : Person → Person → Prop)
    (nature : Person → Nature)
    (mission : sends father son)
    (one : nature father = nature son) :
    ¬ (∀ a b, sends a b → nature a ≠ nature b) := by
  intro lower
  exact lower father son mission one

/-- I.16.2. A strict self-comparison under the identical respect would be reflexive. -/
theorem a_strict_comparison_of_the_son_with_himself_needs_distinct_respects {Respect : Type}
    (divine human : Respect)
    (lower : Respect → Respect → Prop)
    (comparison : lower human divine)
    (strict : ∀ r, ¬ lower r r) :
    human ≠ divine := by
  intro same
  exact strict divine (same ▸ comparison)

/-- I.15 c.1, SCTA pll1d15c1-d1e3511. Lombard argues directly from a common act to the Spirit giving himself. -/
theorem the_spirits_self_giving_follows_from_the_common_external_operation {Person Work : Type}
    (father son spirit : Person)
    (giving : Work)
    (performs : Person → Work → Prop)
    (givenByWork : Work → Person)
    (sharedAct : performs father giving ∧ performs son giving)
    (common : ∀ w, performs father w → performs son w → performs spirit w)
    (recipient : givenByWork giving = spirit) :
    ∃ w, performs spirit w ∧ givenByWork w = spirit := by
  exact ⟨giving, common giving sharedAct.1 sharedAct.2, recipient⟩

/-- I.15 c.2. Augustine’s ubiquity argument excludes the local-travel reading of mission. SCTA pll1d15c1-d1e3582. -/
theorem an_omnipresent_persons_mission_cannot_be_arrival_at_a_previously_unoccupied_place {Place : Type}
    (destination : Place)
    (alreadyPresent newlyArrives : Place → Prop)
    (ubiquity : ∀ q, alreadyPresent q)
    (arrival : ∀ q, newlyArrives q → ¬ alreadyPresent q) :
    ¬ newlyArrives destination := by
  intro changeOfPlace
  exact arrival destination changeOfPlace (ubiquity destination)

/-- I.16 c.2. Hilary distinguishes authority in giving from the glory communicated through natural generation. SCTA pll1d16c2-d1e3579. -/
theorem the_fathers_authority_of_giving_the_sons_equal_glory_does_not_entail_inferiority_in_glory {Person Glory : Type}
    (father son : Person)
    (glory : Person → Glory)
    (givesTo : Person → Person → Prop)
    (lessInGlory : Person → Person → Prop)
    (origin : givesTo father son)
    (equality : glory son = glory father)
    (inferiority : ∀ p q, lessInGlory p q → glory p ≠ glory q) :
    ¬ lessInGlory son father ∧ ¬ (∀ p q, givesTo p q → lessInGlory q p) := by
  have equal : ¬ lessInGlory son father := fun less => inferiority son father less equality
  exact ⟨equal, fun always => equal (always father son origin)⟩

/-- I.15. The final sentence argues explicitly from equality of power; Augustine has identified the gift with the Spirit. SCTA pll1d15c1-d1e3485. -/
theorem excluding_the_spirit_from_the_power_to_give_the_personal_gift_would_break_equality_of_power {Person Gift : Type}
    (father spirit : Person)
    (personalGift : Gift)
    (canGive : Person → Gift → Prop)
    (givenPerson : Gift → Person)
    (giver : canGive father personalGift)
    (commonPower : ∀ g, canGive father g → canGive spirit g)
    (identity : givenPerson personalGift = spirit) :
    (∃ g, canGive spirit g ∧ givenPerson g = spirit) ∧ ¬ (canGive father personalGift ∧ ¬ canGive spirit personalGift) := by
  have ability := commonPower personalGift giver
  exact ⟨⟨personalGift, ability, identity⟩, fun gap => gap.2 ability⟩

/-- I.16. Augustine distinguishes the movement of the created sign and the hidden presence which it discloses. SCTA pll1d16c1-d1e3487. -/
theorem the_doves_or_tongues_temporal_arrival_can_signify_inward_gift_without_spatial_arrival_of_the_spirit {Place Sign : Type}
    (destination : Place)
    (appearance : Sign)
    (movesTo signifiesInwardGift : Sign → Place → Prop)
    (present arrives : Place → Prop)
    (motion : movesTo appearance destination)
    (sign : signifiesInwardGift appearance destination)
    (ubiquity : ∀ p, present p)
    (localMotion : ∀ p, arrives p → ¬ present p) :
    (movesTo appearance destination ∧ signifiesInwardGift appearance destination) ∧ ¬ arrives destination := by
  have noTravel := an_omnipresent_persons_mission_cannot_be_arrival_at_a_previously_unoccupied_place destination present arrives ubiquity localMotion
  exact ⟨⟨motion, sign⟩, noTravel⟩

/-- I.15 c.4. Ambrose’s reading of the unspecified giver as the Trinity makes the Son both the given person and an agent of this temporal giving. SCTA pll1d15c4-d1e3477. -/
theorem the_trinitys_giving_of_the_son_makes_him_an_agent_of_the_same_gift_he_is {Person Work : Type}
    (son : Person)
    (gift : Work)
    (divine : Person → Prop)
    (outward : Work → Prop)
    (acts : Person → Work → Prop)
    (personGiven : Work → Person)
    (begets : Person → Person → Prop)
    (deity : divine son)
    (mission : outward gift)
    (shared : ∀ p w, divine p → outward w → acts p w)
    (origin : ∀ p, ¬ begets p p)
    (prophecy : personGiven gift = son) :
    (∃ w, acts son w ∧ personGiven w = son) ∧ ¬ begets son son := by
  obtain ⟨participates, noSelfGeneration⟩ := son_cooperates_in_his_own_mission son gift divine outward acts begets deity mission shared origin
  exact ⟨⟨gift, participates, prophecy⟩, noSelfGeneration⟩

/-- I.16. The Spirit is not the source of his own eternal procession. Consistently with that denial, the common action of the three can include the Spirit giving himself temporally. A single use of from cannot carry the temporal claim back to an eternal self-origin. SCTA pll1d16c1-d1e3477. -/
theorem the_spirits_temporal_giving_of_himself_cannot_be_taken_for_an_eternal_procession_from_himself {Person Work : Type}
    (father son spirit : Person)
    (gift : Work)
    (performs : Person → Work → Prop)
    (givenByWork : Work → Person)
    (proceedsFrom : Person → Person → Prop)
    (sharedAct : performs father gift ∧ performs son gift)
    (common : ∀ w, performs father w → performs son w → performs spirit w)
    (recipient : givenByWork gift = spirit)
    (source : proceedsFrom spirit father ∧ proceedsFrom spirit son)
    (noSelf : ¬ proceedsFrom spirit spirit) :
    (∃ w, performs spirit w ∧ givenByWork w = spirit) ∧ (proceedsFrom spirit father ∧ proceedsFrom spirit son ∧ ¬ proceedsFrom spirit spirit) ∧ ¬ (∀ w, performs spirit w → proceedsFrom (givenByWork w) spirit) := by
  have selfGift := the_spirits_self_giving_follows_from_the_common_external_operation father son spirit gift performs givenByWork sharedAct common recipient
  refine ⟨selfGift,⟨source.1,source.2,noSelf⟩,?_⟩
  intro transfer
  obtain ⟨work,acts,who⟩ := selfGift
  exact noSelf (who ▸ transfer work acts)

/-- I.16. Lombard quotes the visible manifestation of the dove and tongues. In the continuation of the excerpt Augustine leaves open viewing the fire in spirit or by bodily eyes. Luke expressly attaches bodily form to the dove. SCTA pll1d16c1-d1e3487. -/
theorem the_language_of_appearance_in_acts_leaves_open_a_question_that_lukes_bodily_description_of_the_dove_settles {Reading Sign : Type}
    (outward inward : Reading)
    (dove fire : Sign)
    (seen byEyes : Reading → Sign → Prop)
    (commonDove : byEyes outward dove ∧ byEyes inward dove)
    (commonFire : seen outward fire ∧ seen inward fire)
    (bodily : byEyes outward fire)
    (spiritual : ¬ byEyes inward fire) :
    (∀ s, s = dove → byEyes outward s ∧ byEyes inward s) ∧ (seen outward fire ∧ seen inward fire) ∧ outward ≠ inward ∧ ¬ (∀ r, seen r fire → byEyes r fire) := by
  refine ⟨fun s who => who ▸ commonDove,commonFire,fun same => spiritual (same ▸ bodily),?_⟩
  exact fun collapse => spiritual (collapse inward commonFire.2)

/-- I.16. Augustine distinguishes the pre-existing rock which comes to signify Christ through an action from the decisive purpose of the newly appearing dove. Neither kind of sign requires a permanent personal assumption. SCTA pll1d16c1-d1e3545. -/
theorem the_rock_already_in_use_and_the_dove_produced_for_a_sign_have_different_origins_as_signs {Form : Type}
    (rock dove humanity : Form)
    (appears assumed permanent alreadyExisted signifies : Form → Prop)
    (doveShown : appears dove)
    (passes : ¬ permanent dove)
    (union : ∀ f, assumed f → permanent f)
    (incarnation : assumed humanity)
    (earlier : alreadyExisted rock ∧ signifies rock)
    (forSign : ¬ alreadyExisted dove ∧ signifies dove) :
    (signifies rock ∧ signifies dove ∧ rock ≠ dove) ∧ (∃ f, appears f ∧ ¬ assumed f) ∧ permanent humanity ∧ ¬ (∀ f, signifies f → alreadyExisted f) := by
  have distinction := visible_spirit_sign_need_not_be_assumed dove humanity appears assumed permanent doveShown passes union incarnation
  exact ⟨⟨earlier.2,forSign.2,fun same => forSign.1 (same ▸ earlier.1)⟩,distinction.1,distinction.2,fun always => forSign.1 (always dove forSign.2)⟩

/-- I.16. Augustine opposes the Word dwelling in a saint to the man assumed as the very Word. A greater degree of possessed wisdom would still be a difference of participation, which cannot yield personal identity. SCTA pll1d16c1-d1e3545. -/
theorem having_the_word_in_a_saint_does_not_make_the_saint_the_word_in_the_way_the_assumed_man_is_the_word {Person : Type}
    (word saint assumedMan : Person)
    (hasWord : Person → Prop)
    (participation : hasWord saint)
    (distinct : saint ≠ word)
    (incarnation : assumedMan = word) :
    (hasWord saint ∧ saint ≠ assumedMan) ∧ assumedMan = word ∧ ¬ (∀ p, hasWord p → p = word) := by
  exact ⟨⟨participation,fun same => distinct (same.trans incarnation)⟩,incarnation,fun identify => distinct (identify saint participation)⟩

/-- I.16. Augustine explicitly rules out conversion of the Spirit into the bodily manifestation, contrasting change of a creature with persistence of the Spirit. A sign can change at the Creator’s will without a change in the divine substance. SCTA pll1d16c1-d1e3487. -/
theorem a_transient_manifestation_does_not_imply_a_transformation_of_the_divine_nature_into_the_sign {Being : Type}
    (spirit signForm : Being)
    (mutable signifies : Being → Prop)
    (turnsInto : Being → Being → Prop)
    (unchanging : ¬ mutable spirit)
    (created : mutable signForm ∧ signifies signForm)
    (alteration : ∀ x y, turnsInto x y → mutable x) :
    (signifies signForm ∧ mutable signForm ∧ ¬ mutable spirit) ∧ spirit ≠ signForm ∧ ¬ turnsInto spirit signForm := by
  exact ⟨⟨created.2,created.1,unchanging⟩,fun same => unchanging (same.symm ▸ created.1),fun transforms => unchanging (alteration spirit signForm transforms)⟩

/-- I.15. Jeremiah 23:24 is spoken in the person of God. Augustine considers attribution to the Son and to the Father. In the latter case the Father is never without the Word. The search for escape from the Spirit in Psalm 138 supplies a separate witness for the Spirit. SCTA pll1d15c1-d1e3528. -/
theorem augustines_two_readings_of_the_speaker_in_jeremiah_allow_the_son_to_be_present_everywhere {Person Place : Type}
    (speaker father son spirit : Person)
    (present : Person → Place → Prop)
    (alternatives : speaker = son ∨ speaker = father)
    (jeremiah : ∀ q, present speaker q)
    (wordWithFather : ∀ q, present father q → present son q)
    (psalm : ∀ q, ¬ present spirit q → False) :
    (∀ q, present son q) ∧ (∀ q, present spirit q) := by
  constructor
  · intro q
    rcases alternatives with asSon | asFather
    · exact asSon ▸ jeremiah q
    · exact wordWithFather q (asFather ▸ jeremiah q)
  · intro q
    exact Classical.byContradiction (psalm q)

/-- I.15. John identifies the Father and the Son as senders of the Spirit. The Son describes his coming into the world and Paul names the sending of the Son. Combining this testimony with prior presence excludes a change of place for either mission. SCTA pll1d15c1-d1e3582. -/
theorem the_scriptural_sending_of_both_persons_and_the_two_senders_of_the_spirit_require_no_previous_local_absence {Person Place : Type}
    (speaker father son spirit : Person)
    (present : Person → Place → Prop)
    (world : Place)
    (sends : Person → Person → Prop)
    (comes : Person → Place → Prop)
    (entersPreviouslyEmpty : Person → Place → Prop)
    (alternatives : speaker = son ∨ speaker = father)
    (jeremiah : ∀ q, present speaker q)
    (wordWithFather : ∀ q, present father q → present son q)
    (psalm : ∀ q, ¬ present spirit q → False)
    (different : father ≠ son)
    (promiseFather : sends father spirit)
    (promiseSon : sends son spirit)
    (galatians : sends father son)
    (john : comes son world)
    (localEntry : ∀ p q, entersPreviouslyEmpty p q → ¬ present p q) :
    (comes son world ∧ sends father son) ∧ (∃ who, sends who son ∧ sends who spirit) ∧ (∃ x y, x ≠ y ∧ sends x spirit ∧ sends y spirit) ∧ (¬ entersPreviouslyEmpty son world ∧ ¬ entersPreviouslyEmpty spirit world) := by
  have ubiquity := augustines_two_readings_of_the_speaker_in_jeremiah_allow_the_son_to_be_present_everywhere speaker father son spirit present alternatives jeremiah wordWithFather psalm
  have noSon := an_omnipresent_persons_mission_cannot_be_arrival_at_a_previously_unoccupied_place world (present son) (entersPreviouslyEmpty son) ubiquity.1 (localEntry son)
  have noSpirit := an_omnipresent_persons_mission_cannot_be_arrival_at_a_previously_unoccupied_place world (present spirit) (entersPreviouslyEmpty spirit) ubiquity.2 (localEntry spirit)
  exact ⟨⟨john,galatians⟩,⟨father,galatians,promiseFather⟩,⟨father,son,different,promiseFather,promiseSon⟩,noSon,noSpirit⟩

/-- I.15. Augustine introduces the Johannine promises in an opponent’s claim that the sender is always greater. The Son’s cooperation in his own sending, adduced by the Master, gives a counterexample to a strict comparison of personal rank by the sender relation. SCTA pll1d15c1-d1e3514. -/
theorem the_sons_cooperation_in_his_own_mission_refutes_a_rule_that_every_sender_as_such_outranks_the_one_sent {Person Work : Type}
    (son : Person)
    (mission : Work)
    (divine : Person → Prop)
    (externalWork : Work → Prop)
    (acts : Person → Work → Prop)
    (begets sends outranks : Person → Person → Prop)
    (deity : divine son)
    (manifestation : externalWork mission)
    (common : ∀ p w, divine p → externalWork w → acts p w)
    (origin : ∀ p, ¬ begets p p)
    (temporalSender : ∀ p, acts p mission → sends p son)
    (strict : ∀ p, ¬ outranks p p) :
    (sends son son ∧ ¬ begets son son) ∧ ¬ (∀ p q, sends p q → outranks p q) := by
  have commonAct := son_cooperates_in_his_own_mission son mission divine externalWork acts begets deity manifestation common origin
  have selfSent := temporalSender son commonAct.1
  exact ⟨⟨selfSent,commonAct.2⟩,fun ranks => strict son (ranks son son selfSent)⟩

/-- I.15. The relational description given to someone can begin in time while the Spirit as God already exists before any such recipient. Augustine distinguishes the gift itself from a bare created effect by comparison with the flesh of a body. SCTA pll1d15c1-d1e3485. -/
theorem the_spirits_unchanging_divinity_and_the_onset_of_his_being_given_have_different_temporal_conditions {Time : Type}
    (before after : Time)
    (isGod givenToAnyone : Time → Prop)
    (eternity : ∀ t, isGod t)
    (earlier : ¬ givenToAnyone before)
    (later : givenToAnyone after) :
    before ≠ after ∧ (∃ t, isGod t ∧ ¬ givenToAnyone t) ∧ (∃ t, isGod t ∧ givenToAnyone t) ∧ ¬ (∀ t, isGod t → givenToAnyone t) := by
  exact ⟨fun same => earlier (same ▸ later),⟨before,eternity _,earlier⟩,⟨after,eternity _,later⟩,fun rule => earlier (rule before (eternity _))⟩

/-- I.15. Common external operation makes the Spirit an agent of his own temporal donation. Receiving an eternal origin from the Father and Son is a different relation from this temporal procession from himself. SCTA pll1d15c1-d1e3511. -/
theorem giving_himself_in_the_common_temporal_work_does_not_make_the_spirit_the_eternal_source_of_himself {Person Work : Type}
    (father son spirit : Person)
    (donation : Work)
    (performs : Person → Work → Prop)
    (personGiven : Work → Person)
    (sourceOfSelf : Person → Prop)
    (joint : performs father donation ∧ performs son donation)
    (common : ∀ w, performs father w → performs son w → performs spirit w)
    (identity : personGiven donation = spirit)
    (origin : ¬ sourceOfSelf spirit) :
    (∃ w, performs spirit w ∧ personGiven w = spirit) ∧ ¬ sourceOfSelf spirit ∧ ¬ (∀ p w, performs p w → personGiven w = p → sourceOfSelf p) := by
  obtain ⟨w,act,ident⟩ := the_spirits_self_giving_follows_from_the_common_external_operation father son spirit donation performs personGiven joint common identity
  exact ⟨⟨w,act,ident⟩,origin,fun h => origin (h spirit w act ident)⟩

/-- I.15. Galatians 4:4 explicitly names the sending and birth from a woman. Augustine adds the formative agency of the Spirit, both the common operation and the Gospel testimonies to the conception. SCTA pll1d15c2-d1e3477. -/
theorem the_spirits_agency_in_the_conception_is_a_further_reason_beside_the_literal_sending_clause_of_galatians {Person : Type}
    (father son spirit : Person)
    (forms sends namedInVerse : Person → Prop)
    (formation : forms father ∧ forms son ∧ forms spirit)
    (mission : ∀ p, forms p → sends p)
    (wording : namedInVerse father ∧ ¬ namedInVerse spirit) :
    (sends father ∧ sends son ∧ sends spirit) ∧ (∃ p, sends p ∧ ¬ namedInVerse p) ∧ ¬ (∀ p, sends p → namedInVerse p) := by
  have coop := cooperation_in_forming_the_humanity_entails_cooperation_in_this_sending spirit son forms sends formation.2.2 formation.2.1 mission
  exact ⟨⟨mission _ formation.1,coop.2,coop.1⟩,⟨spirit,coop.1,wording.2⟩,fun rule => wording.2 (rule spirit coop.1)⟩

/-- I.15. Ambrose interprets the first-person speaker of Isaiah 48:16 as Christ and makes a further argument from the opposed directions of sending. Its conclusion cannot use sender as a uniformly strict rank. SCTA pll1d15c3-d1e3483. -/
theorem the_reciprocal_sending_of_spirit_and_son_excludes_a_strict_order_of_divine_power_among_all_senders {Person : Type}
    (son spirit : Person)
    (sends higher : Person → Person → Prop)
    (isaiah : sends spirit son)
    (promise : sends son spirit)
    (asymmetry : ∀ a b, higher a b → ¬ higher b a) :
    (sends spirit son ∧ sends son spirit) ∧ ¬ (∀ a b, sends a b → higher a b) := by
  exact ⟨⟨isaiah,promise⟩,fun rule => asymmetry spirit son (rule _ _ isaiah) (rule _ _ promise)⟩

/-- I.15. Luke’s identification of the reading from Isaiah with Christ licenses anointing and mission as Son of Man. The Spirit above the anointed one in this respect does not put him above the Son in divinity. SCTA pll1d15c3-d1e3532. -/
theorem the_anointing_and_sending_in_luke_apply_to_the_son_as_man_while_the_spirit_is_in_him_as_god {Respect : Type}
    (human divine : Respect)
    (anointed commissioned spiritAbove spiritIn : Respect → Prop)
    (ministry : anointed human ∧ commissioned human)
    (anointing : ∀ r, anointed r → spiritAbove r)
    (deity : spiritIn divine ∧ ¬ spiritAbove divine) :
    human ≠ divine ∧ (spiritAbove human ∧ commissioned human) ∧ spiritIn divine ∧ ¬ (∀ r, spiritIn r → spiritAbove r) := by
  have above := anointing _ ministry.1
  exact ⟨fun same => deity.2 (same ▸ above),⟨above,ministry.2⟩,deity.1,fun rule => deity.2 (rule _ deity.1)⟩

/-- I.15. Ambrose supplements Isaiah’s unspecified donor with the Son’s gift of himself and rules out divine subjection to himself. The unnamed donor alone does not provide this evidence. SCTA pll1d15c4-d1e3477. -/
theorem the_unnamed_giver_in_isaiah_and_the_self_giving_of_the_son_in_galatians_leave_no_divine_self_subjection {Person : Type}
    (son : Person)
    (named gives : Person → Prop)
    (subjectTo : Person → Person → Prop)
    (prophet : ¬ named son)
    (galatians : gives son)
    (strict : ∀ p, ¬ subjectTo p p) :
    (∃ p, gives p ∧ ¬ named p) ∧ ¬ subjectTo son son ∧ ¬ (∀ p, gives p → subjectTo son p) := by
  exact ⟨⟨son,galatians,prophet⟩,strict son,fun rule => strict son (rule son galatians)⟩

/-- I.15. The Father sanctifies and hands over the Son while the Son sanctifies and hands over himself. The two scriptural instances independently defeat a rule excluding concurrence of self and other agency. SCTA pll1d15c4-d1e3488. -/
theorem sanctification_and_handing_over_supply_two_independent_counterexamples_to_the_exclusion_of_self_and_other_agency {Person : Type}
    (father son : Person)
    (sanctifies handsOver : Person → Person → Prop)
    (apart : father ≠ son)
    (sanctification : sanctifies father son ∧ sanctifies son son)
    (sacrifice : handsOver father son ∧ handsOver son son) :
    (∃ x y, x ≠ y ∧ sanctifies x y ∧ sanctifies y y) ∧ (∃ x y, x ≠ y ∧ handsOver x y ∧ handsOver y y) ∧ ¬ (∀ x y, x ≠ y → sanctifies x y → ¬ sanctifies y y) ∧ ¬ (∀ x y, x ≠ y → handsOver x y → ¬ handsOver y y) := by
  exact ⟨⟨father,son,apart,sanctification⟩,⟨father,son,apart,sacrifice⟩,fun h => h _ _ apart sanctification.1 sanctification.2,fun h => h _ _ apart sacrifice.1 sacrifice.2⟩

/-- I.15. The same Son who remains divine is visible under the assumed servant form. It is only the rejected conversion of the Word into a creature that would remove the abiding ground of his own divine cooperation. SCTA pll1d15c4-d1e3488. -/
theorem assuming_a_visible_humanity_while_retaining_the_divine_form_does_not_convert_the_word_into_a_visible_creature {Person : Type}
    (father son : Person)
    (retainsDivinity changedIntoCreature visibleInHumanity effectsAssumption : Person → Prop)
    (abiding : retainsDivinity son)
    (createdAppearance : visibleInHumanity son)
    (conversion : ∀ p, changedIntoCreature p → ¬ retainsDivinity p)
    (common : ∀ p, retainsDivinity p → effectsAssumption p)
    (fatherAlso : effectsAssumption father) :
    (visibleInHumanity son ∧ ¬ changedIntoCreature son) ∧ (effectsAssumption father ∧ effectsAssumption son) ∧ ¬ (∀ p, visibleInHumanity p → ¬ effectsAssumption p) := by
  have acts := common son abiding
  exact ⟨⟨createdAppearance,fun h => conversion son h abiding⟩,⟨fatherAlso,acts⟩,fun h => h son createdAppearance acts⟩

/-- I.15. A repeated mission despite a unique incarnation establishes another sense of mission. It does not license converting every arrival known to a creature into the timeless generation from the Father. SCTA pll1d15c6-d1e3477. -/
theorem the_later_inward_mission_does_not_multiply_incarnations_or_make_the_eternal_birth_itself_temporal {Time : Type}
    (nativity later : Time)
    (incarnate inward sent : Time → Prop)
    (eternalBirthOccursAt : Time → Prop)
    (unique : ∀ t, incarnate t → t = nativity)
    (apart : later ≠ nativity)
    (manifest : inward later)
    (mission : ∀ t, inward t → sent t)
    (timeless : ∀ t, ¬ eternalBirthOccursAt t) :
    (∃ t, sent t ∧ ¬ incarnate t) ∧ (sent later ∧ ¬ eternalBirthOccursAt later) ∧ ¬ (∀ t, sent t → eternalBirthOccursAt t) := by
  have another := repeated_mission_and_unique_incarnation nativity later incarnate inward sent unique apart manifest mission
  have nowSent := mission later manifest
  exact ⟨another,⟨nowSent,timeless _⟩,fun rule => timeless later (rule _ nowSent)⟩

/-- I.15. Wisdom fills the earlier prophets and angels without becoming one of them. Augustine allows messenger as a name of Christ by office while distinguishing the human rather than angelic nature assumed. SCTA pll1d15c8-d1e3482. -/
theorem a_prophet_and_an_angel_can_participate_in_wisdom_without_the_word_becoming_either_recipient {Person : Type}
    (word prophet angel : Person)
    (dwellsWith : Person → Person → Prop)
    (human angelic messenger : Person → Prop)
    (visits : dwellsWith word prophet ∧ dwellsWith word angel)
    (different : word ≠ prophet ∧ word ≠ angel)
    (assumption : human word ∧ ¬ angelic word)
    (office : messenger word) :
    (dwellsWith word prophet ∧ word ≠ prophet) ∧ (dwellsWith word angel ∧ word ≠ angel) ∧ (messenger word ∧ human word ∧ ¬ angelic word) ∧ ¬ (∀ p, messenger p → angelic p) := by
  exact ⟨⟨visits.1,different.1⟩,⟨visits.2,different.2⟩,⟨office,assumption⟩,fun rule => assumption.2 (rule word office)⟩

/-- I.15. Invisible mission in a living mind is not a sensible arrival into this world. The just may still live bodily here while being elsewhere under the respect of apprehending eternal things. SCTA pll1d15c8-d1e3515. -/
theorem wisdom_becoming_sensibly_present_in_the_world_differs_from_a_living_minds_apprehension_of_the_eternal {Person : Type}
    (saint : Person)
    (bodilyHere contemplates inwardMission sensibleMission : Person → Prop)
    (life : bodilyHere saint)
    (knowledge : contemplates saint)
    (mission : ∀ p, contemplates p → inwardMission p)
    (invisible : ∀ p, contemplates p → ¬ sensibleMission p) :
    (bodilyHere saint ∧ inwardMission saint ∧ ¬ sensibleMission saint) ∧ ¬ (∀ p, inwardMission p → sensibleMission p) ∧ ¬ (∀ p, contemplates p → ¬ bodilyHere p) := by
  exact ⟨⟨life,mission _ knowledge,invisible _ knowledge⟩,fun h => invisible _ knowledge (h _ (mission _ knowledge)),fun h => h saint knowledge life⟩

/-- I.15. Even granting the counterfactual in which the Father visibly appears through a created sign, his lack of an originating person still excludes mission from the Son or Spirit. SCTA pll1d15c9-d1e3482. -/
theorem a_hypothetical_visible_appearance_of_the_underived_father_would_still_leave_him_without_a_sender {Person : Type}
    (father son spirit : Person)
    (known fromAnother sent appears : Person → Prop)
    (sends : Person → Person → Prop)
    (knowledge : known father)
    (paternal : ¬ fromAnother father)
    (condition : ∀ p, sent p → fromAnother p)
    (appearance : appears father)
    (sender : ∀ p q, sends p q → sent q) :
    (∃ p, known p ∧ ¬ sent p) ∧ (appears father ∧ ¬ sends son father ∧ ¬ sends spirit father) ∧ ¬ (∀ p, appears p → sent p) := by
  have test := being_made_known_is_insufficient_to_call_the_father_sent father known fromAnother sent knowledge paternal condition
  have excluded : ¬ sent father := fun h => paternal (condition _ h)
  exact ⟨test,⟨appearance,fun h => excluded (sender _ _ h),fun h => excluded (sender _ _ h)⟩,fun h => excluded (h _ appearance)⟩

/-- I.15. A common nature supplies a direct counterexample to treating mission as an inequality of substance. The lack of reversal for the underived Father does not repair that inference. SCTA pll1d15c10-d1e3480. -/
theorem the_multiple_speakers_can_agree_on_who_is_sent_while_disagreeing_on_whether_mission_implies_inequality {Person Nature : Type}
    (father son spirit : Person)
    (sends : Person → Person → Prop)
    (nature : Person → Nature)
    (sources : sends father son ∧ sends father spirit)
    (common : nature father = nature son ∧ nature father = nature spirit)
    (paternal : ∀ p, ¬ sends p father) :
    ¬ (∀ p q, sends p q → nature p ≠ nature q) ∧ (¬ sends son father ∧ ¬ sends spirit father) ∧ (sends father spirit ∧ nature father = nature spirit) := by
  have answer := a_mission_can_manifest_origin_without_inferior_nature father son sends nature sources.1 common.1
  exact ⟨answer,⟨paternal _,paternal _⟩,sources.2,common.2⟩

/-- I.15. The Johannine negative is scoped to the servant form. Retaining both actual descriptions excludes projecting the negative onto the same person in every respect. SCTA pll1d15c5-d1e3491. -/
theorem the_sons_denial_of_coming_from_himself_in_the_servant_form_does_not_cancel_his_divine_agency_in_the_assumption {Respect : Type}
    (divine human : Respect)
    (effectsAssumption sentUnder : Respect → Prop)
    (active : effectsAssumption divine)
    (incarnate : sentUnder human)
    (humanLimit : ¬ effectsAssumption human) :
    divine ≠ human ∧ (∃ r, sentUnder r ∧ ¬ effectsAssumption r) ∧ ¬ (∀ r, ¬ effectsAssumption r) := by
  have distinct := the_servant_form_does_not_supply_the_divine_agency_of_the_assumption divine human effectsAssumption active humanLimit
  exact ⟨distinct,⟨human,incarnate,humanLimit⟩,fun universal => universal divine active⟩

/-- I.15. Augustine includes progressing and perfected souls in perception according to their capacity. The fruit of the prayer for Wisdom is instruction in working, not a prerequisite of previously completed perfection. SCTA pll1d15c7-d1e3489. -/
theorem the_inward_mission_can_reach_a_soul_advancing_in_wisdom_as_well_as_a_perfected_one_according_to_capacity {Soul : Type}
    (learner mature : Soul)
    (perceives sent perfected learns : Soul → Prop)
    (first : perceives learner ∧ ¬ perfected learner)
    (second : perceives mature ∧ perfected mature)
    (mission : ∀ p, perceives p → sent p)
    (teaching : learns learner) :
    (sent learner ∧ learns learner) ∧ (sent mature ∧ perfected mature) ∧ ¬ (∀ p, sent p → perfected p) ∧ learner ≠ mature := by
  exact ⟨⟨mission _ first.1,teaching⟩,⟨mission _ second.1,second.2⟩,fun h => first.2 (h _ (mission _ first.1)),fun same => first.2 (same ▸ second.2)⟩

/-- I.16. The two ways of giving the Spirit parallel the visible and inward missions of the Son. A manifest giving can reveal the inner one without every inward gift requiring a visible sign. SCTA pll1d16c1-d1e3480. -/
theorem an_outward_manifestation_can_signal_an_inward_giving_even_though_daily_inward_giving_does_not_require_a_visible_creature {Occasion : Type}
    (publicEvent ordinary : Occasion)
    (inward hasSign : Occasion → Prop)
    (pentecost : inward publicEvent ∧ hasSign publicEvent)
    (daily : inward ordinary ∧ ¬ hasSign ordinary) :
    publicEvent ≠ ordinary ∧ (∃ t, inward t ∧ hasSign t) ∧ (∃ t, inward t ∧ ¬ hasSign t) ∧ ¬ (∀ t, inward t → hasSign t) := by
  exact ⟨fun eq => daily.2 (eq ▸ pentecost.2),⟨publicEvent,pentecost⟩,⟨ordinary,daily⟩,fun h => daily.2 (h _ daily.1)⟩

/-- I.16. The Spirit is not more present in the chosen sign than in other creatures, although its particular office towards observers distinguishes it. Equal measure cannot classify the signifying function. SCTA pll1d16c1-d1e3487. -/
theorem a_creature_can_have_a_distinct_signifying_office_without_a_greater_degree_of_the_spirits_presence {Creature Measure : Type}
    (selected other : Creature)
    (presence : Creature → Measure)
    (signals : Creature → Prop)
    (equal : presence selected = presence other)
    (office : signals selected ∧ ¬ signals other) :
    selected ≠ other ∧ ¬ (∃ test : Measure → Prop, ∀ x, signals x ↔ test (presence x)) := by
  refine ⟨fun eq => office.2 (eq ▸ office.1),?_⟩
  rintro ⟨test,rule⟩
  have known := (rule selected).1 office.1
  exact office.2 ((rule other).2 (equal ▸ known))

/-- I.16. Augustine distinguishes the intended direction of the observer’s thought, from a visible temporary created appearance to the hidden eternal Spirit already present, from an assertion that the divine substance has become visible. SCTA pll1d16c1-d1e3487. -/
theorem the_temporally_visible_creature_can_direct_the_observer_to_an_eternally_present_but_invisible_spirit {Being : Type}
    (creature spirit : Being)
    (visible temporal alwaysPresent : Being → Prop)
    (pointsTo : Being → Being → Prop)
    (sign : visible creature ∧ temporal creature)
    (referent : ¬ visible spirit ∧ alwaysPresent spirit)
    (teaching : pointsTo creature spirit) :
    (∃ a b, visible a ∧ temporal a ∧ pointsTo a b ∧ ¬ visible b ∧ alwaysPresent b) ∧ creature ≠ spirit ∧ ¬ (∀ a b, visible a → pointsTo a b → visible b) := by
  exact ⟨⟨creature,spirit,sign.1,sign.2,teaching,referent⟩,fun eq => referent.1 (eq ▸ sign.1),fun all => referent.1 (all _ _ sign.1 teaching)⟩

/-- I.16. The limited concession to the maxim that a greater sends a lesser is grounded in the Son being made from a woman. It cannot be transferred to the Son as coeternal maker of all created things. SCTA pll1d16c1-d1e3514. -/
theorem the_conditional_about_a_greater_sender_applies_to_the_son_as_made_without_extending_to_the_son_through_whom_all_things_are_made {Respect : Type}
    (human divine : Respect)
    (made lowerThanFather creator equalToFather : Respect → Prop)
    (galatians : made human)
    (asMade : ∀ r, made r → lowerThanFather r)
    (word : creator divine ∧ equalToFather divine)
    (strict : ∀ r, equalToFather r → ¬ lowerThanFather r) :
    (made human ∧ lowerThanFather human) ∧ (creator divine ∧ ¬ lowerThanFather divine) ∧ human ≠ divine := by
  have lesser := asMade _ galatians
  have noLesser := strict _ word.2
  exact ⟨⟨galatians,lesser⟩,⟨word.1,noLesser⟩,fun same => noLesser (same ▸ lesser)⟩

/-- I.16. Only the personally united form belongs to the divine person as his own humanity. A created bodily sign that appears without this union does not license attributing its creaturely rank to the Spirit. SCTA pll1d16c1-d1e3542. -/
theorem sharing_a_created_appearance_gives_no_common_ground_for_lower_predication_when_only_one_form_is_personally_assumed {Form : Type}
    (dove humanity : Form)
    (appears assumed permanent transfersMeasure : Form → Prop)
    (visible : appears dove)
    (passes : ¬ permanent dove)
    (union : ∀ f, assumed f → permanent f)
    (incarnation : assumed humanity)
    (ground : ∀ f, transfersMeasure f ↔ assumed f) :
    (∃ f, appears f ∧ ¬ assumed f) ∧ (transfersMeasure humanity ∧ ¬ transfersMeasure dove) ∧ ¬ (∀ f, appears f → transfersMeasure f) := by
  have cited := visible_spirit_sign_need_not_be_assumed dove humanity appears assumed permanent visible passes union incarnation
  have excluded := fun h => passes (union dove ((ground dove).1 h))
  exact ⟨cited.1,⟨(ground _).2 incarnation,excluded⟩,fun all => excluded (all _ visible)⟩

/-- I.16. John’s use of flesh for the human being is read as the Word being a man, as distinct from the Word merely being in a man. Indwelling alone cannot provide the personal identity expressed by the incarnation. SCTA pll1d16c1-d1e3545. -/
theorem flesh_predicated_of_the_word_names_the_whole_man_and_does_not_mean_only_the_words_indwelling_in_a_wise_person {Person : Type}
    (word saint assumedMan : Person)
    (hasWord isHuman : Person → Prop)
    (participation : hasWord saint)
    (distinct : saint ≠ word)
    (incarnation : assumedMan = word)
    (whole : isHuman assumedMan) :
    isHuman word ∧ (hasWord saint ∧ saint ≠ assumedMan) ∧ ¬ (∀ p, hasWord p → p = word) := by
  have comparison := having_the_word_in_a_saint_does_not_make_the_saint_the_word_in_the_way_the_assumed_man_is_the_word word saint assumedMan hasWord participation distinct incarnation
  exact ⟨incarnation ▸ whole,comparison.1,comparison.2.2⟩

/-- I.16. Equality of the Father, Son and Spirit according to divinity permits the lower human comparison to be made with any of the three, including the Son himself, under named respects. SCTA pll1d16c2-d1e3480. -/
theorem the_son_under_his_human_measure_can_be_lower_than_each_divine_person_without_dividing_the_common_divine_measure {Person Respect : Type}
    (father son spirit : Person)
    (human : Respect)
    (asDivine : Person → Respect)
    (below : Respect → Respect → Prop)
    (one : asDivine father = asDivine son ∧ asDivine son = asDivine spirit)
    (servant : below human (asDivine son))
    (strict : ∀ n, ¬ below n n) :
    (below human (asDivine father) ∧ below human (asDivine son) ∧ below human (asDivine spirit)) ∧ human ≠ asDivine son ∧ ¬ below (asDivine son) (asDivine son) := by
  have distinguish := comparison_in_two_natures human (asDivine son) below servant strict
  exact ⟨⟨one.1.symm ▸ servant,servant,one.2 ▸ servant⟩,distinguish⟩

/-- I.16. Alypius and Augustine write to the physician Maximus, comparing the Son in the servant form with the divine persons, angels and his parents. The willing filial submission in his human life does not imply a lower divinity. SCTA pll1d16c2-d1e3519. -/
theorem the_letter_to_maximus_distinguishes_under_the_angels_from_subjection_to_human_parents_and_from_equal_divinity {Person : Type}
    (christ parent angel : Person)
    (humanlyBelow : Person → Person → Prop)
    (equalDivineToFather : Person → Prop)
    (obeys : Person → Person → Prop)
    (angels : humanlyBelow christ angel)
    (family : obeys christ parent)
    (obedience : ∀ p q, obeys p q → humanlyBelow p q)
    (divine : equalDivineToFather christ) :
    (humanlyBelow christ angel ∧ humanlyBelow christ parent) ∧ equalDivineToFather christ ∧ ¬ (∀ p q, humanlyBelow p q → ¬ equalDivineToFather p) := by
  have familyComparison := obedience _ _ family
  exact ⟨⟨angels,familyComparison⟩,divine,fun general => general _ _ familyComparison divine⟩

/-- I.16. Hilary calls the begotten Son image of the Father who is from no one. Communication of equal glory to the Son leaves his being from the Father intact and does not communicate underived paternity. SCTA pll1d16c2-d1e3579. -/
theorem the_son_who_images_the_unbegotten_father_by_birth_does_not_thereby_receive_the_fathers_underived_mode_of_origin {Person Glory : Type}
    (father son : Person)
    (glory : Person → Glory)
    (gives lower imageOf fromPerson : Person → Person → Prop)
    (gift : gives father son)
    (equality : glory son = glory father)
    (inferiority : ∀ p q, lower p q → glory p ≠ glory q)
    (likeness : imageOf son father)
    (birth : fromPerson son father)
    (underived : ∀ q, ¬ fromPerson father q) :
    (imageOf son father ∧ ¬ lower son father) ∧ (fromPerson son father ∧ ¬ fromPerson father father) ∧ ¬ (∀ p, imageOf p father → ∀ q, ¬ fromPerson p q) := by
  have even := the_fathers_authority_of_giving_the_sons_equal_glory_does_not_entail_inferiority_in_glory father son glory gives lower gift equality inferiority
  exact ⟨⟨likeness,even.1⟩,⟨birth,underived _⟩,fun all => all son likeness father birth⟩

/-- I.16. Hilary’s continuation explicitly distinguishes the glory of natural divine birth from the renewed gift of glory to Jesus according to the flesh. A temporal return in the latter respect does not give the former a temporal beginning. SCTA pll1d16c2-d1e3579. -/
theorem hilarys_restoration_of_glory_according_to_the_flesh_is_distinct_from_the_equal_glory_the_son_receives_by_nativity {Respect Time : Type}
    (divine human : Respect)
    (before after : Time)
    (glorious : Respect → Time → Prop)
    (birth : ∀ t, glorious divine t)
    (condition : ¬ glorious human before)
    (restoration : glorious human after) :
    (glorious divine before ∧ glorious divine after) ∧ (¬ glorious human before ∧ glorious human after) ∧ divine ≠ human ∧ before ≠ after := by
  exact ⟨⟨birth _,birth _⟩,⟨condition,restoration⟩,fun same => condition (same ▸ birth before),fun same => condition (same ▸ restoration)⟩

end Lombard
