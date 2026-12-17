import Scholasticism.Aquinas.MoralLawFulfillment
import Scholasticism.Aquinas.TheTimeOfTheGiftAndTheScopeOfTheApostolicPromise

namespace Aquinas.OneEndAndTheFulfillmentOfPreceptAndPromise

/-- I-II.107.1, arg. 1. Hebrews 11 makes faith necessary to pleasing God. The objection adds the gloss on Matthew 21 and implicitly makes the faith of each body of recipients determine its law. -/
theorem identity_of_the_faith_of_the_ancients_and_the_moderns_entails_identical_law_only_if_faith_determines_the_entire_legal_order
    {P F L : Type}
    (ancients later : P)
    (faithOf : P → F)
    (lawOf : P → L)
    (gloss : faithOf ancients = faithOf later)
    (uniqueness : ∀ p q, faithOf p = faithOf q → lawOf p = lawOf q) :
    lawOf ancients = lawOf later := uniqueness ancients later gloss

/-- I-II.107.1, ad 1. Aquinas distinguishes the single ultimate end of the theological virtues from the temporal position of the believers relative to the same accomplishment. -/
theorem a_common_object_of_faith_can_be_anticipated_in_one_profession_and_confessed_as_accomplished_in_another
    {P E : Type}
    (fathers disciples : P)
    (event : E)
    (confessed : P → E)
    (awaits : P → E → Prop)
    (objectOfFaith : confessed fathers = event ∧ confessed disciples = event)
    (positions : awaits fathers event ∧ ¬ awaits disciples event) :
    confessed fathers = confessed disciples ∧ fathers ≠ disciples := ⟨objectOfFaith.1.trans objectOfFaith.2.symm,fun h => positions.2 (h ▸ positions.1)⟩

/-- I-II.107.1, arg. 2. Leviticus 19 and Deuteronomy 6 command love, Hebrews 11 records the fathers seeking a heavenly country, and Mark 10 promises possessions in this time. The result is about exclusive historical classification. -/
theorem the_double_counterexample_from_leviticus_hebrews_and_mark_defeats_an_exclusive_assignment_of_love_and_temporal_promises
    {P : Type}
    (earlier later : P)
    (underOld underNew seeksHeaven receivesTemporal : P → Prop)
    (hebrews : underOld earlier ∧ seeksHeaven earlier)
    (mark : underNew later ∧ receivesTemporal later) :
    ¬ (∀ p, underOld p → ¬ seeksHeaven p) ∧ ¬ (∀ p, underNew p → ¬ receivesTemporal p) := ⟨fun all => all earlier hebrews.1 hebrews.2,fun all => all later mark.1 mark.2⟩

/-- I-II.107.1, ad 2. This models Aquinas’s comparison of restraint through punishment and love of justice. The old period includes persons possessing charity and the new period includes imperfect persons. The causal effects are axioms of the reading. -/
theorem the_hand_may_be_restrained_for_fear_even_while_the_will_retains_its_object_whereas_love_changes_the_ground_of_abstention
    {P : Type}
    (fearful loving : P)
    (abstains lovesJustice stillWillsFault : P → Prop)
    (restraint : abstains fearful ∧ stillWillsFault fearful)
    (charity : lovesJustice loving)
    (action : ∀ p, lovesJustice p → abstains p)
    (intention : ∀ p, lovesJustice p → ¬ stillWillsFault p) :
    (abstains fearful ∧ abstains loving) ∧ (stillWillsFault fearful ∧ ¬ stillWillsFault loving) ∧ ¬ (∀ p, abstains p → ¬ stillWillsFault p) := ⟨⟨restraint.1,action loving charity⟩,⟨restraint.2,intention loving charity⟩,fun all => all fearful restraint.1 restraint.2⟩

/-- I-II.107.1, arg. 3. Romans 3 contrasts laws of works and faith. Hebrews 11, Matthew 5 and Luke 22 supply contrary instances to an exhaustive distribution of faith and deeds. -/
theorem hebrews_praises_faith_before_the_gospel_and_luke_commands_an_action_under_the_gospel
    {P A : Type}
    (elder : P)
    (memorial : A)
    (ancient believed : P → Prop)
    (evangelical enjoined : A → Prop)
    (hebrews : ancient elder ∧ believed elder)
    (luke : evangelical memorial ∧ enjoined memorial) :
    ¬ (∀ p, ancient p → ¬ believed p) ∧ ¬ (∀ a, evangelical a → ¬ enjoined a) := ⟨fun all => all elder hebrews.1 hebrews.2,fun all => all memorial luke.1 luke.2⟩

/-- I-II.107.1, ad 3. The reproach of Christ valued above Egyptian treasure in Hebrews 11 is taken as a testimony of faith. Outward Gospel observances need not be the principal source of justification. -/
theorem mosess_choice_in_hebrews_places_him_among_those_justified_through_christ_before_the_gospels_external_institution
    {P : Type}
    (moses : P)
    (valuesReproach believesInChrist receivesGrace participates : P → Prop)
    (hebrews : valuesReproach moses)
    (reading : ∀ p, valuesReproach p → believesInChrist p)
    (mediation : ∀ p, believesInChrist p → receivesGrace p)
    (belonging : ∀ p, receivesGrace p → participates p) :
    believesInChrist moses ∧ participates moses := by
  have faith := reading moses hebrews
  exact ⟨faith,belonging moses (mediation moses faith)⟩

/-- I-II.107.1, s. c.. Hebrews 7 relates the priesthood appointed by law to a change in the law governing it. The claimed functional dependence is explicit. -/
theorem the_change_of_priesthood_in_hebrews_seven_requires_a_corresponding_change_of_law
    {L P : Type}
    (former later : L)
    (priesthood : L → P)
    (change : priesthood former ≠ priesthood later) :
    former ≠ later := fun h => change (congrArg priesthood h)

/-- I-II.107.1, co.. Romans 3 names the one God justifying the circumcised and uncircumcised. Galatians 3 and Colossians 3 supply the guardian and bond of perfection. The city’s adults and children illustrate how its disciplines differ. -/
theorem common_subjection_to_god_and_unequal_nearness_to_adult_action_allow_one_final_end_with_distinct_disciplines
    {L G M : Type}
    (oldLaw newLaw : L)
    (godward : G)
    (endOf : L → G)
    (training : L → M)
    (readyForAdultAct : M → Prop)
    (ends : endOf oldLaw = godward ∧ endOf newLaw = godward)
    (pedagogy : ¬ readyForAdultAct (training oldLaw))
    (perfection : readyForAdultAct (training newLaw)) :
    endOf oldLaw = endOf newLaw ∧ oldLaw ≠ newLaw := by
  apply Aquinas.MoralLawFulfillment.one_end_is_compatible_with_different_modes_of_formation endOf training oldLaw newLaw (ends.1.trans ends.2.symm)
  intro same
  exact pedagogy (same ▸ perfection)

/-- I-II.107.2, arg. 1. The objection counts exclusion of the old observance as evacuation, while applying the Pauline warning to the continued practice of circumcision. -/
theorem the_galatians_objection_requires_the_continuing_observance_of_every_rite_to_follow_from_its_fulfillment
    {R : Type}
    (circumcision : R)
    (fulfills continues : R → Prop)
    (warning : ¬ continues circumcision)
    (assumption : ∀ r, fulfills r → continues r) :
    ¬ fulfills circumcision := fun h => warning (assumption circumcision h)

/-- I-II.107.2, ad 1. The rule proved for the ceremonies explains the analogy of a promise. What was promised can be received even as a sign professing futurity becomes unsuitable. -/
theorem once_the_promised_gift_is_delivered_the_fulfilled_sign_can_cease_to_be_appropriate_as_a_profession_that_the_gift_is_still_future
    {R : Type}
    (figure : R)
    (professesFuture appropriate giftDelivered : R → Prop)
    (character : professesFuture figure)
    (truth : ∀ r, appropriate r → ¬ professesFuture r)
    (delivery : giftDelivered figure) :
    (giftDelivered figure ∧ ¬ appropriate figure) ∧ ¬ (∀ r, giftDelivered r → appropriate r) := by
  have unsuitable := Aquinas.MoralCeremonialObligation.a_sign_of_future_fulfillment_ceases_to_fit_once_fulfilled professesFuture appropriate figure character truth
  exact ⟨⟨delivery,unsuitable⟩,fun all => unsuitable (all figure delivery)⟩

/-- I-II.107.2, arg. 2. The objection ranges over divorce, oaths, retaliation, hatred and foods. Its incompatibility principle compares affirmative requirement and prohibition in the very same respect. -/
theorem opposed_commands_about_the_same_case_would_defeat_a_claim_that_the_later_rule_fulfills_every_earlier_requirement
    {A : Type}
    (separation : A)
    (earlierRequires laterForbids : A → Prop)
    (fulfills : Prop)
    (alleged : earlierRequires separation ∧ laterForbids separation)
    (consistent : fulfills → (∀ a, earlierRequires a → ¬ laterForbids a)) :
    ¬ fulfills := fun h => consistent h separation alleged.1 alleged.2

/-- I-II.107.2, ad 2. Augustine Against Faustus XIX.26 distinguishes an intermediate documentary step from a command or unrestricted license to dismiss. Its success is conditional and personal. -/
theorem a_required_writing_can_delay_a_contemplated_repudiation_and_leave_room_for_reconciliation_without_requiring_the_separation
    {C : Type}
    (disputed : C)
    (contemplates needsWriting opportunity reconciles completes : C → Prop)
    (intention : contemplates disputed)
    (law : ∀ c, contemplates c → needsWriting c)
    (deliberation : ∀ c, needsWriting c → opportunity c)
    (agreement : reconciles disputed)
    (persistence : ∀ c, reconciles c → ¬ completes c) :
    (needsWriting disputed ∧ opportunity disputed ∧ ¬ completes disputed) ∧ ¬ (∀ c, contemplates c → completes c) := by
  have doc := law disputed intention
  have stopped := persistence disputed agreement
  exact ⟨⟨doc,deliberation disputed doc,stopped⟩,fun all => stopped (all disputed intention)⟩

/-- I-II.107.2, arg. 3. John 9 reports an interpretation of the healing. Matthew 8 supplies the analogous charge about touching a leper. Aquinas’s reply challenges the premise that the deed is a real violation. -/
theorem an_apparent_sabbath_breach_excludes_fulfillment_only_if_the_observers_classification_is_sound
    {A : Type}
    (healing : A)
    (judgedBreach actualBreach consistentWithLaw : A → Prop)
    (accusation : judgedBreach healing)
    (soundness : ∀ a, judgedBreach a → actualBreach a)
    (rule : ∀ a, actualBreach a → ¬ consistentWithLaw a) :
    ¬ consistentWithLaw healing := rule healing (soundness healing accusation)

/-- I-II.107.2, ad 3. The healing argument rests on a premise that human health has at least the relevant claim of animal welfare. Divine continuing activity and the disciples’ necessity are other grounds stated in the reply. -/
theorem allowing_care_for_an_animal_on_the_sabbath_under_an_order_of_goods_supports_the_case_of_healing_a_person
    {A : Type}
    (animalCare healing : A)
    (allowed forbidsAllCare : A → Prop)
    (atLeastAsUrgent : A → A → Prop)
    (practice : allowed animalCare)
    (order : atLeastAsUrgent healing animalCare)
    (priority : ∀ a b, atLeastAsUrgent a b → allowed b → allowed a)
    (exclusion : ∀ a, forbidsAllCare a → ¬ allowed a) :
    allowed healing ∧ ¬ forbidsAllCare healing := by
  have care := priority healing animalCare order practice
  exact ⟨care,fun h => exclusion healing h care⟩

/-- I-II.107.2, arg. 4. The objection supposes Matthew 5 passes over the judicial and ceremonial divisions. The reply identifies a judicial sample and distinguishes the fate of ceremonies. -/
theorem the_absence_of_an_explicit_restatement_of_a_judicial_precept_would_exclude_fulfillment_only_under_an_exhaustive_restatement_criterion
    {C : Type}
    (judicial : C)
    (inLaw restated : C → Prop)
    (fulfillsAll : Prop)
    (classification : inLaw judicial)
    (silence : ¬ restated judicial)
    (criterion : fulfillsAll → (∀ c, inLaw c → restated c)) :
    ¬ fulfillsAll := fun h => silence (criterion h judicial classification)

/-- I-II.107.2, ad 4. Aquinas reads the injunction about bearing further injury as a test of the motive. The exclusion concerns pursuit from spite; pursuit from love of justice has another ground. -/
theorem the_judicial_example_of_requital_can_preserve_public_concern_for_justice_while_excluding_private_vindictiveness
    {P : Type}
    (claimant : P)
    (seeksRight readyToBear pursuesFromSpite : P → Prop)
    (justice : seeksRight claimant)
    (patience : readyToBear claimant)
    (incompatible : ∀ p, readyToBear p → ¬ pursuesFromSpite p) :
    (seeksRight claimant ∧ ¬ pursuesFromSpite claimant) ∧ ¬ (∀ p, seeksRight p → pursuesFromSpite p) := by
  have motive := incompatible claimant patience
  exact ⟨⟨justice,motive⟩,fun all => motive (all claimant justice)⟩

/-- I-II.107.2, s. c.. The stated mission is fulfillment. The following verse supplies a temporal restriction on reading the passing of a jot as an unfulfilled failure. -/
theorem the_jot_and_stroke_test_in_matthew_five_restricts_any_claim_of_passing_away_before_accomplishment
    {S : Type}
    (mark : S)
    (passed accomplished : S → Prop)
    (missionToFulfill : Prop)
    (mission : missionToFulfill)
    (matthew : ∀ s, passed s → accomplished s)
    (outstanding : ¬ accomplished mark) :
    missionToFulfill ∧ ¬ passed mark := ⟨mission,fun h => outstanding (matthew mark h)⟩

/-- I-II.107.2, co.. Romans 8 and Colossians 2 concern the effect given through Christ. The practical examples distinguish instruction about inward acts, protecting a precept and going beyond it as counsel. -/
theorem the_gift_promised_and_figured_the_protection_against_perjury_and_the_optional_counsel_supply_distinct_modes_of_fulfillment
    {A G : Type}
    (practitioner : A)
    (justice : G)
    (promises figures given : G → Prop)
    (avoids riskRemoved guarded : A → Prop)
    (counseled required : A → Prop)
    (expectation : promises justice ∧ figures justice)
    (effect : given justice)
    (abstention : avoids practitioner)
    (occasion : ∀ a, avoids a → riskRemoved a)
    (protection : ∀ a, riskRemoved a → guarded a)
    (matthew : counseled practitioner ∧ ¬ required practitioner) :
    (promises justice ∧ figures justice ∧ given justice) ∧ guarded practitioner ∧ ¬ (∀ a, counseled a → required a) := by
  have safeguarded := Aquinas.MoralLawFulfillment.a_protective_counsel_can_fulfill_an_earlier_precept avoids riskRemoved guarded practitioner abstention occasion protection
  exact ⟨⟨expectation.1,expectation.2,effect⟩,safeguarded,fun all => matthew.2 (all practitioner matthew.1)⟩

end Aquinas.OneEndAndTheFulfillmentOfPreceptAndPromise
