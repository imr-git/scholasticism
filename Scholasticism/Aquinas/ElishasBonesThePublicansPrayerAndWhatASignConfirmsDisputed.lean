import Scholasticism.Aquinas.SignsAndWitness
import Scholasticism.Lombard.IndwellingCharityArguments
import Scholasticism.Aquinas.TheTeachingWordTheMotherInProverbsAndTheScopeOfAnOfficeDisputed

namespace Aquinas.ElishasBonesThePublicansPrayerAndWhatASignConfirmsDisputed

/-- II-II.178.1, arg. 1. The objector invokes the man restored to life on contact with Elisha’s bones in 2 Kings 13. Aquinas distinguishes a creature’s instrumental role from omnipotence as an abiding power of its own. In the bones example the principal agency is explicitly a theological reading of the event. -/
theorem an_effect_associated_with_elishas_bones_need_not_be_an_act_of_a_living_instruments_own_power
    {E : Type}
    (throughInstrument hasOwnPower divineAct : E → Prop)
    (bones : E)
    (narrative : throughInstrument bones ∧ divineAct bones)
    (relic : ¬ hasOwnPower bones) :
    divineAct bones ∧ ¬ (∀ e, throughInstrument e → hasOwnPower e) := ⟨narrative.2,fun h => relic (h _ narrative.1)⟩

/-- II-II.178.1, arg. 2. Matthew 24 and 2 Thessalonians prompt the objection from deceptive wonders. Augustine’s discussion leaves open apparent events and genuine occurrences leading observers toward error. Aquinas distinguishes a mere appearance from an occurrence within created natural powers. Each fails a different part of his account of a true miracle. -/
theorem an_apparent_wonder_and_a_real_effect_with_a_natural_cause_are_distinct_ways_to_fall_short_of_a_miracle
    {E : Type}
    (seems occurs natural miraculous : E → Prop)
    (illusion naturalWonder : E)
    (appearance : seems illusion ∧ ¬ occurs illusion)
    (pharaoh : occurs naturalWonder ∧ natural naturalWonder)
    (trueMiracle : ∀ e, miraculous e → occurs e ∧ ¬ natural e) :
    illusion ≠ naturalWonder ∧ ¬ miraculous illusion ∧ ¬ miraculous naturalWonder := ⟨fun same => appearance.2 (same ▸ pharaoh.1),fun h => appearance.2 (trueMiracle _ h).1,fun h => (trueMiracle _ h).2 pharaoh.2⟩

/-- II-II.178.1, arg. 3. The names powers, signs, wonders, and portents might suggest rival gifts. Aquinas calls an effect a power by its surpassing natural capacity and a sign by the truth it manifests. One event can bear both names on independent grounds. -/
theorem one_event_can_be_named_from_the_power_producing_it_and_from_its_purpose_as_testimony
    {E P : Type}
    (exceeds namedPower : E → Prop)
    (showsTruth namedSign : E → P → Prop)
    (event : E)
    (truth : P)
    (effect : exceeds event)
    (testimony : showsTruth event truth)
    (firstName : ∀ e, exceeds e → namedPower e)
    (secondName : ∀ e p, showsTruth e p → namedSign e p) :
    namedPower event ∧ namedSign event truth := ⟨firstName _ effect,secondName _ _ testimony⟩

/-- II-II.178.1, arg. 4. The objection subsumes healing under the general operation of powers. Aquinas argues that healing also benefits the body of the recipient. Giving a distinct name to this subclass is intelligible even when both kinds of event serve the common end of testimony. -/
theorem a_healing_can_have_a_bodily_benefit_besides_the_common_function_of_bearing_witness
    {E : Type}
    (miracle healing bodilyGood confirms : E → Prop)
    (healingCase otherSign : E)
    (recovery : healing healingCase ∧ miracle healingCase)
    (special : ∀ e, healing e → bodilyGood e)
    (commonAim : ∀ e, miracle e → confirms e)
    (contrast : miracle otherSign ∧ ¬ bodilyGood otherSign) :
    (bodilyGood healingCase ∧ confirms healingCase) ∧ (confirms otherSign ∧ ¬ healing otherSign) := ⟨⟨special _ recovery.1,commonAim _ recovery.2⟩,commonAim _ contrast.1,fun h => contrast.2 (special _ h)⟩

/-- II-II.178.1, arg. 5. First Corinthians 13 associates mountain-moving with faith, while Matthew 13 speaks of unbelief. Aquinas distinguishes what faith relies upon, what it holds, and the event which confirms that content. The proof keeps the event and the believed truth in their respective positions in a relation. No power to produce a sign is ascribed to every believer. -/
theorem the_faith_confirmed_by_a_sign_and_the_further_operation_that_confirms_it_have_distinct_roles
    {E P : Type}
    (confirms : E → P → Prop)
    (held : P → Prop)
    (observed : E → Prop)
    (sign : E)
    (doctrine : P)
    (effect : observed sign)
    (testimony : confirms sign doctrine)
    (belief : held doctrine) :
    ∃ e p, observed e ∧ confirms e p ∧ held p := ⟨sign,doctrine,effect,testimony,belief⟩

/-- II-II.178.1, s. c.. The counter quotes Paul’s list in 1 Corinthians 12. A general confirmation of teaching and a further bodily good explain how an instance can answer to both descriptions while another sign need not be a healing. -/
theorem the_pauline_listing_of_healings_and_powers_can_be_read_as_a_general_gift_and_a_distinct_special_benefit
    {E : Type}
    (miracle healing bodilyGood confirms : E → Prop)
    (healingCase otherSign : E)
    (recovery : healing healingCase ∧ miracle healingCase)
    (special : ∀ e, healing e → bodilyGood e)
    (commonAim : ∀ e, miracle e → confirms e)
    (contrast : miracle otherSign ∧ ¬ bodilyGood otherSign) :
    (bodilyGood healingCase ∧ confirms healingCase) ∧ (confirms otherSign ∧ ¬ healing otherSign) := a_healing_can_have_a_bodily_benefit_besides_the_common_function_of_bearing_witness miracle healing bodilyGood confirms healingCase otherSign recovery special commonAim contrast

/-- II-II.178.1, ad 1. The reply distinguishes divine command moving a person to an act and the principal power responsible for the effect. It cites petitions and signs without a preceding visible prayer. Elisha’s bones involve no present mental act of the dead prophet. The instrument thus supplies no proof of a permanent causal faculty in that instrument. -/
theorem the_instrument_associated_with_a_sign_does_not_thereby_possess_divine_omnipotence
    {E : Type}
    (throughInstrument hasOwnPower divineAct : E → Prop)
    (bones : E)
    (narrative : throughInstrument bones ∧ divineAct bones)
    (relic : ¬ hasOwnPower bones) :
    divineAct bones ∧ ¬ (∀ e, throughInstrument e → hasOwnPower e) := an_effect_associated_with_elishas_bones_need_not_be_an_act_of_a_living_instruments_own_power throughInstrument hasOwnPower divineAct bones narrative relic

/-- II-II.178.1, ad 2. Aquinas cites Augustine, City of God XX.19, and uses the Egyptian magicians’ frogs as his example of actual creatures. Real occurrence alone does not decide whether an event exceeds all created powers. The proof distinguishes this second issue from the first issue of occurrence. -/
theorem augustines_deceptive_signs_can_involve_either_a_misleading_appearance_or_a_real_occurrence_used_to_mislead
    {E : Type}
    (seems occurs natural miraculous : E → Prop)
    (illusion naturalWonder : E)
    (appearance : seems illusion ∧ ¬ occurs illusion)
    (pharaoh : occurs naturalWonder ∧ natural naturalWonder)
    (trueMiracle : ∀ e, miraculous e → occurs e ∧ ¬ natural e) :
    illusion ≠ naturalWonder ∧ ¬ miraculous illusion ∧ ¬ miraculous naturalWonder := an_apparent_wonder_and_a_real_effect_with_a_natural_cause_are_distinct_ways_to_fall_short_of_a_miracle seems occurs natural miraculous illusion naturalWonder appearance pharaoh trueMiracle

/-- II-II.178.1, ad 3. The reply attaches the term power to what happens and sign to what the event manifests. Portent and prodigy add the striking character with which it points beyond itself. The result exemplifies the first two names applying for their respective reasons. -/
theorem virtue_and_sign_name_the_same_event_by_an_effect_and_an_end
    {E P : Type}
    (exceeds namedPower : E → Prop)
    (showsTruth namedSign : E → P → Prop)
    (event : E)
    (truth : P)
    (effect : exceeds event)
    (testimony : showsTruth event truth)
    (firstName : ∀ e, exceeds e → namedPower e)
    (secondName : ∀ e p, showsTruth e p → namedSign e p) :
    namedPower event ∧ namedSign event truth := one_event_can_be_named_from_the_power_producing_it_and_from_its_purpose_as_testimony exceeds namedPower showsTruth namedSign event truth effect testimony firstName secondName

/-- II-II.178.1, ad 4. Aquinas says the general good of a sign concerns knowledge of God and the further good of a healing is bodily health. His explanation of the separate listing turns on what the recipient obtains, without requiring healing to lie outside the class of miracles. -/
theorem pauls_special_mention_of_healings_tracks_an_additional_good_of_the_recipient
    {E : Type}
    (miracle healing bodilyGood confirms : E → Prop)
    (healingCase otherSign : E)
    (recovery : healing healingCase ∧ miracle healingCase)
    (special : ∀ e, healing e → bodilyGood e)
    (commonAim : ∀ e, miracle e → confirms e)
    (contrast : miracle otherSign ∧ ¬ bodilyGood otherSign) :
    (bodilyGood healingCase ∧ confirms healingCase) ∧ (confirms otherSign ∧ ¬ healing otherSign) := a_healing_can_have_a_bodily_benefit_besides_the_common_function_of_bearing_witness miracle healing bodilyGood confirms healingCase otherSign recovery special commonAim contrast

/-- II-II.178.1, ad 5. The reply gives two grounds for associating a sign with faith: its end in confirmation and its source in divine omnipotence. As with communicating a teaching through speech, a further role can be served by an operation related to the object of belief. The model isolates the confirmatory role. -/
theorem a_sign_can_confirm_faith_while_faith_relies_on_the_same_divine_power_from_which_the_sign_proceeds
    {E P : Type}
    (confirms : E → P → Prop)
    (held : P → Prop)
    (observed : E → Prop)
    (sign : E)
    (doctrine : P)
    (effect : observed sign)
    (testimony : confirms sign doctrine)
    (belief : held doctrine) :
    ∃ e p, observed e ∧ confirms e p ∧ held p := the_faith_confirmed_by_a_sign_and_the_further_operation_that_confirms_it_have_distinct_roles confirms held observed sign doctrine effect testimony belief

/-- II-II.178.2, arg. 1. John 9 reports the healed man’s statement about sinners, and Proverbs 28 condemns turning from the law. Aquinas returns to his earlier treatment of petitions and cites Luke’s publican against a universal refusal. This narrows the scope of the objection while leaving room to distinguish the object of a prayer and the petitioner’s merit. -/
theorem the_publican_in_luke_excludes_a_universal_refusal_to_hear_every_petition_of_a_sinner
    {P : Type}
    (sinner heard : P → Prop)
    (publican : P)
    (confession : sinner publican)
    (mercy : heard publican) :
    ¬ (∀ p, sinner p → ¬ heard p) := Aquinas.MeritMercyAndTheOrderOfThanksgivingDisputed.the_publicans_prayer_is_the_counterinstance_augustine_offers_to_a_universal_refusal_to_hear_sinners sinner heard publican confession mercy

/-- II-II.178.2, arg. 2. James calls faith without works dead. Aquinas interprets this by reference to the believer’s own life of grace and distinguishes the efficacy of the principal agent. With charity required for the specified unitive effect, the instrumental participation of a person with faith supplies no inference to his own union. -/
theorem what_fails_to_give_its_holder_the_life_of_charity_can_still_be_used_as_an_instrument
    {P : Type}
    (hasFaith charity personallyUnited instrumental : P → Prop)
    (preacher : P)
    (gift : hasFaith preacher)
    (absence : ¬ charity preacher)
    (union : ∀ p, personallyUnited p → charity p)
    (instrument : instrumental preacher) :
    (hasFaith preacher ∧ ¬ personallyUnited preacher) ∧ instrumental preacher := ⟨Lombard.a_gift_without_charity_lacks_the_specified_unitive_effect preacher hasFaith charity personallyUnited gift absence union,instrument⟩

/-- II-II.178.2, arg. 3. Hebrews 2 calls signs divine testimonies, and the objection compares their use in recognizing saints. Aquinas asks whether this testimony concerns the truth preached or the preacher’s sanctity. A veridical sign attesting one proposition need not attest the other. -/
theorem the_truth_of_a_testimony_depends_on_which_proposition_the_sign_attests
    {E P : Type}
    (confirms : E → Prop)
    (through attestsLife : E → P → Prop)
    (event : E)
    (preacher : P)
    (doctrine : confirms event)
    (instrument : through event preacher)
    (scope : ¬ attestsLife event preacher) :
    ¬ (∀ e p, confirms e → through e p → attestsLife e p) := Aquinas.SignsAndWitness.a_sign_confirming_a_doctrine_need_not_attest_the_sanctity_of_the_speaker confirms through attestsLife event preacher doctrine instrument scope

/-- II-II.178.2, arg. 4. The objector reasons from closer union in the good and the absence of such signs in some of the good. In an account which allows a sign to attest a message, absence in a saint and its use through an imperfect minister exclude opposite implications. The existence of the latter is an additional doctrinal possibility in Aquinas’s body. -/
theorem a_saint_without_an_outward_sign_does_not_establish_that_none_can_be_given_through_a_sinner
    {P : Type}
    (livesJustly sign : P → Prop)
    (saint minister : P)
    (virtue : livesJustly saint ∧ ¬ sign saint)
    (publicUse : sign minister ∧ ¬ livesJustly minister) :
    ¬ (∀ p, livesJustly p → sign p) ∧ ¬ (∀ p, sign p → livesJustly p) := ⟨fun general => virtue.2 (general _ virtue.1),fun general => publicUse.2 (general _ publicUse.1)⟩

/-- II-II.178.2, s. c.. Aquinas invokes Paul’s supposition in 1 Corinthians 13 with Augustine’s De Trinitate XV.18.32. Lombard I.17 c.4 §2 quotes the same Augustinian passage concerning the children of the kingdom and perdition. If the holder lacks charity and saving union requires charity, retaining another gift does not establish saving union. A sign used to confirm doctrine need not attest that minister’s sanctity. -/
theorem augustines_distinction_of_charity_from_the_other_gifts_limits_what_a_mountain_moving_sign_shows_about_its_minister
    {P E : Type}
    (preacher : P)
    (signGift charity united : P → Prop)
    (confirms : E → Prop)
    (through holyTestimony : E → P → Prop)
    (event : E)
    (paul : signGift preacher)
    (lack : ¬ charity preacher)
    (augustine : ∀ p, united p → charity p)
    (instruction : confirms event)
    (mediation : through event preacher)
    (subjectOfSign : ¬ holyTestimony event preacher) :
    (signGift preacher ∧ ¬ united preacher) ∧ ¬ (∀ e p, confirms e → through e p → holyTestimony e p) := ⟨Lombard.a_gift_without_charity_lacks_the_specified_unitive_effect preacher signGift charity united paul lack augustine,the_truth_of_a_testimony_depends_on_which_proposition_the_sign_attests confirms through holyTestimony event preacher instruction mediation subjectOfSign⟩

/-- II-II.178.2, ad 1. The reply distinguishes an appeal heard from mercy and a reward owed to the petitioner. Augustine takes the healed man’s sentence as the speech of someone whose illumination is still incomplete. Luke 18 supplies the direct counterexample to the universal negative. -/
theorem augustines_reading_of_the_blind_mans_words_leaves_room_for_mercy_to_the_publican
    {P : Type}
    (sinner heard : P → Prop)
    (publican : P)
    (confession : sinner publican)
    (mercy : heard publican) :
    ¬ (∀ p, sinner p → ¬ heard p) := the_publican_in_luke_excludes_a_universal_refusal_to_hear_every_petition_of_a_sinner sinner heard publican confession mercy

/-- II-II.178.2, ad 2. The reply illustrates instrumentality by a person using a staff. Aquinas argues that faith lacking charity in its bearer can be used instrumentally by God. The separate premise about instrumental use leaves intact the limitation on its holder’s own life of grace. -/
theorem the_living_principal_agent_can_use_an_instrument_that_does_not_itself_have_the_corresponding_life
    {P : Type}
    (hasFaith charity personallyUnited instrumental : P → Prop)
    (preacher : P)
    (gift : hasFaith preacher)
    (absence : ¬ charity preacher)
    (union : ∀ p, personallyUnited p → charity p)
    (instrument : instrumental preacher) :
    (hasFaith preacher ∧ ¬ personallyUnited preacher) ∧ instrumental preacher := what_fails_to_give_its_holder_the_life_of_charity_can_still_be_used_as_an_instrument hasFaith charity personallyUnited instrumental preacher gift absence union instrument

/-- II-II.178.2, ad 3. Aquinas retains truthfulness in whatever the sign actually attests. A distinction of reference allows him to separate the name of Christ, the truth of a teaching, and the individual minister. One instance where the doctrine is confirmed and the person’s character is not attested refutes an unrestricted transfer of testimony. -/
theorem a_sign_can_commend_a_true_doctrine_or_christs_name_without_ratifying_every_claim_or_the_speakers_sanctity
    {E P : Type}
    (confirms : E → Prop)
    (through attestsLife : E → P → Prop)
    (event : E)
    (preacher : P)
    (doctrine : confirms event)
    (instrument : through event preacher)
    (scope : ¬ attestsLife event preacher) :
    ¬ (∀ e p, confirms e → through e p → attestsLife e p) := the_truth_of_a_testimony_depends_on_which_proposition_the_sign_attests confirms through attestsLife event preacher doctrine instrument scope

/-- II-II.178.2, ad 4. Aquinas cites Augustine’s concern that readers might value outward wonders above works of justice. The signs’ distribution undermines a ranking of people based solely on whether such signs accompany them. The statement formalizes the two distinct failures of implication. -/
theorem justice_can_exist_without_a_public_sign_and_a_public_sign_can_have_a_purpose_other_than_certifying_justice
    {P : Type}
    (livesJustly sign : P → Prop)
    (saint minister : P)
    (virtue : livesJustly saint ∧ ¬ sign saint)
    (publicUse : sign minister ∧ ¬ livesJustly minister) :
    ¬ (∀ p, livesJustly p → sign p) ∧ ¬ (∀ p, sign p → livesJustly p) := a_saint_without_an_outward_sign_does_not_establish_that_none_can_be_given_through_a_sinner livesJustly sign saint minister virtue publicUse

end Aquinas.ElishasBonesThePublicansPrayerAndWhatASignConfirmsDisputed
