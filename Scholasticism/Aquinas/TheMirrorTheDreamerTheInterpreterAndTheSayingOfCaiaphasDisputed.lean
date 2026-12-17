import Scholasticism.Aquinas.ModesOfPropheticKnowledge
import Scholasticism.Lombard.ConversionAndPenance
import Scholasticism.Aquinas.TheProphetsOfficeTheSourceOfTruthAndTheSpeechOfBalaamDisputed

namespace Aquinas.TheMirrorTheDreamerTheInterpreterAndTheSayingOfCaiaphasDisputed

/-- II-II.173.1, arg. 1. The gloss on Isaiah 38 describes prophets as reading the book of divine foreknowledge. The objection equates reading in that book with looking upon God. Aquinas reads the book as truth reflected into the receiver. A likeness can give knowledge in the absence of vision of the source. -/
theorem reading_in_the_book_of_foreknowledge_need_not_be_direct_vision_of_the_essence
    {P : Type}
    (receivesLikeness knowsByImage seesEssence : P → Prop)
    (prophet : P)
    (reflection : receivesLikeness prophet)
    (knowledge : ∀ p, receivesLikeness p → knowsByImage p)
    (distance : ¬ seesEssence prophet) :
    ∃ p, knowsByImage p ∧ ¬ seesEssence p := Aquinas.ModesOfPropheticKnowledge.a_representation_of_divine_knowledge_is_distinct_from_vision_of_the_divine_essence receivesLikeness knowsByImage seesEssence prophet reflection knowledge distance

/-- II-II.173.1, arg. 2. Augustine speaks in De Trinitate IX.7.12 of seeing the form according to which we are and act. Aquinas reads that sentence through the likeness of first truth shining in the human mind. An image by which the mind recognizes itself does not supply the additional relation of seeing the divine exemplar directly. -/
theorem a_mind_can_recognize_a_truth_about_itself_by_a_received_likeness_without_seeing_its_exemplar_in_itself
    {P : Type}
    (receives knowsSelf seesExemplar : P → Prop)
    (mind : P)
    (light : receives mind)
    (disclosure : ∀ p, receives p → knowsSelf p)
    (mediated : ¬ seesExemplar mind) :
    ∃ p, knowsSelf p ∧ ¬ seesExemplar p := reading_in_the_book_of_foreknowledge_need_not_be_direct_vision_of_the_essence receives knowsSelf seesExemplar mind light disclosure mediated

/-- II-II.173.1, arg. 3. The objector places the immoveable certainty of a future contingent in God alone and infers that the prophet sees God. A prophet can receive a truthful likeness concerning one event and remain ignorant of a further truth known by the same source. This limits what follows from the certainty granted. -/
theorem truth_of_a_message_about_a_contingent_event_need_not_include_the_vision_of_the_source_from_which_it_comes
    {C : Type}
    (knownByGod disclosed received : C → Prop)
    (future other : C)
    (particular : disclosed future)
    (limit : ¬ disclosed other)
    (scope : knownByGod other)
    (teaching : ∀ c, received c ↔ disclosed c) :
    received future ∧ ¬ (∀ c, knownByGod c → received c) := Aquinas.NatureOfProphecy.receiving_one_disclosure_does_not_give_all_the_contents_of_its_source knownByGod disclosed received future other particular limit scope teaching

/-- II-II.173.1, s. c.. Paul uttersWord prophecy will pass. Aquinas treats vision of the divine essence as the continuing perfection of heaven. If one mode remains when the other has ceased, the two cannot express the same state on every occasion. -/
theorem the_passing_of_prophecy_in_first_corinthians_and_the_endurance_of_beatific_vision_distinguish_their_modes
    {T : Type}
    (prophecy seesEssence : T → Prop)
    (fulfillment : T)
    (paul : ¬ prophecy fulfillment)
    (beatitude : seesEssence fulfillment) :
    ¬ (∀ t, prophecy t ↔ seesEssence t) := fun h => paul ((h _).2 beatitude)

/-- II-II.173.1, ad 1. The reply construes the book metaphor by the truth which reaches the prophet’s mind from divine knowledge. This is exactly the distinction between receiving a likeness and seeing the source that the objection requires. -/
theorem the_truth_reflected_from_the_book_of_foreknowledge_gives_a_mediated_reading_of_the_gloss
    {P : Type}
    (reflects knowsByImage seesEssence : P → Prop)
    (reader : P)
    (reflection : reflects reader)
    (knowledge : ∀ p, reflects p → knowsByImage p)
    (distance : ¬ seesEssence reader) :
    ∃ p, knowsByImage p ∧ ¬ seesEssence p := reading_in_the_book_of_foreknowledge_need_not_be_direct_vision_of_the_essence reflects knowsByImage seesEssence reader reflection knowledge distance

/-- II-II.173.1, ad 2. The reply takes Augustine’s account of intellectual vision to express the mind’s dependence on first truth for its self-knowledge. It does not extend that self-knowledge to immediate vision of the essence. The conclusion is conditional on Aquinas’s interpretation of the likeness. -/
theorem the_minds_knowledge_of_itself_can_be_an_effect_of_a_likeness_of_the_first_truth
    {P : Type}
    (receives knowsSelf seesExemplar : P → Prop)
    (mind : P)
    (light : receives mind)
    (reflection : ∀ p, receives p → knowsSelf p)
    (distance : ¬ seesExemplar mind) :
    ∃ p, knowsSelf p ∧ ¬ seesExemplar p := a_mind_can_recognize_a_truth_about_itself_by_a_received_likeness_without_seeing_its_exemplar_in_itself receives knowsSelf seesExemplar mind light reflection distance

/-- II-II.173.1, ad 3. Aquinas argues from the immoveable truth of the future in God to God’s capacity to impress corresponding knowledge. The proposition transferred can be true while the recipient’s mode of access differs from that of its source. -/
theorem a_likeness_can_preserve_the_truth_of_what_is_communicated_without_giving_direct_vision_of_the_teacher
    {C P : Type}
    (communicates : P → C → Prop)
    (trueOf : C → Prop)
    (seesEssence : P → Prop)
    (prophet : P)
    (event : C)
    (disclosed : communicates prophet event)
    (veracity : ∀ p c, communicates p c → trueOf c)
    (mediated : ¬ seesEssence prophet) :
    (∃ c, communicates prophet c ∧ trueOf c) ∧ ¬ seesEssence prophet := ⟨⟨event,disclosed,veracity _ _ disclosed⟩,mediated⟩

/-- II-II.173.2, arg. 1. Jerome traces Amos’s figure to his pastoral life. The objector assumes that any divinely given form renders earlier experience idle. The two can coexist when familiar contents are rearranged to express a further meaning, and the article separately admits wholly new impressions. -/
theorem the_presence_of_experienced_images_in_one_message_cannot_rule_out_another_received_form
    {F : Type}
    (familiar rearranged whollyNew : F → Prop)
    (figure further : F)
    (amos : familiar figure ∧ rearranged figure)
    (novel : whollyNew further)
    (disjoint : ∀ f, whollyNew f → ¬ familiar f) :
    (∃ f, familiar f ∧ rearranged f) ∧ figure ≠ further := ⟨⟨figure,amos⟩,fun h => disjoint _ novel (h ▸ amos.1)⟩

/-- II-II.173.2, arg. 2. Augustine makes understanding principal and Daniel 10 requires intelligence in vision. The objector concludes that representation plays no role. Pharaoh’s receiving the representation and Joseph’s interpreting it separate the cognitive functions without eliminating either. -/
theorem augustines_priority_of_understanding_distinguishes_receiving_pharaohs_dream_from_josephs_judgment
    {P I : Type}
    (saw interprets : P → I → Prop)
    (newImage : P → Prop)
    (pharaoh joseph : P)
    (dream : I)
    (narrative : saw pharaoh dream)
    (interpretation : interprets joseph dream)
    (distinctGift : ¬ newImage joseph) :
    saw pharaoh dream ∧ ¬ (∀ p, interprets p dream → newImage p) := Aquinas.ModesOfPropheticKnowledge.prophetic_judgment_can_interpret_an_image_received_by_another_person saw interprets newImage pharaoh joseph dream narrative interpretation distinctGift

/-- II-II.173.2, arg. 3. Aquinas compares ordering phantasms to arranging letters. Mere possession of the same elements does not determine the content of a sequence. Reversing two distinct signs gives a distinct expression even though both individual signs remain available. -/
theorem an_ability_to_form_individual_images_does_not_provide_every_significant_ordering_of_them
    {Sign : Type} (a b : Sign) (different : a ≠ b) :
    (∀ s, (s = a ∨ s = b) ↔ (s = b ∨ s = a)) ∧
    ([a,b] : List Sign) ≠ [b,a] := by
  constructor
  · intro s
    exact Or.comm
  · intro same
    exact different (List.cons.inj same).1

/-- II-II.173.2, s. c.. Hosea 12 speaks of multiplying visions through the prophets. Aquinas distinguishes the common light by which a judgment is made from the varied forms presented to different recipients. Diversity of representational matter need not indicate a different source of illumination. -/
theorem hoseas_variety_of_similitudes_is_compatible_with_one_prophetic_light
    {C K L : Type}
    (form : C → K)
    (light : C → L)
    (first second : C)
    (source : L)
    (diversity : form first ≠ form second)
    (common : light first = source ∧ light second = source) :
    form first ≠ form second ∧ light first = light second := Aquinas.TheSeerTheWitnessOfSirachAndThePassingIlluminationDisputed.different_objects_of_disclosure_do_not_necessarily_have_different_sources_of_illumination form light first second source diversity common

/-- II-II.173.2, ad 1. Aquinas restricts Jerome’s contribution to the case where forms are drawn from previous sense experience and freshly ordered. Wholly new images constitute a distinct case of reception. The proof keeps a witness for each source of the forms. -/
theorem past_experience_contributes_when_a_familiar_image_is_arranged_to_express_a_revealed_truth
    {F : Type}
    (familiar arranged whollyNew : F → Prop)
    (learned infused : F)
    (experience : familiar learned ∧ arranged learned)
    (gift : whollyNew infused)
    (novelty : ∀ f, whollyNew f → ¬ familiar f) :
    (∃ f, familiar f ∧ arranged f) ∧ learned ≠ infused := the_presence_of_experienced_images_in_one_message_cannot_rule_out_another_received_form familiar arranged whollyNew learned infused experience gift novelty

/-- II-II.173.2, ad 2. The reply differentiates an individual bodily likeness from an intelligible likeness. An intelligible form can be impressed directly or received with aid in judging familiar phantasms. The distinction blocks the inference that freedom from bodily likeness entails freedom from every form. -/
theorem an_intelligible_likeness_can_mediate_intellectual_judgment_without_being_a_corporeal_image
    {F : Type}
    (intelligible bodily mediates : F → Prop)
    (form : F)
    (intellect : intelligible form ∧ ¬ bodily form)
    (reception : mediates form) :
    (∃ f, mediates f ∧ intelligible f) ∧ ¬ (∀ f, mediates f → bodily f) := ⟨⟨form,reception,intellect.1⟩,fun h => intellect.2 (h _ reception)⟩

/-- II-II.173.2, ad 3. Aquinas grants a natural power to form images considered individually. Their union in a proposition directed to a higher truth requires further ordering. The two-letter example isolates the contribution of the order without claiming that a changed order alone reveals a truth. -/
theorem ordering_images_to_signify_a_truth_exceeding_the_intellect_is_a_further_act_than_having_the_images
    {Sign : Type} (a b : Sign) (different : a ≠ b) :
    ([a,b] : List Sign) ≠ [b,a] ∧ (∀ s, (s = a ∨ s = b) ↔ (s = b ∨ s = a)) := by
  have arrangement := an_ability_to_form_individual_images_does_not_provide_every_significant_ordering_of_them a b different
  exact ⟨arrangement.2,arrangement.1⟩

/-- II-II.173.3, arg. 1. The objection treats things appearing as if seen or heard as the exhaustive mode of prophecy. The appearing bush in Exodus or the visible writing in Daniel gives the article a case of a sensible sign genuinely present to the recipient. This defeats a universal need for withdrawal from external sense. -/
theorem numbers_twelves_dream_or_vision_does_not_exhaust_the_ways_a_revelation_can_use_the_senses
    {E : Type}
    (externalSign sensed revelation : E → Prop)
    (vision : E)
    (sign : externalSign vision)
    (matter : revelation vision)
    (senses : ∀ e, externalSign e → sensed e) :
    ¬ (∀ e, revelation e → ¬ sensed e) := Aquinas.ModesOfPropheticKnowledge.revelation_through_a_visible_sign_is_compatible_with_using_the_senses externalSign sensed revelation vision sign matter senses

/-- II-II.173.3, arg. 2. Aquinas grants the objector’s case of a listener so intent on hearing that he misses a sight. Intellectual judgment directed to a visible subject can itself employ sight. The object of attention changes whether the other operation competes with it. -/
theorem intense_attention_to_one_sense_can_divert_another_without_every_intense_intellectual_judgment_excluding_sense
    {E : Type}
    (intense sensesActive : E → Prop)
    (listening judging : E)
    (first : intense listening ∧ ¬ sensesActive listening)
    (second : intense judging ∧ sensesActive judging) :
    (∃ e, intense e ∧ ¬ sensesActive e) ∧ ¬ (∀ e, intense e → ¬ sensesActive e) := ⟨⟨listening,first⟩,fun h => h _ second.1 second.2⟩

/-- II-II.173.3, arg. 3. The objection treats turning toward the higher source and judging sensible things as opposite directions. Aquinas relates one to the cause of the judgment and the other to its matter. A judgment concerning something seen can be made under an illumination received from above. -/
theorem reception_from_a_higher_source_and_attention_to_a_sensible_object_can_belong_to_one_judgment
    {E : Type}
    (higherSource sensibleMatter : E → Prop)
    (judgmentAct : E)
    (inspiration : higherSource judgmentAct)
    (subject : sensibleMatter judgmentAct) :
    ¬ (∀ e, higherSource e → ¬ sensibleMatter e) := fun h => h _ inspiration subject

/-- II-II.173.3, s. c.. The contrary reads First Corinthians 14 as requiring self-possession. Article 2 of the previous question shows that a prophet need not be able to call up illumination at will. Control over communicating a vision received can be present while this latter ability is absent. -/
theorem pauls_statement_that_prophetic_spirits_are_subject_to_prophets_first_concerns_control_over_speaking
    {P : Type}
    (controlsSpeech controlsReceipt : P → Prop)
    (prophet : P)
    (paul : controlsSpeech prophet)
    (interval : ¬ controlsReceipt prophet) :
    ¬ (∀ p, controlsSpeech p → controlsReceipt p) := fun h => interval (h _ paul)

/-- II-II.173.3, ad 1. Aquinas confines the text from Numbers to an impression or arrangement of imaginative forms. The distinction between sleeping and waking in that class leaves another mode of revelation through an actual visible sign in which the senses function. -/
theorem a_dream_and_a_waking_imaginative_vision_share_an_image_without_exhausting_every_case_of_revelation
    {E : Type}
    (externalSign sensed revelation : E → Prop)
    (appearance : E)
    (sign : externalSign appearance)
    (given : revelation appearance)
    (useOfSense : ∀ e, externalSign e → sensed e) :
    ¬ (∀ e, revelation e → ¬ sensed e) := numbers_twelves_dream_or_vision_does_not_exhaust_the_ways_a_revelation_can_use_the_senses externalSign sensed revelation appearance sign given useOfSense

/-- II-II.173.3, ad 2. The reply restricts the competition in the objection to intense absorption in something absent from sense. It contrasts judgment about the sensible objects actually before a person. The first relation does not establish a universal failure of sense during attention. -/
theorem judgment_about_sensibles_changes_the_relation_between_attention_and_external_sense
    {E : Type}
    (intense sensesActive : E → Prop)
    (absent visible : E)
    (absorbed : intense absent ∧ ¬ sensesActive absent)
    (judgmentAct : intense visible ∧ sensesActive visible) :
    (∃ e, intense e ∧ ¬ sensesActive e) ∧ ¬ (∀ e, intense e → ¬ sensesActive e) := intense_attention_to_one_sense_can_divert_another_without_every_intense_intellectual_judgment_excluding_sense intense sensesActive absent visible absorbed judgmentAct

/-- II-II.173.3, ad 3. The reply assigns the mind’s motion to a higher influence and allows this very motion to be a direction toward judgment of sensibles. There is therefore no incompatibility in the two relations which the third objection calls opposed. -/
theorem a_higher_influence_can_direct_the_mind_toward_judgment_about_the_visible_thing_before_it
    {E : Type}
    (higherSource sensibleMatter : E → Prop)
    (judgmentAct : E)
    (inspiration : higherSource judgmentAct)
    (subject : sensibleMatter judgmentAct) :
    ¬ (∀ e, higherSource e → ¬ sensibleMatter e) := reception_from_a_higher_source_and_attention_to_a_sensible_object_can_belong_to_one_judgment higherSource sensibleMatter judgmentAct inspiration subject

/-- II-II.173.3, ad 4. The fourth reply answers the contrary. Aquinas relates the Apostle’s language of subjection to intelligible and responsible utterance. Receiving the revelation has the reverse order of dependence: the gift moves the recipient. A speaker can govern when to speak and still lack control over when a revelation arrives. -/
theorem voluntary_announcement_and_dependence_on_a_gift_at_reception_are_consistent_in_pauls_account
    {P : Type}
    (governsSpeech governsReception : P → Prop)
    (prophet : P)
    (utterance : governsSpeech prophet)
    (gift : ¬ governsReception prophet) :
    ¬ (∀ p, governsSpeech p → governsReception p) := pauls_statement_that_prophetic_spirits_are_subject_to_prophets_first_concerns_control_over_speaking governsSpeech governsReception prophet utterance gift

/-- II-II.173.4, arg. 1. The objection cites Augustine on the need for understanding in one who receives signs. Aquinas grants this for prophecy in its complete sense and distinguishes a prophetic prompting to speak. In the latter sense the speaker may fail to grasp a further intended meaning. -/
theorem augustines_requirement_of_intellectual_judgment_concerns_full_prophecy_in_its_recipient
    {P S : Type}
    (utters grasps : P → S → Prop)
    (intended : S → Prop)
    (speaker : P)
    (saying : S)
    (word : utters speaker saying)
    (greaterMeaning : intended saying)
    (lack : ¬ grasps speaker saying) :
    ¬ (∀ s, utters speaker s → intended s → grasps speaker s) := Aquinas.ModesOfPropheticKnowledge.uttering_a_significant_sentence_can_exceed_the_speakers_understanding utters grasps intended speaker saying word greaterMeaning lack

/-- II-II.173.4, arg. 2. The objector compares knowledge under natural and prophetic light, then applies the comparison to utterance. Aquinas distinguishes the movement to apprehend from the movement to speak. An utterance without understanding is sufficient to refute the transfer between those acts. -/
theorem the_certitude_of_knowing_under_a_light_does_not_show_that_every_utterance_is_an_act_of_such_knowledge
    {P S : Type}
    (utters understands : P → S → Prop)
    (intended : S → Prop)
    (speaker : P)
    (saying : S)
    (speech : utters speaker saying)
    (meaning : intended saying)
    (incomplete : ¬ understands speaker saying) :
    ¬ (∀ s, utters speaker s → intended s → understands speaker s) := augustines_requirement_of_intellectual_judgment_concerns_full_prophecy_in_its_recipient utters understands intended speaker saying speech meaning incomplete

/-- II-II.173.4, arg. 3. Second Peter compares prophetic speech to a lamp. If a principal agent can illuminate a hearer through an utterance, the hearer can discern a meaning which the instrumental speaker has not grasped. The extra premise that every instrument must itself possess what the principal agent gives needs justification. -/
theorem peters_lamp_compares_the_word_to_light_for_hearers_without_assigning_the_words_entire_significance_to_its_speaker
    {P C : Type}
    (grasps : P → C → Prop)
    (speaker hearer : P)
    (meaning : C)
    (received : grasps hearer meaning)
    (unrecognized : ¬ grasps speaker meaning) :
    speaker ≠ hearer ∧ ¬ (∀ p, grasps hearer meaning → grasps p meaning) := ⟨fun h => unrecognized (h ▸ received),fun h => unrecognized (h _ received)⟩

/-- II-II.173.4, s. c.. John 11 identifies Caiaphas as high priest when he spoke, then gives another significance to the saying. Lombard IV.19 c.2 uses the same verse to differentiate office from merit. Aquinas adds the distinct premise that the speaker did not grasp the evangelist’s fuller sense. The result concerns the two separate inferences from one utterance. -/
theorem caiaphass_office_and_utterance_do_not_guarantee_either_his_merit_or_his_grasp_of_johns_further_interpretation
    {P S : Type}
    (caiaphas : P)
    (highPriest prophesies goodLife : P → Prop)
    (uttersWord understands : P → S → Prop)
    (intended : S → Prop)
    (saying : S)
    (office : highPriest caiaphas)
    (utterance : prophesies caiaphas)
    (life : ¬ goodLife caiaphas)
    (word : uttersWord caiaphas saying)
    (meaning : intended saying)
    (limits : ¬ understands caiaphas saying) :
    ¬ (∀ p, highPriest p → prophesies p → goodLife p) ∧ ¬ (∀ s, uttersWord caiaphas s → intended s → understands caiaphas s) := ⟨Lombard.caiaphas_refutes_inference_from_gift_to_merit caiaphas prophesies goodLife highPriest office utterance life,Aquinas.ModesOfPropheticKnowledge.uttering_a_significant_sentence_can_exceed_the_speakers_understanding uttersWord understands intended caiaphas saying word meaning limits⟩

/-- II-II.173.4, ad arg.. The single reply restricts the objections to prophets perfectly illumined in the relevant respect. The body adds that even true prophets need not know everything intended through their words, acts or visions. Particular understanding and exhaustive knowledge of divine intentions therefore need different premises. -/
theorem a_prophet_who_understands_the_primary_meaning_can_still_lack_knowledge_of_a_further_intended_meaning
    {C : Type}
    (grasped intended : C → Prop)
    (primary further : C)
    (perfectionInRespect : grasped primary ∧ intended primary)
    (extra : intended further ∧ ¬ grasped further) :
    grasped primary ∧ primary ≠ further ∧ ¬ (∀ c, intended c → grasped c) := ⟨perfectionInRespect.1,fun h => extra.2 (h ▸ perfectionInRespect.1),fun h => extra.2 (h _ extra.1)⟩

end Aquinas.TheMirrorTheDreamerTheInterpreterAndTheSayingOfCaiaphasDisputed
