import Scholasticism.Aquinas.SpeechAcrossLanguages
import Scholasticism.Aquinas.TheWitnessOfPaulTheLivingBodyAndTheLimitOfAReportDisputed

namespace Aquinas.TheSpeakerTheHearerAndTheRangeOfACommunityDisputed

/-- II-II.176.1, arg. 1. The Hebrews gloss attributes different eloquence to the same speaker in two languages. Aquinas distinguishes communication sufficient for teaching from the acquired adornment of a language. Unequal polish is compatible with sufficiency in both languages independently of the disputed authorship and original language of Hebrews. -/
theorem the_speech_required_to_teach_in_every_language_does_not_require_equal_eloquence_in_every_language
    {L : Type}
    (sufficient polished : L → Prop)
    (nativeSpeech another : L)
    (mission : ∀ l, sufficient l)
    (style : polished nativeSpeech ∧ ¬ polished another) :
    sufficient another ∧ nativeSpeech ≠ another ∧ ¬ (∀ l, sufficient l → polished l) := ⟨mission _,fun h => style.2 (h ▸ style.1),fun all => style.2 (all _ (mission _))⟩

/-- II-II.176.1, arg. 2. Acts 2 can be explained by a speaker using different languages or by hearers understanding one language. The second account as stated secures outward communication only. A hearer who understands but whose answer the missionary cannot understand refutes the inference to two-way exchange. -/
theorem all_hearers_understanding_a_single_speaker_does_not_supply_the_speakers_understanding_of_their_answers
    {P : Type}
    (hearsSpeaker speakerHears : P → Prop)
    (other : P)
    (audience : ∀ p, hearsSpeaker p)
    (replyUnknown : ¬ speakerHears other) :
    (∀ p, hearsSpeaker p) ∧ ¬ (∀ p, hearsSpeaker p → speakerHears p) := ⟨audience,fun all => replyUnknown (all _ (audience _))⟩

/-- II-II.176.1, arg. 3. The objection moves from individual believers to the whole Church. Augustine’s reply distributes linguistic gifts over the members. Let each of two speakers use exactly the corresponding one of two languages. Every language is represented and no one person speaks both. -/
theorem every_language_can_be_spoken_in_a_church_whose_members_each_speak_only_their_own_language
:
    (∀ language : Bool, ∃ speaker : Bool, speaker = language) ∧
      ¬ (∃ speaker : Bool, ∀ language : Bool, speaker = language) := by
  constructor
  · exact fun language => ⟨language,rfl⟩
  · intro ⟨speaker,all⟩
    exact Bool.noConfusion ((all false).symm.trans (all true))

/-- II-II.176.1, s. c.. Acts 2 describes hearing the disciples in the hearers’ own languages. Aquinas accepts Gregory’s reading in terms of a gift to the disciples and relates it to the mission in Matthew 28. A language shared by speaker and hearer is the required witness of access for each audience. -/
theorem the_intelligible_language_received_by_each_hearer_supplies_the_witness_needed_for_the_mission
    {N L : Type}
    (understands speaks : N → L → Prop)
    (accessible : N → Prop)
    (pentecost : ∀ n, ∃ l, speaks n l ∧ understands n l)
    (access : ∀ n l, speaks n l → understands n l → accessible n) :
    ∀ n, accessible n := Aquinas.SpeechAcrossLanguages.a_universal_teaching_mission_requires_a_means_of_reaching_each_hearer understands speaks accessible pentecost access

/-- II-II.176.1, ad 1. Aquinas compares adequate knowledge for teaching to the different competence needed for rhetoric or for particular conclusions of arithmetic and geometry. The theological end fixes the relevant sufficiency. It supplies no premise of equal literary refinement across languages. -/
theorem knowing_enough_to_teach_the_faith_does_not_imply_every_acquired_refinement_of_diction
    {L : Type}
    (sufficient polished : L → Prop)
    (nativeSpeech another : L)
    (mission : ∀ l, sufficient l)
    (style : polished nativeSpeech ∧ ¬ polished another) :
    sufficient another ∧ nativeSpeech ≠ another ∧ ¬ (∀ l, sufficient l → polished l) := the_speech_required_to_teach_in_every_language_does_not_require_equal_eloquence_in_every_language sufficient polished nativeSpeech another mission style

/-- II-II.176.1, ad 2. Aquinas grants that either arrangement was divinely possible. He prefers competence in the missionaries because they could then understand what other people said in return. One-way reception is logically insufficient for that additional purpose. -/
theorem the_two_interpretations_of_pentecost_differ_in_the_location_of_the_linguistic_competence
    {P : Type}
    (hearsSpeaker speakerHears : P → Prop)
    (other : P)
    (audience : ∀ p, hearsSpeaker p)
    (replyUnknown : ¬ speakerHears other) :
    (∀ p, hearsSpeaker p) ∧ ¬ (∀ p, hearsSpeaker p → speakerHears p) := all_hearers_understanding_a_single_speaker_does_not_supply_the_speakers_understanding_of_their_answers hearsSpeaker speakerHears other audience replyUnknown

/-- II-II.176.1, ad 3. Augustine’s tractate on John 32 distinguishes the Church’s common reach from each person’s gift. Aquinas adds that Christ’s own preaching to a particular people does not establish a limit on his knowledge. The finite proof checks the community-wide quantifier. -/
theorem augustines_distributed_gift_does_not_require_an_individual_who_speaks_every_language
:
    ¬ (∃ speaker : Bool, ∀ language : Bool, speaker = language) :=
  every_language_can_be_spoken_in_a_church_whose_members_each_speak_only_their_own_language.2

/-- II-II.176.2, arg. 1. The Pentecost sequence supplies a gift newly manifest. Aquinas says the Spirit can give understanding, images, and outward speech together. Retaining an earlier gift while adding speech makes the latter distinctive of a fuller whole. Newness alone supplies no ordering of the component gifts. -/
theorem adding_outward_speech_can_complete_a_communitys_work_without_making_that_part_greater_than_illumination
    {G : Type}
    (earlier later : G → Prop)
    (prophecy tongues : G)
    (propheticGift : earlier prophecy)
    (preservation : ∀ g, earlier g → later g)
    (novelty : later tongues ∧ ¬ earlier tongues) :
    later prophecy ∧ later tongues ∧ prophecy ≠ tongues := ⟨preservation _ propheticGift,novelty.1,fun same => novelty.2 (same ▸ propheticGift)⟩

/-- II-II.176.2, arg. 2. Paul says that one speaking in a tongue speaks to God and the prophet speaks to people. Aquinas identifies the additional human beneficiary of understood prophecy. An unintelligible utterance can be directed to God and fail to instruct the particular hearer, while prophecy serves both relations. -/
theorem address_to_god_and_instruction_of_ones_neighbor_can_belong_to_the_same_prophetic_act
    {E : Type}
    (divine heard promotes : E → Prop)
    (tongue prophetic : E)
    (prayer : divine tongue ∧ ¬ heard tongue)
    (teaching : divine prophetic ∧ heard prophetic)
    (benefit : ∀ e, promotes e → heard e) :
    (divine prophetic ∧ heard prophetic) ∧ ¬ promotes tongue := ⟨teaching,fun h => prayer.2 (benefit _ h)⟩

/-- II-II.176.2, arg. 3. The objection gives an advantage to what can be used at will. Aquinas grants that a language can be retained and denies the same standing availability of prophetic illumination. Availability in a particular episode therefore supplies no measure of the objects the powers can attain. -/
theorem a_disclosure_can_be_intermittent_even_when_a_linguistic_skill_remains_available
    {T : Type}
    (inspired canSpeak : T → Prop)
    (standing : Prop)
    (first later : T)
    (revelation : inspired first)
    (withdrawal : ¬ inspired later)
    (habit : standing → ∀ t, inspired t)
    (skill : canSpeak later) :
    ((∃ t, inspired t) ∧ ¬ standing) ∧ canSpeak later := ⟨Aquinas.NatureOfProphecy.intermittent_illumination_fails_the_condition_for_a_standing_habit inspired standing first later revelation withdrawal habit,skill⟩

/-- II-II.176.2, arg. 4. The objection reads the order of gifts in 1 Corinthians 12 as an order of merit. Aquinas says interpretation treats unknown words, the content, and figurative expressions. Its placement after languages can register that coverage. Paul’s explicit comparative in 1 Corinthians 14 provides a separate premise about rank. -/
theorem listing_a_gift_after_languages_can_mark_its_application_to_languages_without_ranking_it_below_them
    {G : Type}
    (listedAfter extendsTo preferredTo : G → G → Prop)
    (interpretation tongues : G)
    (order : listedAfter interpretation tongues)
    (coverage : extendsTo interpretation tongues)
    (ranking : preferredTo interpretation tongues) :
    extendsTo interpretation tongues ∧ ¬ (∀ a b, listedAfter a b → ¬ preferredTo a b) := ⟨coverage,fun all => all _ _ order ranking⟩

/-- II-II.176.2, s. c.. Paul prefers the intelligible communication of truth for the assembly. A tongue that an audience does not understand supplies a concrete reason for the comparison: instruction of that audience needs understanding. The qualification concerning interpretation consequently matters. -/
theorem pauls_comparison_of_tongues_and_prophecy_distinguishes_instruction_from_uninterpreted_utterance
    {E : Type}
    (speaks understood edifies : E → Prop)
    (utterance : E)
    (language : speaks utterance)
    (untranslated : ¬ understood utterance)
    (reception : ∀ e, edifies e → understood e) :
    ¬ (∀ e, speaks e → edifies e) := Aquinas.SpeechAcrossLanguages.an_uninterpreted_utterance_can_fail_to_edify_its_hearer speaks understood edifies utterance language untranslated reception

/-- II-II.176.2, ad 1. The reply quotes Paul’s enumeration of a psalm, a teaching, a tongue, and a revelation. The addition of a tongue to the gifts possessed by the assembly makes the collection more complete while retaining the older prophetic gift. -/
theorem the_new_testament_list_includes_prophetic_disclosure_along_with_the_new_outward_signs_of_language
    {G : Type}
    (earlier later : G → Prop)
    (prophecy tongues : G)
    (propheticGift : earlier prophecy)
    (preservation : ∀ g, earlier g → later g)
    (novelty : later tongues ∧ ¬ earlier tongues) :
    later prophecy ∧ later tongues ∧ prophecy ≠ tongues := adding_outward_speech_can_complete_a_communitys_work_without_making_that_part_greater_than_illumination earlier later prophecy tongues propheticGift preservation novelty

/-- II-II.176.2, ad 2. Aquinas reads Paul’s exclusion of human hearers in terms of intelligibility and use to this assembly. The prophet’s address to others can serve God as well. It is therefore mistaken to treat the two directions as exclusive. -/
theorem the_direction_of_the_mind_to_god_can_coexist_with_the_edification_of_a_neighbor_who_understands
    {E : Type}
    (divine heard promotes : E → Prop)
    (tongue prophetic : E)
    (prayer : divine tongue ∧ ¬ heard tongue)
    (teaching : divine prophetic ∧ heard prophetic)
    (benefit : ∀ e, promotes e → heard e) :
    (divine prophetic ∧ heard prophetic) ∧ ¬ promotes tongue := address_to_god_and_instruction_of_ones_neighbor_can_belong_to_the_same_prophetic_act divine heard promotes tongue prophetic prayer teaching benefit

/-- II-II.176.2, ad 3. The reply invokes the difference between knowing human words and receiving disclosure of supernatural matters. The proof retains the experiential contrast between standing command of a language and the passing character of a revelation. The rank by object requires Aquinas’s additional premise about the objects themselves. -/
theorem limited_linguistic_knowledge_can_be_habitual_while_revelation_of_a_wider_subject_remains_occasional
    {T : Type}
    (inspired canSpeak : T → Prop)
    (standing : Prop)
    (first later : T)
    (revelation : inspired first)
    (withdrawal : ¬ inspired later)
    (habit : standing → ∀ t, inspired t)
    (skill : canSpeak later) :
    ((∃ t, inspired t) ∧ ¬ standing) ∧ canSpeak later := a_disclosure_can_be_intermittent_even_when_a_linguistic_skill_remains_available inspired canSpeak standing first later revelation withdrawal habit skill

/-- II-II.176.2, ad 4. Daniel 5 is Aquinas’s example of explaining what is obscure. Interpretation can be counted after diverse languages because those languages are among its subjects. Its power to communicate meaning supplies a separate comparison with mere production of signs. -/
theorem an_interpretation_can_explain_a_difficult_matter_an_unfamiliar_word_or_a_figure
    {G : Type}
    (listedAfter extendsTo preferredTo : G → G → Prop)
    (interpretation tongues : G)
    (order : listedAfter interpretation tongues)
    (coverage : extendsTo interpretation tongues)
    (ranking : preferredTo interpretation tongues) :
    extendsTo interpretation tongues ∧ ¬ (∀ a b, listedAfter a b → ¬ preferredTo a b) := listing_a_gift_after_languages_can_mark_its_application_to_languages_without_ranking_it_below_them listedAfter extendsTo preferredTo interpretation tongues order coverage ranking

end Aquinas.TheSpeakerTheHearerAndTheRangeOfACommunityDisputed
