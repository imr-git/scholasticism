import Scholasticism.Aquinas.PetitionJurisdictionAndTheAddresseeDisputed
import Scholasticism.Aquinas.PraiseAndSong

namespace Aquinas.TheBeneficiariesOfPraiseAndTheEndOfSongDisputed

/-- II-II.91.1, arg. 1. The objection invokes Aristotle’s Ethics and Sirach 43. It would exclude all praise only by identifying praise owed for a benefit with praise adequate to the whole excellence of its subject. -/
theorem exceeding_every_adequate_form_of_praise_does_not_exclude_every_fitting_praise_for_a_benefit
    {A : Type}
    (adequateToDivineExcellence fittingForBenefit : A → Prop)
    (thanksgiving : A)
    (inadequacy : ¬ adequateToDivineExcellence thanksgiving)
    (acknowledgment : fittingForBenefit thanksgiving) :
    ¬ (∀ a, fittingForBenefit a → adequateToDivineExcellence a) := fun h => inadequacy (h thanksgiving acknowledgment)

/-- II-II.91.1, arg. 2. The objection cites Matthew 15 quoting Isaiah. Praise present on the lips and absent from the heart refutes any guarantee that audible praise alone supplies inward worship. -/
theorem the_prophetic_rebuke_of_lip_service_exhibits_a_failure_of_the_heart_in_a_particular_instance
    {A : Type}
    (onLips fromHeart : A → Prop)
    (reproved : A)
    (matthew : onLips reproved)
    (isaiah : ¬ fromHeart reproved) :
    ¬ (∀ a, onLips a → fromHeart a) := fun h => isaiah (h reproved matthew)

/-- II-II.91.1, arg. 3. The objector adduces Proverbs about people tested by praise. Divine immutability rules out improvement in God, while the broader conclusion presupposes that useful praise could have no other beneficiary. -/
theorem an_argument_about_improving_the_praised_person_reaches_god_only_if_that_is_the_sole_end_of_praise
    {A : Type}
    (improvesGod usefulPraise : A → Prop)
    (praise : A)
    (perfection : ¬ improvesGod praise)
    (assumedExclusiveEnd : ∀ a, usefulPraise a → improvesGod a) :
    ¬ usefulPraise praise := fun h => perfection (assumedExclusiveEnd praise h)

/-- II-II.91.1, s. c.. The contrary adduces the psalmist praising with exultant lips. Its force against a universal exclusion depends on the conjunction of vocal expression and praise in this one act. -/
theorem the_psalms_speaker_explicitly_gives_vocal_expression_to_praise
    {A : Type}
    (vocal praisesGod : A → Prop)
    (exultation : A)
    (lips : vocal exultation)
    (psalm : praisesGod exultation) :
    ¬ (∀ a, praisesGod a → ¬ vocal a) := fun h => h exultation psalm lips

/-- II-II.91.1, ad 1. Aquinas distinguishes divine essence from effects that benefit creatures and invokes Isaiah 63 on remembering mercies. Praise for an effect requires no supposition of exhaustive understanding of its cause. -/
theorem praise_for_divine_effects_and_inability_to_comprehend_the_divine_essence_can_hold_together
    {G : Type}
    (divineEffect beneficial commemorated : G → Prop)
    (mercy : G)
    (comprehendsEssence : Prop)
    (gift : divineEffect mercy)
    (benefit : beneficial mercy)
    (isaiah : ∀ g, divineEffect g → beneficial g → commemorated g)
    (incomprehensibility : ¬ comprehendsEssence) :
    (∃ g, divineEffect g ∧ commemorated g) ∧ ¬ comprehendsEssence := ⟨⟨mercy, gift, isaiah mercy gift benefit⟩, incomprehensibility⟩

/-- II-II.91.1, ad 2. Aquinas distinguishes lip service from spoken praise that moves a listener. The earlier argument about vocal prayer applies to attention to a work already known to God. -/
theorem the_voice_in_praise_can_direct_human_attention_to_what_divine_knowledge_already_contains
    {P G : Type}
    (directsAttention knowsAlready : P → G → Prop)
    (listener god : P)
    (work : G)
    (hearing : directsAttention listener work)
    (divineKnowledge : knowsAlready god work) :
    ∃ g, directsAttention listener g ∧ knowsAlready god g := Aquinas.VoicesAttentionAndTheDurationOfDesireDisputed.an_audible_petition_can_direct_the_listeners_attention_to_what_is_already_known_to_god directsAttention knowsAlready listener god work hearing divineKnowledge

/-- II-II.91.1, ad 3. Aquinas directs the reader to the benefit accruing to worshippers. The earlier demonstration offers an instance in which hearing arouses reverence while God receives no new information. -/
theorem the_listener_can_benefit_from_praise_that_communicates_no_new_information_to_god
    {A : Type}
    (heard stirsReverence informsGod : A → Prop)
    (praise : A)
    (audible : heard praise)
    (effect : ∀ a, heard a → stirsReverence a)
    (known : ¬ informsGod praise) :
    ∃ a, stirsReverence a ∧ ¬ informsGod a := Aquinas.PraiseAndSong.spoken_praise_can_move_a_hearer_without_informing_god heard stirsReverence informsGod praise audible effect known

/-- II-II.91.2, arg. 1. The objection cites Colossians 3 on spiritual songs. Its restriction to song sung only inwardly requires incompatibility between vocal performance and spiritual character. -/
theorem the_exclusion_of_audible_song_requires_the_term_spiritual_in_colossians_to_exclude_it
    {S : Type}
    (spiritual sungAloud fitting : S → Prop)
    (restriction : ∀ s, fitting s → spiritual s)
    (assumedOpposition : ∀ s, spiritual s → ¬ sungAloud s) :
    ¬ (∃ s, fitting s ∧ sungAloud s) := fun ⟨s, h, voice⟩ => assumedOpposition s (restriction s h) voice

/-- II-II.91.2, arg. 2. The objector reads Jerome’s comments on Ephesians 5 about theatrical performance in church. To extend that censure to singing as such would require all liturgical singing to exemplify the censured manner. -/
theorem jeromes_rebuke_of_theatrical_performance_excludes_all_song_only_when_every_performance_is_theatrical
    {S : Type}
    (sungInChurch theatrical censured : S → Prop)
    (jerome : ∀ s, theatrical s → censured s)
    (universalization : ∀ s, sungInChurch s → theatrical s) :
    ∀ s, sungInChurch s → censured s := fun s h => jerome s (universalization s h)

/-- II-II.91.2, arg. 3. The objection juxtaposes Revelation 19 and Gregory’s historical rule about ministers of the altar. The obligatory end can remain common while its musical means is restricted by office. -/
theorem a_restriction_on_the_ministerial_manner_of_praising_is_compatible_with_a_common_call_to_praise
    {P : Type}
    (calledToPraise mayDevoteOfficeToSinging : P → Prop)
    (minister : P)
    (revelation : calledToPraise minister)
    (gregory : ¬ mayDevoteOfficeToSinging minister) :
    ¬ (∀ p, calledToPraise p → mayDevoteOfficeToSinging p) := fun h => gregory (h minister revelation)

/-- II-II.91.2, arg. 4. The objection compares the instruments and song named in the psalm with Aquinas’s account of later church usage. The change in one practice reaches the other only by an added comparison. -/
theorem excluding_instruments_in_a_later_practice_extends_to_voice_only_through_an_analogy_of_relevant_effect
    {M : Type}
    (retainedInPractice : M → Prop)
    (instrument voice : M)
    (reported : ¬ retainedInPractice instrument)
    (proposedParity : retainedInPractice voice → retainedInPractice instrument) :
    ¬ retainedInPractice voice := fun h => reported (proposedParity h)

/-- II-II.91.2, arg. 5. The objection adjoins the difficulty a hearer may have understanding the words to the singer’s attention to technique. A single sung instance with attention to its words limits the general conclusion. -/
theorem the_objection_from_distraction_requires_every_sung_instance_to_prevent_attention_to_its_words
    {S : Type}
    (sung attentiveToWords : S → Prop)
    (attentiveSong : S)
    (vocal : sung attentiveSong)
    (attention : attentiveToWords attentiveSong) :
    ¬ (∀ s, sung s → ¬ attentiveToWords s) := fun h => h attentiveSong vocal attention

/-- II-II.91.2, s. c.. The contrary cites Confessions 9 on Ambrose’s institution of singing at Milan. Taking the practice as an accepted example excludes the thesis that every sung praise is unfitting. -/
theorem augustines_report_about_ambrose_supplies_a_milanese_instance_of_ecclesial_song
    {S : Type}
    (sungInChurch acceptedForPraise : S → Prop)
    (milanesePractice : S)
    (augustine : sungInChurch milanesePractice)
    (ambrose : acceptedForPraise milanesePractice) :
    ¬ (∀ s, sungInChurch s → ¬ acceptedForPraise s) := fun h => h milanesePractice augustine ambrose

/-- II-II.91.2, ad 1. The reply interprets spiritual songs by their effect as well as by their mode of performance. An audible song which evokes devotion refutes the restriction of spiritual songs to those never sung aloud. -/
theorem a_song_can_be_called_spiritual_by_the_devotion_it_evokes_in_its_hearers
    {S : Type}
    (audible evokesDevotion spiritualSong : S → Prop)
    (hymn : S)
    (performed : audible hymn)
    (stirs : evokesDevotion hymn)
    (interpretation : ∀ s, evokesDevotion s → spiritualSong s) :
    ∃ s, spiritualSong s ∧ audible s := ⟨hymn, interpretation hymn stirs, performed⟩

/-- II-II.91.2, ad 2. Aquinas treats Jerome’s censure as a judgment about the purpose of performance. Together with Augustine’s account of distraction, the distinction allows two audible performances to receive different judgments. -/
theorem the_censure_of_display_with_jerome_leaves_room_for_song_directed_to_devotion
    {S : Type}
    (sung seeksDisplay servesDevotion censuredForDisplay : S → Prop)
    (exhibition hymn : S)
    (first : sung exhibition)
    (display : seeksDisplay exhibition)
    (second : sung hymn)
    (devout : servesDevotion hymn)
    (censure : ∀ s, seeksDisplay s → censuredForDisplay s)
    (endDistinction : ∀ s, servesDevotion s → ¬ censuredForDisplay s) :
    (∃ s, sung s ∧ censuredForDisplay s) ∧ (∃ s, sung s ∧ ¬ censuredForDisplay s) := ⟨⟨exhibition, first, censure exhibition display⟩, ⟨hymn, second, endDistinction hymn devout⟩⟩

/-- II-II.91.2, ad 3. Aquinas takes preaching and care for the poor as duties of the historical office under discussion. Where time spent on singing would displace those duties, a limit on that use follows from their priority. -/
theorem a_ministers_prior_obligation_to_teach_can_limit_the_time_given_to_singing
    {A : Type}
    (displacesPriorityDuty permittedForMinister : A → Prop)
    (performance : A)
    (displacement : displacesPriorityDuty performance)
    (ruleOfOffice : ∀ a, permittedForMinister a → ¬ displacesPriorityDuty a) :
    ¬ permittedForMinister performance := fun h => ruleOfOffice performance h displacement

/-- II-II.91.2, ad 4. Aquinas cites Aristotle about education and also supplies a figural reading of instruments in the older rite. Prior figural use does not alone entail adoption under a later criterion of spiritual formation. -/
theorem the_question_about_instruments_turns_on_the_effect_assigned_to_them_and_their_figural_role
    {M : Type}
    (hadFiguralUse helpsFormation adoptedForFormation : M → Prop)
    (instrument : M)
    (former : hadFiguralUse instrument)
    (proposedAssessment : ¬ helpsFormation instrument)
    (measure : ∀ m, adoptedForFormation m → helpsFormation m) :
    hadFiguralUse instrument ∧ ¬ adoptedForFormation instrument := ⟨former, fun h => proposedAssessment (measure instrument h)⟩

/-- II-II.91.2, ad 5. The reply distinguishes comprehension of the words from recognition of why the community sings. Aquinas claims that understanding this end can evoke devotion even when some words are missed. -/
theorem a_hearer_may_grasp_the_end_of_worship_while_missing_words_of_the_song
    {P S : Type}
    (knowsLiturgicalEnd understandsEveryWord movedToDevotion : P → S → Prop)
    (hearer : P)
    (hymn : S)
    (recognized : knowsLiturgicalEnd hearer hymn)
    (incomplete : ¬ understandsEveryWord hearer hymn)
    (occasion : ∀ p s, knowsLiturgicalEnd p s → movedToDevotion p s) :
    movedToDevotion hearer hymn ∧ ¬ understandsEveryWord hearer hymn := ⟨occasion hearer hymn recognized, incomplete⟩

end Aquinas.TheBeneficiariesOfPraiseAndTheEndOfSongDisputed
