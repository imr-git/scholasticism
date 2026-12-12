import Scholasticism.Aquinas.ConcordDisagreementAndVaingloryDisputed
import Scholasticism.Aquinas.CharityAndContention

namespace Aquinas.TruthMannerAndContentionDisputed

/-- II-II.38.1, arg. 1. The objection recounts the dispute over precedence in Luke 22 and assumes that the participants’ spiritual state excludes any mortal fault in that instance. -/
theorem the_argument_from_the_disciples_dispute_in_luke_relies_on_their_presumed_spiritual_condition
    {A : Type}
    (dispute actOfSpiritualPerson mortal : A → Prop)
    (struggleForPrecedence : A)
    (luke : dispute struggleForPrecedence)
    (attribution : actOfSpiritualPerson struggleForPrecedence)
    (generalization : ∀ a, actOfSpiritualPerson a → ¬ mortal a) :
    ∃ a, dispute a ∧ ¬ mortal a := ⟨struggleForPrecedence, luke, generalization struggleForPrecedence attribution⟩

/-- II-II.38.1, arg. 2. Paul rejoices that Christ is proclaimed. The objection needs an identification of the object of his joy with the preachers’ contentious motive. -/
theorem the_objection_from_philippians_transfers_pauls_joy_in_proclamation_to_the_preachers_contention
    {A : Type}
    (rejoicesIn mortal : A → Prop)
    (proclamation rivalry : A)
    (philippians : rejoicesIn proclamation)
    (transfer : rejoicesIn proclamation → rejoicesIn rivalry)
    (norm : ∀ a, rejoicesIn a → ¬ mortal a) :
    ¬ mortal rivalry := norm rivalry (transfer philippians)

/-- II-II.38.1, arg. 3. The objection invokes a gloss on First Samuel and a judicial or doctrinal dispute undertaken for a good purpose as an instance of contest in speech. -/
theorem an_argument_for_truth_in_a_disputation_can_qualify_as_contention_in_a_broad_rhetorical_sense
    {A : Type}
    (verbalContest orderedToGood mortal : A → Prop)
    (defense : A)
    (form : verbalContest defense)
    (intention : orderedToGood defense)
    (objection : ∀ a, orderedToGood a → ¬ mortal a) :
    ∃ a, verbalContest a ∧ ¬ mortal a := ⟨defense, form, objection defense intention⟩

/-- II-II.38.1, arg. 4. The objection reads the question about contending with God together with the divine commendation of Job’s speech at the close of the book. -/
theorem jobs_questioning_supplies_an_instance_when_contention_is_taken_broadly_as_disputation
    {A : Type}
    (calledDispute speaksRightly mortal : A → Prop)
    (jobsWords : A)
    (question : calledDispute jobsWords)
    (commendation : speaksRightly jobsWords)
    (interpretation : ∀ a, speaksRightly a → ¬ mortal a) :
    ∃ a, calledDispute a ∧ ¬ mortal a := ⟨jobsWords, question, interpretation jobsWords commendation⟩

/-- II-II.38.1, s. c.. The opposing argument applies two textual marks, an apostolic prohibition and exclusion from the kingdom, to the contention those texts condemn. -/
theorem the_opposing_argument_joins_the_prohibition_in_second_timothy_to_the_kingdom_language_in_galatians
    {A : Type}
    (condemnedContention prohibited excludesFromKingdom mortal : A → Prop)
    (timothy : ∀ a, condemnedContention a → prohibited a)
    (galatians : ∀ a, condemnedContention a → excludesFromKingdom a)
    (criterion : ∀ a, prohibited a → excludesFromKingdom a → mortal a) :
    ∀ a, condemnedContention a → mortal a := fun a h => criterion a (timothy a h) (galatians a h)

/-- II-II.38.1, ad 1. Aquinas says the disciples defended what each believed true, yet disputed about honor where they ought not. Sincerity and a fitting occasion thus come apart. -/
theorem sincere_belief_in_ones_position_can_coexist_with_a_disordered_dispute_about_precedence
    {A : Type}
    (sincere fittingSubject fullyOrdered : A → Prop)
    (dispute : A)
    (belief : sincere dispute)
    (precedence : ¬ fittingSubject dispute)
    (fitness : ∀ a, fullyOrdered a → fittingSubject a) :
    sincere dispute ∧ ¬ fullyOrdered dispute := ⟨belief, fun h => precedence (fitness dispute h)⟩

/-- II-II.38.1, ad 2. The reply identifies the good Paul welcomes as the preaching of Christ and distinguishes it from the preachers’ wish to increase his distress. -/
theorem pauls_joy_in_proclamation_does_not_identify_its_good_result_with_an_injurious_intention
    {A : Type}
    (approves : A → Prop)
    (preaching troubleForPaul : A)
    (fruit : approves preaching)
    (illWill : ¬ approves troubleForPaul) :
    preaching ≠ troubleForPaul := fun eq => illWill (eq ▸ fruit)

/-- II-II.38.1, ad 3. Aquinas locates culpable contention in opposing justice in a court or truth in a disputation. Mere sharpness need not manifest that intention. -/
theorem judicial_or_doctrinal_sharpness_alone_does_not_identify_a_speakers_intention_to_oppose_truth
    {A : Type}
    (sharp aimsAgainstTruth fullyContentious : A → Prop)
    (defense : A)
    (manner : sharp defense)
    (aim : ¬ aimsAgainstTruth defense)
    (complete : ∀ a, fullyContentious a → aimsAgainstTruth a) :
    sharp defense ∧ ¬ fullyContentious defense := ⟨manner, fun h => aim (complete defense h)⟩

/-- II-II.38.1, ad 4. The reply reads Job 13 as inquiry and distinguishes it from an attempt to defeat truth by a disorderly manner of address. -/
theorem jobs_desire_to_inquire_can_have_an_ordered_manner_and_an_end_other_than_impugning_truth
    {A : Type}
    (seeksTruth addressedToGod attacksTruth excessive : A → Prop)
    (speech : A)
    (job : seeksTruth speech ∧ addressedToGod speech)
    (inquiry : ∀ a, seeksTruth a → ¬ attacksTruth a)
    (composure : ¬ excessive speech) :
    addressedToGod speech ∧ ¬ attacksTruth speech ∧ ¬ excessive speech := ⟨job.2, inquiry speech job.1, composure⟩

/-- II-II.38.2, arg. 1. The objector reads Paul’s juxtaposition of zeal and contention as giving argumentative rivalry the same source as the zeal there described. -/
theorem the_objection_from_first_corinthians_requires_the_association_between_zeal_and_contention_to_transfer_a_source
    {V : Type}
    (associated : V → V → Prop)
    (stemsFromEnvy : V → Prop)
    (zeal contention : V)
    (corinthians : associated contention zeal)
    (envyReading : stemsFromEnvy zeal)
    (transfer : ∀ x y, associated x y → stemsFromEnvy y → stemsFromEnvy x) :
    stemsFromEnvy contention := transfer contention zeal corinthians envyReading

/-- II-II.38.2, arg. 2. Gregory connects clamor to anger. The objector treats what explains the manner of speech as explaining the contentious act as such. -/
theorem the_objection_from_clamor_transfers_the_origin_of_the_vocal_manner_to_the_whole_contest
    {A M : Type}
    (manner : A → M)
    (fromAnger : M → Prop)
    (angerExplainsAct : A → Prop)
    (contest : A)
    (clamor : M)
    (vociferous : manner contest = clamor)
    (gregory : fromAnger clamor)
    (transfer : ∀ a, fromAnger (manner a) → angerExplainsAct a) :
    angerExplainsAct contest := transfer contest (vociferous.symm ▸ gregory)

/-- II-II.38.2, arg. 3. The objection combines First Corinthians 8 on knowledge puffing up with ignorance in a particular dispute, strengthening occasion into a necessary condition. -/
theorem the_objection_about_ignorance_requires_knowledge_to_be_necessary_for_every_effect_of_vainglory
    {A : Type}
    (sufficientlyInformed causedByVainglory : A → Prop)
    (contest : A)
    (ignorance : ¬ sufficientlyInformed contest)
    (necessity : ∀ a, causedByVainglory a → sufficientlyInformed a) :
    ¬ causedByVainglory contest := fun h => ignorance (necessity contest h)

/-- II-II.38.2, s. c.. The opposing authority invokes Gregory’s list of daughters, with the source relation read from the genealogy. -/
theorem the_attribution_to_gregory_gives_vainglory_as_a_source_in_the_genealogy_of_contention
    {V : Type}
    (listedDaughter sourceOf : V → V → Prop)
    (contention vainglory : V)
    (gregory : listedDaughter contention vainglory)
    (interpretation : ∀ d s, listedDaughter d s → sourceOf s d) :
    sourceOf vainglory contention := interpretation contention vainglory gregory

/-- II-II.38.2, ad 1. The earlier argument about departure from a neighbor’s view and insistence on one’s own applies to speech. The latter specifies the end attributed to vainglory. -/
theorem the_priority_of_the_end_over_departure_applies_to_contention_as_it_applies_to_discord
    {V R : Type}
    (grounds : V → R)
    (prior : R → R → Prop)
    (principalOver : V → V → Prop)
    (envy vainglory : V)
    (departure ownView : R)
    (fromOpponent : grounds envy = departure)
    (insistence : grounds vainglory = ownView)
    (priorityOfEnd : prior ownView departure)
    (sourceRule : ∀ v w, prior (grounds v) (grounds w) → principalOver v w) :
    principalOver vainglory envy := Aquinas.ConcordDisagreementAndVaingloryDisputed.the_end_of_discord_and_the_starting_point_of_separation_assign_sources_under_different_respects grounds prior principalOver envy vainglory departure ownView fromOpponent insistence priorityOfEnd sourceRule

/-- II-II.38.2, ad 2. Aquinas subordinates clamor to the intended end. A difference between the immediate cause of the manner and the source of the intention blocks the transfer. -/
theorem the_cause_of_an_instrumental_manner_need_not_be_the_source_that_specifies_a_dispute_by_its_end
    {A V : Type}
    (causeOfManner causeOfEnd : A → V)
    (speech : A)
    (anger vainglory : V)
    (clamor : causeOfManner speech = anger)
    (purpose : causeOfEnd speech = vainglory)
    (distinct : anger ≠ vainglory) :
    causeOfManner speech ≠ causeOfEnd speech := fun eq => distinct (clamor.symm.trans (eq.trans purpose))

/-- II-II.38.2, ad 3. The reply uses pride taken in humility to distinguish an accidental occasion from a proper source. An occasion need not share the character of the vice it occasions. -/
theorem vainglory_may_take_even_humility_as_an_occasion_without_making_humility_its_direct_cause
    {G : Type}
    (good occasionOfPride directCauseOfPride : G → Prop)
    (humility : G)
    (virtue : good humility)
    (boast : occasionOfPride humility)
    (properContrary : ∀ g, good g → ¬ directCauseOfPride g) :
    ¬ (∀ g, occasionOfPride g → directCauseOfPride g) := fun h => properContrary humility virtue (h humility boast)

end Aquinas.TruthMannerAndContentionDisputed
