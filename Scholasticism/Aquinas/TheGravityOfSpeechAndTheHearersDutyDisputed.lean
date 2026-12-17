import Scholasticism.Aquinas.TheSubjectOfAReportAndTheGoodOfReputationDisputed

namespace Aquinas.TheGravityOfSpeechAndTheHearersDutyDisputed

/-- II-II.73.3, arg. 1. The objection cites a gloss on a psalm about Christ and spiritual harm to potential believers. A general conclusion about all detraction requires transfer from that special case. -/
theorem a_comparison_involving_the_divinity_of_christ_does_not_immediately_rank_every_injury_to_a_good_name
    {A : Type}
    (speciallyOffendsFaith graveInThatRespect : A → Prop)
    (speechAgainstChrist : A)
    (christologicalScope : speciallyOffendsFaith speechAgainstChrist)
    (gloss : ∀ a, speciallyOffendsFaith a → graveInThatRespect a) :
    graveInThatRespect speechAgainstChrist := gloss speechAgainstChrist christologicalScope

/-- II-II.73.3, arg. 2. The objection compares detraction with insult and insult with adultery using different considerations. Its transitive conclusion follows if both comparisons occupy the same scale. -/
theorem the_objections_transitive_comparison_requires_both_intermediate_rankings_to_use_the_same_scale
    (gravityDetraction gravityInsult gravityAdultery : Nat)
    (first : gravityInsult < gravityDetraction)
    (second : gravityAdultery < gravityInsult) :
    gravityAdultery < gravityDetraction := Nat.lt_trans second first

/-- II-II.73.3, arg. 3. The objector uses Gregory’s classification of anger and envy and infers the gravity of acts from the gravity of their sources. Its inference needs order preservation. -/
theorem the_objection_from_envy_requires_an_order_preserving_relation_between_the_source_vice_and_the_resulting_act
    {A V : Type}
    (origin : A → V)
    (actGravity : A → Nat)
    (viceGravity : V → Nat)
    (detraction insult : A)
    (relativeOrigin : viceGravity (origin insult) < viceGravity (origin detraction))
    (transfer : ∀ x y, viceGravity (origin x) < viceGravity (origin y) → actGravity x < actGravity y) :
    actGravity insult < actGravity detraction := transfer insult detraction relativeOrigin

/-- II-II.73.3, arg. 4. The objector cites Gregory’s image of dust obscuring the speaker’s own eyes. The image supports a harm to the speaker and still needs a comparison to rank every offense against another. -/
theorem gregorys_dust_image_concerns_the_speakers_loss_of_access_to_truth
    {A : Type}
    (slanders obscuresOwnSight harmsSpeaker : A → Prop)
    (act : A)
    (speech : slanders act)
    (gregory : ∀ a, slanders a → obscuresOwnSight a)
    (image : ∀ a, obscuresOwnSight a → harmsSpeaker a) :
    harmsSpeaker act := image act (gregory act speech)

/-- II-II.73.3, s. c.. The contrary moves from acts involving words and deeds to a comparative judgment. The theological argument must still determine which good is harmed in each. -/
theorem the_contrarys_comparison_of_words_with_deeds_is_conditional_on_its_stated_ranking_premise
    {A : Type}
    (word deed : A → Prop)
    (gravity : A → Nat)
    (detraction other : A)
    (speech : word detraction)
    (action : deed other)
    (comparison : ∀ a b, word a → deed b → gravity a < gravity b) :
    gravity detraction < gravity other := comparison detraction other speech action

/-- II-II.73.3, ad 1. Aquinas takes the gloss as concerning the divinity of Christ on which faith rests. This gives the case an additional object beyond injury to reputation. -/
theorem speech_against_christs_divinity_introduces_the_additional_object_of_blasphemy
    {A : Type}
    (deniesDivinity blasphemy simpleDetractionOnly : A → Prop)
    (speech : A)
    (objectOfFaith : deniesDivinity speech)
    (theologicalClass : ∀ a, deniesDivinity a → blasphemy a)
    (additionalObject : ∀ a, blasphemy a → ¬ simpleDetractionOnly a) :
    ¬ simpleDetractionOnly speech := additionalObject speech (theologicalClass speech objectOfFaith)

/-- II-II.73.3, ad 2. The reply distinguishes an occasion for a neighbor’s hatred from a sufficient cause of it. It also compares affront and detraction in respect of contempt. The proof concerns the freedom of the hearer. -/
theorem giving_an_occasion_for_enmity_does_not_compel_the_hearer_to_enmity
    {A : Type}
    (givesOccasion hearerHates : A → Prop)
    (rejectedSuggestion : A)
    (occasion : givesOccasion rejectedSuggestion)
    (refusal : ¬ hearerHates rejectedSuggestion) :
    ¬ (∀ a, givesOccasion a → hearerHates a) := fun h => refusal (h rejectedSuggestion occasion)

/-- II-II.73.3, ad 3. An origin comparison does not determine an act comparison. -/
theorem the_gravity_of_two_source_vices_can_rank_them_oppositely_to_the_gravity_of_two_resulting_acts :
    ∃ (sourceGravity actGravity : Bool → Nat),
       sourceGravity false < sourceGravity true ∧ actGravity true < actGravity false :=
  ⟨(fun a => if a then 2 else 1), (fun a => if a then 1 else 2), by decide, by decide⟩

/-- II-II.73.3, ad 4. The reply traces self-reinforcing ill will to the speaker’s attachment to their own words and observes that other faults involving hatred can have the same effect. -/
theorem a_spiritual_blindness_shared_with_other_faults_cannot_uniquely_classify_detraction
    {A : Type}
    (detraction obscuresTruth : A → Prop)
    (otherFault : A)
    (difference : ¬ detraction otherFault)
    (consequence : obscuresTruth otherFault) :
    ¬ (∀ a, obscuresTruth a → detraction a) := fun h => difference (h otherFault consequence)

/-- II-II.73.4, arg. 1. The objection appeals to bearing the loss of one’s own reputation and assumes the same discretion when the good at stake belongs to a neighbor. -/
theorem the_objection_from_gregory_transfers_discretion_over_ones_own_reputation_to_someone_elses
    {P : Type}
    (mayAcceptLossFor : P → Prop)
    (self neighbor : P)
    (ownCase : mayAcceptLossFor self)
    (transfer : mayAcceptLossFor self → mayAcceptLossFor neighbor) :
    mayAcceptLossFor neighbor := transfer ownCase

/-- II-II.73.4, arg. 2. The objection cites Sirach 4 and the possibility of true detracting speech. Its inference needs the further equation of disapproving the act with denying its content. -/
theorem sirachs_duty_not_to_contradict_truth_does_not_require_approval_of_every_true_but_injurious_report
    {A : Type}
    (trueContent unjustUtterance : A → Prop)
    (report : A)
    (fact : trueContent report)
    (moralInjury : unjustUtterance report) :
    ¬ (∀ a, trueContent a → ¬ unjustUtterance a) := fun h => h report fact moralInjury

/-- II-II.73.4, arg. 3. The objector cites a text attributed to Pope Pius about injury occasioning humility. Permission for the injury would need a bridge from possible benefit to lawful action. -/
theorem the_objection_from_humility_as_a_result_requires_the_result_to_justify_the_speakers_act
    {A : Type}
    (occasionsHumility permissible : A → Prop)
    (report : A)
    (benefit : occasionsHumility report)
    (assumedBridge : ∀ a, occasionsHumility a → permissible a) :
    permissible report := assumedBridge report benefit

/-- II-II.73.4, s. c.. Jerome warns against both detracting and listening to detraction. The earlier theorem supplies active encouragement as a specific ground of participation. -/
theorem jeromes_warning_to_listeners_covers_a_hearer_who_encourages_the_wrong
    {P A : Type}
    (encourages cooperates : P → A → Prop)
    (unjustSpeech : A → Prop)
    (hearer : P)
    (speech : A)
    (assistance : encourages hearer speech)
    (wrong : unjustSpeech speech)
    (consent : ∀ p a, encourages p a → unjustSpeech a → cooperates p a) :
    cooperates hearer speech := Aquinas.JusticeAndDetraction.encouraging_detraction_can_make_the_hearer_a_participant encourages cooperates unjustSpeech hearer speech assistance wrong consent

/-- II-II.73.4, ad 1. The reply distinguishes learning later what was said about oneself from hearing a wrong directed at another. A person’s power to accept their own loss does not imply authority to accept the other’s. -/
theorem one_persons_discretion_to_bear_a_loss_does_not_confer_discretion_over_a_neighbors_good_name
    {P : Type}
    (canWaive : P → P → Prop)
    (self neighbor : P)
    (own : canWaive self self)
    (authorityOverOthers : ¬ canWaive self neighbor) :
    ¬ (∀ p q, canWaive p p → canWaive p q) := fun h => authorityOverOthers (h self neighbor own)

/-- II-II.73.4, ad 2. The reply to Sirach 4 separates rejecting a false assertion from reproving the injustice of making an utterance. The two judgments have distinct objects. -/
theorem a_listener_can_object_to_an_injurious_utterance_while_accepting_the_truth_of_its_content
    {R : Type}
    (acceptsContent objectsToInjury : R → Prop)
    (report : R)
    (trueContent : acceptsContent report)
    (disapproval : objectsToInjury report) :
    ¬ (∀ r, objectsToInjury r → ¬ acceptsContent r) := fun h => h report disapproval trueContent

/-- II-II.73.4, ad 3. The reply attributes the possible benefit to providence and distinguishes it from what the detractor intended. -/
theorem a_good_that_providence_draws_from_an_injury_does_not_become_the_injurers_intended_end
    {A G : Type}
    (produces intends : A → G → Prop)
    (injury : A)
    (spiritualGood : G)
    (providentialConsequence : produces injury spiritualGood)
    (absenceOfIntention : ¬ intends injury spiritualGood) :
    ¬ (∀ a g, produces a g → intends a g) := fun h => absenceOfIntention (h injury spiritualGood providentialConsequence)

end Aquinas.TheGravityOfSpeechAndTheHearersDutyDisputed
