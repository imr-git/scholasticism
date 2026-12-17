import Scholasticism.Aquinas.ExplicitBeliefDisputed

namespace Aquinas.FaithAndMeritDisputed

/-- II-II.2.8, arg. 1. The objection takes the requirements named in Hebrews as sufficient and considers assent to them without distinct belief in the Trinity. -/
theorem believing_in_existence_and_reward_does_not_logically_include_explicit_trinitarian_belief
    {P : Type}
    (believesExistence believesReward explicitTrinitarianFaith : P → Prop)
    (person : P)
    (twoContents : believesExistence person ∧ believesReward person)
    (noExplicitDistinction : ¬ explicitTrinitarianFaith person) :
    ¬ (∀ p, believesExistence p → believesReward p → explicitTrinitarianFaith p) := fun h => noExplicitDistinction (h person twoContents.1 twoContents.2)

/-- II-II.2.8, arg. 2. The objection interprets Christ’s manifestation of the divine name in John 17 through Augustine’s distinction between names. -/
theorem prior_knowledge_of_god_as_creator_differs_from_a_manifestation_of_divine_fatherhood
    {P : Type}
    (knowsCreator knowsFatherOfChrist : P → Prop)
    (hearer : P)
    (priorKnowledge : knowsCreator hearer)
    (hiddenName : ¬ knowsFatherOfChrist hearer) :
    ¬ (∀ p, knowsCreator p → knowsFatherOfChrist p) := fun h => hiddenName (h hearer priorKnowledge)

/-- II-II.2.8, arg. 3. The objection moves from supreme goodness as the object of beatitude to a conceptual consideration of the divine good. -/
theorem the_concept_of_highest_goodness_can_be_formed_without_distinguishing_persons
    {P : Type}
    (considersGoodness distinguishesPersons : P → Prop)
    (thinker : P)
    (objectOfThought : considersGoodness thinker)
    (limitation : ¬ distinguishesPersons thinker) :
    ∃ p, considersGoodness p ∧ ¬ distinguishesPersons p := ⟨thinker, objectOfThought, limitation⟩

/-- II-II.2.8, s. c.. Aquinas interprets the plural wording of Genesis 1 as a sign of the distinction of persons in the early scriptural witness. -/
theorem the_plural_in_genesis_supplies_a_trinitarian_witness_under_the_proposed_reading
    {S : Type}
    (hasPluralForm expressesPersons earlyWitness : S → Prop)
    (creationText : S)
    (wording : hasPluralForm creationText)
    (canonicalPlace : earlyWitness creationText)
    (exegesis : ∀ s, hasPluralForm s → expressesPersons s) :
    ∃ s, earlyWitness s ∧ expressesPersons s := ⟨creationText, canonicalPlace, exegesis creationText wording⟩

/-- II-II.2.8, ad 1. Aquinas distinguishes the constant necessity of belief in existence and reward from the requirements that can be added for particular hearers or times. -/
theorem requirements_present_at_every_stage_need_not_be_sufficient_at_every_stage
    {T : Type}
    (commonContentsRequired additionalContentRequired : T → Prop)
    (later : T)
    (inEveryAge : ∀ t, commonContentsRequired t)
    (fullerManifestation : additionalContentRequired later) :
    (∀ t, commonContentsRequired t) ∧ ¬ (∀ t, ¬ additionalContentRequired t) := ⟨inEveryAge, fun h => h later fullerManifestation⟩

/-- II-II.2.8, ad 2. The reply distinguishes a truth held among earlier teachers from its public dissemination through the apostles. -/
theorem earlier_knowledge_among_teachers_is_compatible_with_later_public_manifestation
    {T : Type}
    (knownToSomeTeachers publiclyManifest : T → Prop)
    (before after : T)
    (earlier : knownToSomeTeachers before ∧ ¬ publiclyManifest before)
    (apostolicPreaching : publiclyManifest after) :
    (∃ t, knownToSomeTeachers t ∧ ¬ publiclyManifest t) ∧ ∃ t, publiclyManifest t := ⟨⟨before, earlier⟩, after, apostolicPreaching⟩

/-- II-II.2.8, ad 3. The reply grants that knowledge through effects can lack personal distinction and gives a stronger condition for the blessed vision of God in himself. -/
theorem knowledge_through_effects_and_beatific_vision_qualify_the_trinitarian_question_differently
    {P : Type}
    (knowsThroughEffects seesGodInHimself apprehendsPersons : P → Prop)
    (traveler blessed : P)
    (naturalKnowledge : knowsThroughEffects traveler ∧ ¬ apprehendsPersons traveler)
    (vision : seesGodInHimself blessed)
    (beatificContent : ∀ p, seesGodInHimself p → apprehendsPersons p) :
    (∃ p, knowsThroughEffects p ∧ ¬ apprehendsPersons p) ∧ apprehendsPersons blessed := ⟨⟨traveler, naturalKnowledge⟩, beatificContent blessed vision⟩

/-- II-II.2.9, arg. 1. The objection compares faith to nature and converts precedence over charity into exclusion of its influence. -/
theorem if_whatever_precedes_charity_never_participates_in_it_then_faith_cannot_merit
    {A : Type}
    (precedesCharity canMerit : A → Prop)
    (actOfFaith : A)
    (priority : precedesCharity actOfFaith)
    (proposedExclusion : ∀ a, precedesCharity a → ¬ canMerit a) :
    ¬ canMerit actOfFaith := proposedExclusion actOfFaith priority

/-- II-II.2.9, arg. 2. The objection places belief between opinion and science and assumes that lack of merit in both extremes carries over to their intermediate. -/
theorem the_objections_intermediate_case_needs_a_rule_carrying_the_property_of_both_extremes
    {A : Type}
    (meritorious : A → Prop)
    (liesBetween : A → A → A → Prop)
    (opinion belief science : A)
    (middle : liesBetween belief opinion science)
    (extremes : ¬ meritorious opinion ∧ ¬ meritorious science)
    (interpolation : ∀ x y z, liesBetween x y z → ¬ meritorious y → ¬ meritorious z → ¬ meritorious x) :
    ¬ meritorious belief := interpolation belief opinion science middle extremes.1 extremes.2

/-- II-II.2.9, arg. 3. The objection treats sufficiently grounded assent as unfree and insufficiently grounded assent as rash, excluding merit on both horns. -/
theorem the_objections_dilemma_depends_on_identifying_sufficient_grounds_with_compulsion
    {A : Type}
    (sufficientGrounds freeAssent rash meritorious : A → Prop)
    (belief : A)
    (alternatives : sufficientGrounds belief ∨ ¬ sufficientGrounds belief)
    (compulsion : ∀ a, sufficientGrounds a → ¬ freeAssent a)
    (levity : ∀ a, ¬ sufficientGrounds a → rash a)
    (meritRequires : ∀ a, meritorious a → freeAssent a ∧ ¬ rash a) :
    ¬ meritorious belief := fun h => alternatives.elim (fun s => compulsion belief s (meritRequires belief h).1) (fun n => (meritRequires belief h).2 (levity belief n))

/-- II-II.2.9, s. c.. Aquinas reads Hebrews 11 as attributing the obtaining of the promises to the saints’ act of believing. -/
theorem receiving_the_promises_by_faith_supports_merit_given_the_passages_interpretation
    {P : Type}
    (obtainsPromisesByFaith meritsByBelieving : P → Prop)
    (saint : P)
    (hebrews : obtainsPromisesByFaith saint)
    (exegesis : ∀ p, obtainsPromisesByFaith p → meritsByBelieving p) :
    ∃ p, obtainsPromisesByFaith p ∧ meritsByBelieving p := ⟨saint, hebrews, exegesis saint hebrews⟩

/-- II-II.2.9, ad 1. Aquinas distinguishes faith before charity from faith informed by charity, using the analogy of a disposition that later acts in the power of the form. -/
theorem a_disposition_prior_to_a_form_can_act_under_it_after_its_arrival
    {T : Type}
    (faithPresent charityPresent canActFromCharity : T → Prop)
    (before after : T)
    (initialStage : faithPresent before ∧ ¬ charityPresent before)
    (completedStage : faithPresent after ∧ charityPresent after)
    (form : ∀ t, faithPresent t → charityPresent t → canActFromCharity t) :
    (∃ t, faithPresent t ∧ ¬ charityPresent t) ∧ canActFromCharity after := ⟨⟨before, initialStage⟩, form after completedStage.1 completedStage.2⟩

/-- II-II.2.9, ad 2. The reply distinguishes assent to a demonstrated conclusion from choosing whether to consider the known truth. -/
theorem the_choice_to_consider_a_proof_can_remain_voluntary_when_assent_to_it_is_compelled
    {A : Type}
    (voluntary compelledByProof : A → Prop)
    (assent consideration : A)
    (demonstration : compelledByProof assent)
    (necessity : ∀ a, compelledByProof a → ¬ voluntary a)
    (deliberateAttention : voluntary consideration) :
    ¬ voluntary assent ∧ voluntary consideration := ⟨necessity assent demonstration, deliberateAttention⟩

/-- II-II.2.9, ad 3. The reply distinguishes divine testimony confirmed by signs and interior invitation from a proof compelling the intellect to know the object. -/
theorem grounds_sufficient_for_belief_need_not_be_sufficient_for_demonstrative_knowledge
    {A : Type}
    (adequateForBelief adequateForScience rash : A → Prop)
    (act : A)
    (credibility : adequateForBelief act)
    (lacksProof : ¬ adequateForScience act)
    (warranted : ∀ a, adequateForBelief a → ¬ rash a) :
    ∃ a, ¬ rash a ∧ ¬ adequateForScience a := ⟨act, warranted act credibility, lacksProof⟩

/-- II-II.2.10, arg. 1. The objection extends Gregory’s claim about compelling evidence to every degree of rational support. -/
theorem the_extension_from_compelling_proof_to_any_reason_needs_a_further_premise
    {R : Type}
    (compelling anySupport removesMerit diminishesMerit : R → Prop)
    (demonstration reason : R)
    (strongCase : compelling demonstration)
    (weakCase : anySupport reason)
    (gregory : ∀ r, compelling r → removesMerit r)
    (extensionOfScale : ∀ r s, removesMerit r → anySupport s → diminishesMerit s) :
    diminishesMerit reason := extensionOfScale demonstration reason (gregory demonstration strongCase) weakCase

/-- II-II.2.10, arg. 2. The objection assumes each reason lowers the obscurity distinctive of faith and that every reduction of that aspect lowers merit. -/
theorem making_a_claim_more_apparent_would_reduce_merit_given_the_objections_two_comparisons
    {R : Type}
    (providesReason reducesObscurity diminishesFaithAsVirtue reducesMerit : R → Prop)
    (explanation : R)
    (argument : providesReason explanation)
    (evidentialEffect : ∀ r, providesReason r → reducesObscurity r)
    (faithAspect : ∀ r, reducesObscurity r → diminishesFaithAsVirtue r)
    (meritAspect : ∀ r, diminishesFaithAsVirtue r → reducesMerit r) :
    reducesMerit explanation := meritAspect explanation (faithAspect explanation (evidentialEffect explanation argument))

/-- II-II.2.10, arg. 3. The objection treats assistance and opposition as contrary causes and extends this contrast to merit. -/
theorem an_inversion_rule_is_needed_to_infer_that_support_diminishes_merit_from_the_effect_of_opposition
    {R : Type}
    (contrary : R → R → Prop)
    (increasesMerit diminishesMerit : R → Prop)
    (obstacle support : R)
    (opposes : contrary obstacle support)
    (steadfastness : increasesMerit obstacle)
    (contraryCauses : ∀ r s, contrary r s → increasesMerit r → diminishesMerit s) :
    diminishesMerit support := contraryCauses obstacle support opposes steadfastness

/-- II-II.2.10, s. c.. The authority in First Peter directs believers to give an account of their hope. The argument adds the premise that such a command does not direct them to diminish the merit of faith. -/
theorem the_command_to_give_a_reason_supplies_a_case_of_permitted_reasoned_defense
    {A : Type}
    (commanded givesReason diminishesMerit : A → Prop)
    (defense : A)
    (petrineInstruction : commanded defense ∧ givesReason defense)
    (premise : ∀ a, commanded a → ¬ diminishesMerit a) :
    ¬ (∀ a, givesReason a → diminishesMerit a) := fun h => premise defense petrineInstruction.1 (h defense petrineInstruction.2)

/-- II-II.2.10, ad 1. Aquinas limits Gregory’s saying to belief made conditional upon human reasons and contrasts the person disposed to believe on divine authority. -/
theorem reason_following_a_willing_assent_can_leave_its_motive_intact
    {A : Type}
    (followsBelief manifestsReadiness diminishesThroughReluctance : A → Prop)
    (reasoning : A)
    (sequence : followsBelief reasoning)
    (eagerness : ∀ a, followsBelief a → manifestsReadiness a)
    (criterion : ∀ a, manifestsReadiness a → ¬ diminishesThroughReluctance a) :
    ¬ diminishesThroughReluctance reasoning := Aquinas.FaithInteriorAct.reasons_following_assent_can_manifest_readiness followsBelief manifestsReadiness diminishesThroughReluctance reasoning sequence eagerness criterion

/-- II-II.2.10, ad 2. The reply distinguishes showing that the article is possible from demonstrating its truth. An obstacle can be removed while its content remains unseen. -/
theorem removing_an_objection_to_possibility_need_not_demonstrate_the_revealed_claim
    {R : Type}
    (rebutsImpossibility demonstratesTruth removesObjection : R → Prop)
    (defense : R)
    (modestConclusion : rebutsImpossibility defense)
    (limitedScope : ¬ demonstratesTruth defense)
    (helpsFaith : ∀ r, rebutsImpossibility r → removesObjection r) :
    ∃ r, removesObjection r ∧ ¬ demonstratesTruth r := ⟨defense, helpsFaith defense modestConclusion, limitedScope⟩

/-- II-II.2.10, ad 3. Aquinas explains the merit of steadfastness under persecution through readiness of will, which can also survive consideration of a reason supporting faith. -/
theorem opposition_can_manifest_readiness_without_every_agreeing_reason_diminishing_it
    {R : Type}
    (agreesWithFaith preservesReadiness diminishesThroughReluctance : R → Prop)
    (support : R)
    (agreement : agreesWithFaith support)
    (willingness : preservesReadiness support)
    (motive : ∀ r, preservesReadiness r → ¬ diminishesThroughReluctance r) :
    ¬ (∀ r, agreesWithFaith r → diminishesThroughReluctance r) := fun h => motive support willingness (h support agreement)

end Aquinas.FaithAndMeritDisputed
