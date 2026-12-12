import Scholasticism.Aquinas.ObjectOfFaith

namespace Aquinas.FaithObjectsDisputed

/-- II-II.1.1, arg. 1. The objection adduces Christ’s humanity and created sacramental realities among what is proposed for belief. -/
theorem proposed_created_subject_challenges_exclusive_divine_material
    {C : Type}
    (proposed materialTopic aboutDivinity : C → Prop)
    (humanity : C)
    (creed : proposed humanity)
    (objectRule : ∀ x, proposed x → materialTopic x)
    (created : ¬ aboutDivinity humanity) :
    ¬ (∀ x, materialTopic x → aboutDivinity x) := fun h => created (h humanity (objectRule humanity creed))

/-- II-II.1.1, arg. 2. The objection argues from the scope of disbelief to that of faith, using a scriptural claim about creation. -/
theorem the_opposed_acts_range_over_scriptural_claims
    {C : Type}
    (scriptural canBeDenied belongsToFaith divineTopic : C → Prop)
    (c : C)
    (textual : scriptural c)
    (created : ¬ divineTopic c)
    (possibleDenial : ∀ p, scriptural p → canBeDenied p)
    (sharedDomain : ∀ p, canBeDenied p → belongsToFaith p) :
    ∃ p, belongsToFaith p ∧ ¬ divineTopic p := ⟨c, sharedDomain c (possibleDenial c textual), created⟩

/-- II-II.1.1, arg. 3. Loving a neighbor supplies a material object besides God and motivates the objector’s analogy with faith. -/
theorem charitys_range_supplies_the_objectors_analogy
    {P : Type}
    (loved : P → Prop)
    (neighbor god : P)
    (command : loved neighbor)
    (other : neighbor ≠ god) :
    ¬ (∀ x, loved x → x = god) := fun h => other (h neighbor command)

/-- II-II.1.1, s. c.. Given Dionysius’s account of the truth which is simple and ever existent and its uniqueness, the object in this respect is the First Truth. -/
theorem dionysius_identifies_the_truth_in_view
    {G : Type}
    (simple eternal : G → Prop)
    (firstTruth ground : G)
    (testimony : simple ground ∧ eternal ground)
    (uniqueness : ∀ g, simple g → eternal g → g = firstTruth) :
    ground = firstTruth := uniqueness ground testimony.1 testimony.2

/-- II-II.1.1, ad 1. The prior material-formal distinction allows created subject matter when the believer assents through the First Truth and is ordered to God. -/
theorem belief_about_a_creature_can_share_the_first_ground
    {C G : Type}
    (believed aboutGod orderedToGod : C → Prop)
    (ground : C → G)
    (firstTruth : G)
    (humanity : C)
    (authority : ∀ p, believed p → ground p = firstTruth)
    (scopeRule : ∀ p, believed p → aboutGod p ∨ orderedToGod p)
    (topic : believed humanity)
    (creature : ¬ aboutGod humanity) :
    ground humanity = firstTruth ∧ orderedToGod humanity := ⟨authority humanity topic, (Aquinas.ObjectOfFaith.one_ground_many_topics believed aboutGod orderedToGod ground firstTruth authority scopeRule topic topic creature).2⟩

/-- II-II.1.1, ad 2. The reply applies the same distinction to a created topic in Scripture and a divine topic. -/
theorem scriptural_subject_does_not_supply_a_second_formal_ground
    {C G : Type}
    (scriptural : C → Prop)
    (ground : C → G)
    (firstTruth : G)
    (createdTopic divineTopic : C)
    (texts : scriptural createdTopic ∧ scriptural divineTopic)
    (divineWitness : ∀ x, scriptural x → ground x = firstTruth) :
    ground createdTopic = ground divineTopic := (divineWitness createdTopic texts.1).trans (divineWitness divineTopic texts.2).symm

/-- II-II.1.1, ad 3. The material extension to a neighbor leaves intact the formal reason supplied by God. -/
theorem neighbor_can_be_loved_for_god
    {P G : Type}
    (lovedInCharity : P → Prop)
    (reasonFor : P → G)
    (divineGood : G)
    (neighbor god : P)
    (objects : lovedInCharity neighbor ∧ lovedInCharity god)
    (formal : ∀ x, lovedInCharity x → reasonFor x = divineGood) :
    reasonFor neighbor = reasonFor god := (formal neighbor objects.1).trans (formal god objects.2).symm

/-- II-II.1.2, arg. 1. Once the object is identified with the First Truth, divine simplicity excludes complexity on the side of that thing. -/
theorem simplicity_of_the_first_truth_yields_the_objectors_conclusion
    {O : Type}
    (simple complex : O → Prop)
    (object firstTruth : O)
    (identity : object = firstTruth)
    (divineSimplicity : simple firstTruth)
    (opposition : ∀ x, simple x → ¬ complex x) :
    ¬ complex object := opposition object (identity ▸ divineSimplicity)

/-- II-II.1.2, arg. 2. The form of profession in the Creed is evidence for identifying the thing as the terminus of assent. -/
theorem creedal_words_point_to_the_thing_confessed
    {W O : Type}
    (names : W → O → Prop)
    (terminatesIn : W → O → Prop)
    (creed : W)
    (god : O)
    (wording : names creed god)
    (reading : ∀ w obj, names w obj → terminatesIn w obj) :
    ∃ obj, names creed obj ∧ terminatesIn creed obj := ⟨god, wording, reading creed god wording⟩

/-- II-II.1.2, arg. 3. The objection from future vision draws its conclusion if succession preserves the manner of apprehension. -/
theorem inference_from_vision_requires_transferring_its_mode
    {A : Type}
    (simpleMode : A → Prop)
    (succeeds : A → A → Prop)
    (sight faith : A)
    (eschatology : succeeds sight faith)
    (vision : simpleMode sight)
    (transfer : ∀ x y, succeeds x y → simpleMode x → simpleMode y) :
    simpleMode faith := transfer sight faith eschatology vision

/-- II-II.1.2, s. c.. The counterauthority treats faith as intermediate between science and opinion within a genus whose judgments have propositional content. -/
theorem the_intermediate_act_has_propositional_content
    {A : Type}
    (intermediate judgmentKind propositional : A → Prop)
    (faith : A)
    (middle : intermediate faith)
    (genus : ∀ x, intermediate x → judgmentKind x)
    (objectClass : ∀ x, judgmentKind x → propositional x) :
    propositional faith := objectClass faith (genus faith middle)

/-- II-II.1.2, ad 1. A complex expression can express a simple object without transmitting its complexity to that object. -/
theorem the_first_objection_applies_to_the_thing_believed
    {C O : Type}
    (expresses : C → O → Prop)
    (complexExpression : C → Prop)
    (simpleObject : O → Prop)
    (c : C)
    (obj : O)
    (medium : complexExpression c)
    (meaning : expresses c obj)
    (terminus : simpleObject obj) :
    ∃ p, expresses p obj ∧ complexExpression p ∧ simpleObject obj := ⟨c, meaning, medium, terminus⟩

/-- II-II.1.2, ad 2. The reply distinguishes the enunciation by which one judges from the thing to which believing is directed. -/
theorem two_enunciations_can_terminate_in_the_same_thing
    {C O : Type}
    (referent goalOfAssent : C → O)
    (c d : C)
    (different : c ≠ d)
    (sameThing : referent c = referent d)
    (intentionality : ∀ p, goalOfAssent p = referent p) :
    c ≠ d ∧ goalOfAssent c = goalOfAssent d := ⟨different, (intentionality c).trans (sameThing.trans (intentionality d).symm)⟩

/-- II-II.1.2, ad 3. An apprehension through an enunciation and a simple vision of the same truth can have distinct modes. -/
theorem one_referent_can_be_reached_under_two_modes
    {A O : Type}
    (about : A → O)
    (throughEnunciation : A → Prop)
    (faith sight : A)
    (sameThing : about faith = about sight)
    (present : throughEnunciation faith)
    (vision : ¬ throughEnunciation sight) :
    about faith = about sight ∧ faith ≠ sight := ⟨sameThing, fun h => vision (h ▸ present)⟩

/-- II-II.1.3, arg. 1. The objector takes an unfulfilled expectation as a difficulty for an indiscriminate transfer of veracity between the theological virtues. -/
theorem a_disappointed_expectation_challenges_the_analogy_of_faith
    {A : Type}
    (expects reachesOutcome : A → Prop)
    (person : A)
    (hope : expects person)
    (disappointment : ¬ reachesOutcome person) :
    ¬ (∀ x, expects x → reachesOutcome x) := fun h => disappointment (h person hope)

/-- II-II.1.3, arg. 2. If free alternatives are possibilities relative to the same fixed testimony, an alternative without the incarnation would make that testimony false. -/
theorem freedom_of_incarnation_generates_a_modal_objection
    {W : Type}
    (alternative born testimonyTrue : W → Prop)
    (w : W)
    (freeAlternative : alternative w ∧ ¬ born w)
    (content : ∀ v, testimonyTrue v → born v) :
    ∃ v, alternative v ∧ ¬ testimonyTrue v := ⟨w, freeAlternative.1, fun h => freeAlternative.2 (content w h)⟩

/-- II-II.1.3, arg. 3. Persisting in the judgment that the nativity is still future after it has occurred produces a false temporal judgment. -/
theorem future_tense_after_the_nativity_is_false
    {T : Type}
    (born alreadyBelievesFuture futureTrue : T → Prop)
    (later : T)
    (event : born later)
    (judgment : alreadyBelievesFuture later)
    (tense : ∀ t, born t → ¬ futureTrue t) :
    alreadyBelievesFuture later ∧ ¬ futureTrue later := ⟨judgment, tense later event⟩

/-- II-II.1.3, arg. 4. The sacramental objection considers a sensible appearance of bread in a case where the consecration has failed. -/
theorem an_unconsecrated_instance_challenges_an_unqualified_claim
    {S : Type}
    (appearance presence : S → Prop)
    (instanceOfBread : S)
    (appearanceGiven : appearance instanceOfBread)
    (failure : ¬ presence instanceOfBread) :
    ¬ (∀ x, appearance x → presence x) := fun h => failure (h instanceOfBread appearanceGiven)

/-- II-II.1.3, s. c.. A virtue of intellect perfects the power in respect of its good, and the intellect’s good is truth. -/
theorem truth_as_intellectual_good_excludes_falsehood
    {C : Type}
    (assentedInFaith perfectIntellect trueOf : C → Prop)
    (p : C)
    (assent : assentedInFaith p)
    (virtue : ∀ x, assentedInFaith x → perfectIntellect x)
    (good : ∀ x, perfectIntellect x → trueOf x) :
    trueOf p := good p (virtue p assent)

/-- II-II.1.3, ad 1. An undelivered outcome by itself leaves untouched the promise concerning perseverance in the aid of grace. -/
theorem hope_in_help_does_not_assert_unconditional_attainment
    {A : Type}
    (perseveres attains : A → Prop)
    (person : A)
    (promise : ∀ x, perseveres x → attains x)
    (shortfall : ¬ attains person) :
    ¬ perseveres person := fun h => shortfall (promise person h)

/-- II-II.1.3, ad 2. An event can admit an alternative considered in itself while every case preserving the fixed foreknowledge agrees on its occurrence. -/
theorem infallibility_is_relative_to_divine_foreknowledge
    {W : Type}
    (keepsForeknowledge occurs : W → Prop)
    (alternative : W)
    (contingency : ¬ occurs alternative)
    (infallibility : ∀ w, keepsForeknowledge w → occurs w) :
    ¬ keepsForeknowledge alternative ∧ ¬ (∀ w, occurs w) := ⟨fun h => contingency (infallibility alternative h), fun h => contingency (h alternative)⟩

/-- II-II.1.3, ad 3. The believer’s conjecture about a date need not itself have the formal ground of the faith it accompanies. -/
theorem a_false_date_is_excluded_from_the_ground_of_faith
    {C G : Type}
    (believed trueOf : C → Prop)
    (ground : C → G)
    (firstTruth : G)
    (dating : C)
    (authority : ∀ p, believed p → ground p = firstTruth)
    (veracity : ∀ p, ground p = firstTruth → trueOf p)
    (mistakenDate : ¬ trueOf dating) :
    ¬ believed dating := Aquinas.ObjectOfFaith.faith_excludes_false believed trueOf ground firstTruth authority veracity dating mistakenDate

/-- II-II.1.3, ad 4. Failure of presence in one instance is compatible with the doctrine about every validly consecrated instance. -/
theorem the_sacramental_claim_is_conditioned_on_valid_consecration
    {S : Type}
    (consecrated presence : S → Prop)
    (instanceOfBread : S)
    (doctrine : ∀ x, consecrated x → presence x)
    (failure : ¬ presence instanceOfBread) :
    ¬ consecrated instanceOfBread ∧ (∀ x, consecrated x → presence x) := ⟨fun h => failure (doctrine instanceOfBread h), doctrine⟩

end Aquinas.FaithObjectsDisputed
