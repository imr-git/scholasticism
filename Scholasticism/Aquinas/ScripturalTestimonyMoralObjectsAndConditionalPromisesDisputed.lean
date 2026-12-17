import Scholasticism.Aquinas.FalseSignificationAndThreeDivisionsOfLyingDisputed
import Scholasticism.Aquinas.ScripturalSenses

namespace Aquinas.ScripturalTestimonyMoralObjectsAndConditionalPromisesDisputed

/-- II-II.110.3, arg. 1. The objection infers a false report from different words attributed to the same speaker. That inference would need each meaning to have a unique verbal expression. -/
theorem differences_in_the_evangelists_wording_entail_different_meanings_only_given_an_additional_assumption
    {W T : Type}
    (meaning : W → T)
    (first second : W)
    (differentWords : first ≠ second)
    (uniqueness : ∀ a b, meaning a = meaning b → a = b) :
    meaning first ≠ meaning second := fun h => differentWords (uniqueness first second h)

/-- II-II.110.3, arg. 2. The objection reads the houses in Exodus 1 as reward for a lie. Its inference against universal fault requires the identification of the particular act rewarded, which the reply disputes. -/
theorem the_argument_from_the_midwives_reward_requires_that_the_disputed_act_itself_was_rewarded
    {A : Type}
    (lie sinful receivesReward : A → Prop)
    (act : A)
    (falsehood : lie act)
    (disputedAttribution : receivesReward act)
    (rule : ∀ a, sinful a → ¬ receivesReward a) :
    ¬ (∀ a, lie a → sinful a) := fun h => rule act (h act falsehood) disputedAttribution

/-- II-II.110.3, arg. 3. The objection invokes stories about Abraham, Jacob and Judith as a guide to conduct. A conclusion about a particular deed depends on which feature of the person or action is offered for imitation. -/
theorem praise_of_a_biblical_person_would_commend_every_reported_deed_only_under_a_universal_restriction
    {P A : Type}
    (commended : P → Prop)
    (did : P → A → Prop)
    (exemplary : A → Prop)
    (person : P)
    (deed : A)
    (praise : commended person)
    (attribution : did person deed)
    (unrestricted : ∀ p a, commended p → did p a → exemplary a) :
    exemplary deed := unrestricted person deed praise attribution

/-- II-II.110.3, arg. 4. The objection appeals to avoiding a greater harm by accepting a lesser one. The conclusion about moral permission requires a rule allowing a choice solely on that comparative basis. -/
theorem comparing_two_harms_does_not_yet_supply_the_objectors_rule_of_permission
    {A : Type}
    (harm : A → Nat)
    (permissible : A → Prop)
    (act alternative : A)
    (comparison : harm act < harm alternative)
    (selection : ∀ a b, harm a < harm b → permissible a) :
    permissible act := selection act alternative comparison

/-- II-II.110.3, arg. 5. The objection cites Isidore on withdrawing from an evil promise. The example defeats the blanket duty to perform every promised act, while the question about a lie at the original time remains. -/
theorem a_promised_act_that_should_be_omitted_challenges_any_unconditional_rule_to_perform_every_promise
    {A : Type}
    (promised obligatory : A → Prop)
    (wrongful : A)
    (undertaking : promised wrongful)
    (notOwed : ¬ obligatory wrongful) :
    ¬ (∀ a, promised a → obligatory a) := fun h => notOwed (h wrongful undertaking)

/-- II-II.110.3, arg. 6. The objection cites speech for amusement and scriptural hyperbole. Its first example tests whether the actual effect upon a hearer is necessary for fault. -/
theorem an_unbelieved_joke_would_be_exempt_if_actual_deception_were_necessary_for_fault
    {A : Type}
    (deceives culpable : A → Prop)
    (joke : A)
    (noDeception : ¬ deceives joke)
    (necessity : ∀ a, culpable a → deceives a) :
    ¬ culpable joke := fun h => noDeception (necessity joke h)

/-- II-II.110.3, s. c.. The contrary cites Sirach 7 as a universal prohibition of willing to lie. Its use presupposes that a case actually falls under the description of a lie. -/
theorem sirachs_prohibition_reaches_each_instance_under_the_universal_reading_cited
    {A : Type}
    (lies shouldBeWilled : A → Prop)
    (act : A)
    (sirach : ∀ a, lies a → ¬ shouldBeWilled a)
    (instanceOfLie : lies act) :
    ¬ shouldBeWilled act := sirach act instanceOfLie

/-- II-II.110.3, ad 1. Augustine’s reading of the evangelists distinguishes words from their communicated sense. If both reports convey the meaning of the event, exact repetition is unnecessary for accuracy. This conditional result does not establish agreement between particular passages. -/
theorem different_words_reporting_the_same_meaning_can_be_equally_accurate
    {W T : Type}
    (meaning : W → T)
    (first second : W)
    (eventMeaning : T)
    (wording : first ≠ second)
    (firstReport : meaning first = eventMeaning)
    (sameMeaning : meaning second = meaning first) :
    first ≠ second ∧ meaning first = eventMeaning ∧ meaning second = eventMeaning := ⟨wording,firstReport,sameMeaning.trans firstReport⟩

/-- II-II.110.3, ad 2. Aquinas reads Exodus 1 as naming the fear of God and benevolence of the midwives. He assigns the reward to this earlier disposition. The model keeps the assigned grounds explicit. -/
theorem the_reward_of_the_midwives_can_be_attributed_to_their_fear_of_god_without_being_a_reward_for_the_lie
    {G : Type}
    (groundsReward : G → Prop)
    (fearOfGod falseStatement : G)
    (scripturalGround : groundsReward fearOfGod)
    (restriction : ∀ g, groundsReward g → g = fearOfGod)
    (distinct : falseStatement ≠ fearOfGod) :
    groundsReward fearOfGod ∧ ¬ groundsReward falseStatement := ⟨scripturalGround,fun h => distinct (restriction falseStatement h)⟩

/-- II-II.110.3, ad 3. Aquinas presents distinct readings of Abraham’s kinship language, Jacob’s prophetic signification, and the grounds for praising Judith. The proof isolates the last case, distinguishing the concern Aquinas praises from the disputed act. -/
theorem commendation_of_judiths_concern_for_her_people_can_be_specified_without_commending_every_deed
    {G : Type}
    (commended : G → Prop)
    (concern deed : G)
    (nationalGood : commended concern)
    (objectOfPraise : ∀ g, commended g → g = concern)
    (distinct : deed ≠ concern) :
    ∃ g, commended g ∧ ¬ commended deed := ⟨concern,nationalGood,fun h => distinct (objectOfPraise deed h)⟩

/-- II-II.110.3, ad 4. Aquinas answers the argument from the lesser harm by returning to the account of an intrinsically disordered object. The supposition of a benevolent end remains compatible with the exclusion of the whole act from moral goodness on that account. -/
theorem a_benevolent_end_cannot_by_itself_rectify_the_chosen_false_signification
    {A : Type}
    (lie dueSignification goodAct benevolentEnd : A → Prop)
    (act : A)
    (falsehood : lie act)
    (purpose : benevolentEnd act)
    (defect : ∀ a, lie a → ¬ dueSignification a)
    (integrity : ∀ a, goodAct a → dueSignification a) :
    benevolentEnd act ∧ ¬ goodAct act := ⟨purpose,Aquinas.LyingAndSignification.a_good_purpose_cannot_supply_a_missing_due_object lie dueSignification goodAct defect integrity act falsehood⟩

/-- II-II.110.3, ad 5. Aquinas invokes Seneca’s account of conditions implicit in a promise and Paul’s intended visit to Corinth. Sincerity at the time of promising and the continuing duty to perform are separately assessed. An illicit promise supplies a further case in the source. -/
theorem unforeseen_changed_conditions_can_release_a_sincere_promise_without_making_it_a_lie_when_given
    {P : Type}
    (correspondsToIntention lieWhenGiven sameConditions nowDue : P → Prop)
    (promise : P)
    (sincere : correspondsToIntention promise)
    (contraryToMind : ∀ p, lieWhenGiven p → ¬ correspondsToIntention p)
    (changed : ¬ sameConditions promise)
    (conditionalDuty : ∀ p, nowDue p → sameConditions p) :
    ¬ lieWhenGiven promise ∧ ¬ nowDue promise := ⟨fun h => contraryToMind promise h sincere,fun h => changed (conditionalDuty promise h)⟩

/-- II-II.110.3, ad 6. The reply assesses a figure by what it signifies to the intended hearers. The First Part’s example of the divine arm supplies an instance. Operative power is asserted through the expression, while the bodily limb is excluded. This is distinct from the case of the jocose lie. -/
theorem the_literal_sense_of_a_scriptural_figure_can_be_the_intended_spiritual_reality
    {W T : Type}
    (figure : W)
    (power limb : T)
    (intended : W → T)
    (literal : W → T → Prop)
    (meaning : intended figure = power)
    (interpretation : ∀ w t, literal w t ↔ intended w = t)
    (distinct : power ≠ limb) :
    literal figure power ∧ ¬ literal figure limb := Aquinas.ScripturalSenses.the_arm_signifies_operative_power_in_the_literal_sense figure power limb intended literal meaning interpretation distinct

end Aquinas.ScripturalTestimonyMoralObjectsAndConditionalPromisesDisputed
