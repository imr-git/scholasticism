import Scholasticism.Aquinas.NatureOfProphecy
import Scholasticism.Aquinas.BetrothalMutualConsentAndTheEducationOfTheChild

namespace Aquinas.PredestinationAssentAndTheAngelicMessenger

/-- III.30.1, arg. 1. The objector combines a gloss on predestination with the purpose of asking for consent. Reading without our choice as without any assent imports the claim that every consenting choice causes the fulfillment. -/
theorem excluding_human_causation_excludes_a_request_for_assent_only_if_assent_is_the_cause_of_fulfillment
    {E : Type}
    (consents causes : E → Prop)
    (choice : E)
    (divineInitiative : ¬ causes choice)
    (identification : ∀ e, consents e → causes e) :
    ¬ consents choice := fun yes => divineInitiative (identification _ yes)

/-- III.30.1, ad 1. Aquinas qualifies the gloss with two participles, causante and consentiente. Mary’s willing answer supplies an instance of assent, while the divine initiative excludes that will as the cause determining fulfillment. The case separates the two kinds of participation. -/
theorem a_consenting_will_can_take_part_in_a_predestined_event_without_being_its_causing_principle
    {E : Type}
    (responds assents determines : E → Prop)
    (fiat : E)
    (answer : responds fiat)
    (voluntary : ∀ e, responds e → assents e)
    (predestined : ¬ determines fiat) :
    (assents fiat ∧ ¬ determines fiat) ∧ ¬ (∀ e, assents e → determines e) := by
  have assent := voluntary _ answer
  exact ⟨⟨assent,predestined⟩,fun all => predestined (all _ assent)⟩

/-- III.30.1, arg. 2. The argument from Romans 3 concerns the object already believed. To exclude the need for the message to Mary one must identify the proposition she accepted with the further proposition the angel announced. -/
theorem antecedent_faith_in_the_incarnation_makes_instruction_redundant_only_for_the_identical_proposition
    {P : Type}
    (known needsInstruction : P → Prop)
    (incarnation announcement : P)
    (faith : known incarnation)
    (sufficiency : ∀ p, known p → ¬ needsInstruction p)
    (identityOfObjects : incarnation = announcement) :
    ¬ needsInstruction announcement := identityOfObjects ▸ sufficiency _ faith

/-- III.30.1, ad 2. The reply distinguishes two objects of knowledge, that the Incarnation would occur and that Mary would herself conceive. The earlier account of selective disclosure establishes why receiving the former gives no general entitlement to every fact known to the revealer. -/
theorem one_may_believe_the_incarnation_while_still_needing_to_be_told_of_ones_own_part_in_it
    {P : Type}
    (teacher disclosed known : P → Prop)
    (incarnation marysPart : P)
    (faith : disclosed incarnation)
    (humility : ¬ disclosed marysPart)
    (divineKnowledge : teacher marysPart)
    (instruction : ∀ p, known p ↔ disclosed p) :
    (known incarnation ∧ ¬ known marysPart) ∧ ¬ (∀ p, teacher p → known p) := by
  have selective := Aquinas.NatureOfProphecy.receiving_one_disclosure_does_not_give_all_the_contents_of_its_source teacher disclosed known incarnation marysPart faith humility divineKnowledge instruction
  exact ⟨⟨selective.1,fun already => humility ((instruction _).1 already)⟩,selective.2⟩

/-- III.30.1, arg. 3. The objector moves from Christ’s formation in the soul in Galatians 4 to his bodily conception. A shared description supports the negative conclusion only on the premise that the two forms of conception require exactly the same kind of prior announcement. -/
theorem pauls_analogy_of_spiritual_formation_excludes_a_personal_message_only_if_the_analogy_preserves_that_feature
    {E : Type}
    (personalMessage : E → Prop)
    (inSoul inBody : E)
    (spiritual : ¬ personalMessage inSoul)
    (transfer : personalMessage inBody → personalMessage inSoul) :
    ¬ personalMessage inBody := fun h => spiritual (transfer h)

/-- III.30.1, ad 3. Romans 10 gives a real antecedent announcement for spiritual conception through faith. Aquinas distinguishes knowing the accepted faith to be true from knowing with certainty one’s own possession of grace. The analogous preaching therefore need not yield this personal certainty. -/
theorem the_truth_received_from_preaching_and_the_certainty_of_ones_own_grace_are_different_objects
    {P : Type}
    (heard believes knowsFaith knowsGrace : P → Prop)
    (hearer : P)
    (hearing : heard hearer)
    (preaching : ∀ p, heard p → believes p)
    (assent : ∀ p, believes p → knowsFaith p)
    (personal : ¬ knowsGrace hearer) :
    (believes hearer ∧ knowsFaith hearer) ∧ ¬ (∀ p, knowsFaith p → knowsGrace p) := by
  have faith := preaching _ hearing
  have truth := assent _ faith
  exact ⟨⟨faith,truth⟩,fun all => personal (all _ truth)⟩

/-- III.30.1, s. c.. Luke 1:31 puts the conception and birth in the future of the address. A message delivered at a time earlier than the birth supplies a witness to a prior announcement. -/
theorem lukes_report_of_the_words_to_mary_establishes_an_announcement_before_the_reported_birth
    {T : Type}
    (earlier : T → T → Prop)
    (announced : T → Prop)
    (greeting birth : T)
    (luke : announced greeting)
    (futureTense : earlier greeting birth) :
    ∃ t, announced t ∧ earlier t birth := ⟨greeting,luke,futureTense⟩

/-- III.30.2, arg. 1. Dionysius’s highest angels receive illumination immediately. The objection transfers their mode of instruction to Mary because of her superior dignity. Its premise is that the order of dignity controls the order of receiving knowledge. -/
theorem marys_election_would_imply_immediate_angelic_knowledge_only_if_dignity_determined_the_mode_of_every_revelation
    {P : Type}
    (outranks immediate : P → Prop)
    (mary : P)
    (election : outranks mary)
    (transfer : ∀ p, outranks p → immediate p) :
    immediate mary := transfer _ election

/-- III.30.2, ad 1. Aquinas distinguishes the dignity of Mary’s vocation from the condition of her present knowledge. A person exceeding another in dignity can still receive instruction compatible with her wayfaring state; the text distinguishes Christ as already a comprehensor. -/
theorem the_dignity_of_the_one_chosen_and_the_knowledge_proper_to_the_wayfarer_order_different_things
    {P : Type}
    (dignity wayfarer comprehensor canBeTaught : P → Prop)
    (mary christ : P)
    (mother : dignity mary ∧ wayfarer mary ∧ ¬ comprehensor mary)
    (son : comprehensor christ)
    (condition : ∀ p, wayfarer p → ¬ comprehensor p → canBeTaught p) :
    (dignity mary ∧ canBeTaught mary) ∧ comprehensor christ := ⟨⟨mother.1,condition _ mother.2.1 mother.2.2⟩,son⟩

/-- III.30.2, arg. 2. The objector generalizes the instruction in 1 Corinthians 14 about the assembly to all divine instruction given a married woman. Under that wider rule the angel’s instruction to Joseph becomes available as a supposed route to Mary. -/
theorem instructions_about_learning_in_the_assembly_apply_to_this_announcement_only_under_a_universal_mediation_rule
    {P : Type}
    (spouseRecipient learnsThroughHusband : P → Prop)
    (mary : P)
    (recipient : spouseRecipient mary)
    (broadRule : ∀ p, spouseRecipient p → learnsThroughHusband p) :
    learnsThroughHusband mary := broadRule _ recipient

/-- III.30.2, ad 2. Mary heard the message before conception; Joseph learned afterward. An explanation of the earlier instruction by a report learned only afterward would reverse this order. The sermon transmitted under Augustine supplies the reply’s wider claim of an exception. -/
theorem the_sequence_of_the_two_announcements_precludes_josephs_later_instruction_from_being_the_source_of_marys_earlier_one
    {T : Type}
    (before : T → T → Prop)
    (maryMessage conception josephMessage : T)
    (luke : before maryMessage conception)
    (matthew : before conception josephMessage)
    (trans : ∀ x y z, before x y → before y z → before x z)
    (asym : ∀ x y, before x y → ¬ before y x) :
    before maryMessage josephMessage ∧ ¬ before josephMessage maryMessage := by
  have order := trans _ _ _ luke matthew
  exact ⟨order,asym _ _ order⟩

/-- III.30.2, arg. 3. The objection treats the angels’ further question in Isaiah 63 as evidence that they lacked knowledge of the entire Incarnation. Prohibiting proclamation follows if the message itself is unknown. The premise that unknown reasons amount to an unknown message is the disputed addition. -/
theorem a_messengers_requirement_to_know_the_message_does_not_itself_demand_comprehension_of_every_reason
    {P : Type}
    (knows canAnnounce : P → Prop)
    (mystery : P)
    (ignorance : ¬ knows mystery)
    (qualified : ∀ p, canAnnounce p → knows p) :
    ¬ canAnnounce mystery := fun allowed => ignorance (qualified _ allowed)

/-- III.30.2, ad 3. Aquinas cites Dionysius and Maximus to distinguish knowledge of the event from complete penetration of the manner of the union. The message can be transmitted while one of the reasons known to God remains undisclosed. -/
theorem the_announcer_can_know_what_will_occur_while_still_asking_how_the_mystery_is_accomplished
    {P : Type}
    (divine disclosed known announce : P → Prop)
    (event manner : P)
    (instruction : disclosed event)
    (limit : ¬ disclosed manner)
    (source : divine manner)
    (acquisition : ∀ p, known p ↔ disclosed p)
    (commission : ∀ p, known p → announce p) :
    (announce event ∧ ¬ known manner) ∧ ¬ (∀ p, divine p → known p) := by
  have prior := Aquinas.NatureOfProphecy.receiving_one_disclosure_does_not_give_all_the_contents_of_its_source divine disclosed known event manner instruction limit source acquisition
  exact ⟨⟨commission _ prior.1,fun found => limit ((acquisition _).1 found)⟩,prior.2⟩

/-- III.30.2, arg. 4. If the greatest message must be assigned to a member of the highest angelic order, an archangel outside that order cannot be its fitting messenger. Aquinas’s reply questions the unrestricted comparison class. -/
theorem the_gravity_of_the_message_excludes_gabriel_only_given_the_requirement_of_the_highest_order_absolutely
    {P : Type}
    (suitable highest : P → Prop)
    (gabriel : P)
    (archangel : ¬ highest gabriel)
    (hierarchy : ∀ p, suitable p → highest p) :
    ¬ suitable gabriel := fun yes => archangel (hierarchy _ yes)

/-- III.30.2, ad 4. Aquinas reads Gregory’s superlative relative to the class in which Gabriel serves and reports his primacy within that class as credible. A member who ranks at least as high as all of that class can still fall below someone outside it. -/
theorem standing_highest_among_archangels_does_not_entail_standing_highest_among_all_angelic_orders
    {P : Type}
    (archangel : P → Prop)
    (atLeast : P → P → Prop)
    (gabriel higher : P)
    (order : archangel gabriel)
    (within : ∀ p, archangel p → atLeast gabriel p)
    (other : ¬ atLeast gabriel higher) :
    (archangel gabriel ∧ (∀ p, archangel p → atLeast gabriel p)) ∧ ¬ (∀ p, atLeast gabriel p) := ⟨⟨order,within⟩,fun all => other (all higher)⟩

/-- III.30.2, s. c.. Luke names Gabriel and describes him as sent by God. The conjunction of divine sending and delivery to Mary yields the mediated mission used in the article’s principal answer. -/
theorem lukes_identification_of_gabriel_supplies_the_messenger_in_the_report_of_divine_sending
    {P : Type}
    (sentToMary sentByGod : P → Prop)
    (gabriel : P)
    (heaven : sentByGod gabriel)
    (recipient : sentToMary gabriel) :
    ∃ p, sentByGod p ∧ sentToMary p := ⟨gabriel,heaven,recipient⟩

end Aquinas.PredestinationAssentAndTheAngelicMessenger
