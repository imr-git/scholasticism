import Scholasticism.Aquinas.MoralIgnorance
import Scholasticism.Aquinas.DirectAgencyObedienceAndTheMeaningOfHandingOver

namespace Aquinas.TheDistinctAgentsAndEpistemicConditionsInTheAccounts

/-- III.47.4, arg. 1. The objection appeals to limiting personal wrongdoing. It needs the premise that a sequence strictly enlarging the set of participants is less fitting by that fact alone. This is a criterion proposed in the dispute, without imputing guilt by membership of a people. -/
theorem minimizing_the_number_of_participants_would_favor_excluding_additional_actors_if_that_were_the_only_consideration
    {P : Type}
    (early expanded : P → Prop)
    (extra : P)
    (inclusion : ∀ p, early p → expanded p)
    (additional : expanded extra ∧ ¬ early extra) :
    (∀ p, early p → expanded p) ∧ ¬ (∀ p, expanded p → early p) := ⟨inclusion,fun reverse => additional.2 (reverse _ additional.1)⟩

/-- III.47.4, ad 1. Aquinas appeals to Christ’s prayer of pardon. If two individual agents fall within its specified scope, it can embrace both irrespective of origin. This reading does not claim actual forgiveness of every individual without condition. -/
theorem a_petition_for_persecutors_as_such_can_include_beneficiaries_from_more_than_one_people
    {P G : Type}
    (one another : P)
    (origin : P → G)
    (involved prayedFor : P → Prop)
    (persons : involved one ∧ involved another)
    (peoples : origin one ≠ origin another)
    (prayer : ∀ p, involved p → prayedFor p) :
    (prayedFor one ∧ prayedFor another) ∧ ¬ (∀ p q, prayedFor p → prayedFor q → origin p = origin q) := by
  have first := prayer _ persons.1
  have second := prayer _ persons.2
  exact ⟨⟨first,second⟩,fun same => peoples (same _ _ first second)⟩

/-- III.47.4, arg. 2. The objection starts from the persons performing the older sacrificial rite and seeks to infer who could take part in its fulfillment. That conclusion requires classifying every participant in the later event under the earlier priestly role. -/
theorem limiting_the_earlier_ritual_officiants_does_not_by_itself_identify_every_later_participant_as_an_officiant
    {P : Type}
    (actor : P)
    (eligibleOfficiant laterParticipant : P → Prop)
    (restricted : ¬ eligibleOfficiant actor)
    (transfers : ∀ p, laterParticipant p → eligibleOfficiant p) :
    ¬ laterParticipant actor := fun h => restricted (transfers _ h)

/-- III.47.4, ad 2. The reply locates sacrifice in voluntary self-offering through charity. A wrongful act by someone else can concern the same occurrence without becoming an offering by that agent. This separates the one who offers from the one described as inflicting the harm. -/
theorem the_act_of_sacrificial_self_offering_and_a_wrongful_act_directed_at_the_sufferer_have_different_moral_subjects
    {P E : Type}
    (christ other : P)
    (passion : E)
    (actsAt offersFromCharity : P → E → Prop)
    (offered : offersFromCharity christ passion)
    (actor : actsAt other passion)
    (wrongMotive : ¬ offersFromCharity other passion) :
    christ ≠ other ∧ ¬ (∀ p, actsAt p passion → offersFromCharity p passion) := ⟨fun eq => wrongMotive (eq ▸ offered),fun all => wrongMotive (all _ actor)⟩

/-- III.47.4, arg. 3. The objection opposes a sanction in Leviticus to the reported lack of authority in John 18. A contradiction follows if the presence of that sanction entails current jurisdiction in the very court concerned. That extra historical premise is precisely what the reply questions. -/
theorem a_penalty_in_a_norm_and_authority_to_impose_it_at_a_given_time_are_distinct_requirements
    {C : Type}
    (forum : C)
    (penaltyInText currentlyAuthorized : C → Prop)
    (leviticus : penaltyInText forum)
    (john : ¬ currentlyAuthorized forum) :
    ¬ (∀ c, penaltyInText c → currentlyAuthorized c) := fun rule => john (rule _ leviticus)

/-- III.47.4, ad 3. Aquinas records several interpretations of John 18:31: the feast, the status of a political charge, the manner of punishment, and Roman restriction on local jurisdiction. He prefers the last. The proof exhibits the compatibility of the last reading with a sanction in the older text. The historical jurisdiction is a premise of the reading. -/
theorem retaining_a_rule_in_a_legal_text_is_compatible_with_a_restriction_on_the_forums_current_jurisdiction
    {C : Type}
    (localForum : C)
    (inheritedRule authorityRestricted mayExercise : C → Prop)
    (text : inheritedRule localForum)
    (romanReading : authorityRestricted localForum)
    (restriction : ∀ c, authorityRestricted c → ¬ mayExercise c) :
    (inheritedRule localForum ∧ ¬ mayExercise localForum) ∧ ¬ (∀ c, inheritedRule c → mayExercise c) := by
  have limited := restriction _ romanReading
  exact ⟨⟨text,limited⟩,fun rule => limited (rule _ text)⟩

/-- III.47.4, s. c.. Matthew 20 distinguishes those who hand over and those to whom the Son is handed. A specified public transfer can include representatives of more than one origin. The positive claim identifies particular roles. -/
theorem matthews_prediction_distinguishes_the_recipients_of_the_handover_from_those_delivering
    {P : Type}
    (first second : P)
    (deliversTo : P → P → Prop)
    (gentile : P → Prop)
    (matthew : deliversTo first second)
    (recipient : gentile second) :
    ∃ p q, deliversTo p q ∧ gentile q := ⟨first,second,matthew,recipient⟩

/-- III.47.5, arg. 1. The objection draws on Jerome’s reading of Matthew 21 and Psalm 2. Taking the speech about the heir as recognition yields an instance among the tenants. Applying it to historical hearers and deciding which kind of sonship was known are further hermeneutical judgments. -/
theorem recognition_of_the_heir_in_the_vineyard_parable_is_an_attribution_to_its_tenants
    {P : Type}
    (tenant : P)
    (identifiesHeir recognizesPromisedOne : P → Prop)
    (parable : identifiesHeir tenant)
    (reading : ∀ p, identifiesHeir p → recognizesPromisedOne p) :
    ∃ p, identifiesHeir p ∧ recognizesPromisedOne p := ⟨tenant,parable,reading _ parable⟩

/-- III.47.5, ad 1. Aquinas first distinguishes singular grace from sonship by nature. He also allows calling the truth evident from signs even when the observer refuses assent. Evidence present to a specified person then differs from actual knowledge through assent. The conditional ascribes no mental state to a population. -/
theorem the_title_son_may_be_attested_by_signs_without_the_observer_assenting_to_natural_sonship
    {P : Type}
    (hearer : P)
    (hasSigns assents knowsNaturalSonship : P → Prop)
    (evidence : hasSigns hearer)
    (refusal : ¬ assents hearer)
    (knowledge : ∀ p, knowsNaturalSonship p → assents p) :
    (hasSigns hearer ∧ ¬ knowsNaturalSonship hearer) ∧ ¬ (∀ p, hasSigns p → knowsNaturalSonship p) := by
  have absence := fun (h : knowsNaturalSonship hearer) => refusal (knowledge _ h)
  exact ⟨⟨evidence,absence⟩,fun all => absence (all _ evidence)⟩

/-- III.47.5, arg. 2. The objector construes seeing in John 15 as knowing the Son and Father. If seeing the works entailed knowing divine sonship, that particular epistemic conclusion would follow. The reply distinguishes seeing works from accepting their significance. -/
theorem johns_statement_about_seeing_would_imply_knowledge_of_a_named_truth_only_if_the_objects_coincided
    {P : Type}
    (witness : P)
    (seesWorks knowsSonship : P → Prop)
    (john : seesWorks witness)
    (implication : ∀ p, seesWorks p → knowsSonship p) :
    knowsSonship witness := implication _ john

/-- III.47.5, ad 2. The reply reads John 15:24 in its immediate setting of unprecedented works. A witness can see those works while rejecting the conclusion to which they point. The case distinguishes what was observed from what was believed. -/
theorem seeing_a_work_and_rejecting_its_significance_can_coexist_under_the_reading_of_john
    {P : Type}
    (observer : P)
    (seesWorks refusesAssent assents : P → Prop)
    (works : seesWorks observer)
    (rejection : refusesAssent observer)
    (incompatibility : ∀ p, refusesAssent p → ¬ assents p) :
    (seesWorks observer ∧ ¬ assents observer) ∧ ¬ (∀ p, seesWorks p → assents p) := by
  have missing := incompatibility _ rejection
  exact ⟨⟨works,missing⟩,fun rule => missing (rule _ works)⟩

/-- III.47.5, arg. 3. The objection cites the Ephesian image of damaging a written imperial command and presumes ignorance would excuse the offender. If all ignorance exempts from a proposed responsibility, responsibility excludes ignorance. The general exemption is tested in the reply. -/
theorem inferring_actual_knowledge_from_punishability_requires_an_unrestricted_excuse_for_ignorance
    {P : Type}
    (actor : P)
    (ignorant responsible : P → Prop)
    (judgment : responsible actor)
    (excuse : ∀ p, ignorant p → ¬ responsible p) :
    ¬ ignorant actor := fun h => excuse _ h judgment

/-- III.47.5, ad 3. The reply calls ignorance sought in order to continue an act affected ignorance. The earlier I–II.76.4 theorem excludes mitigation on the ground of a diminished will under those conditions. The logical result is conditional on an individual decision; a shared origin establishes none of these premises. -/
theorem the_choice_to_avoid_knowing_removes_a_condition_of_mitigation_by_ignorance
    {A : Type}
    (act : A)
    (choosesIgnorance diminishedWill mitigated : A → Prop)
    (choice : choosesIgnorance act)
    (evasion : ∀ a, choosesIgnorance a → ¬ diminishedWill a)
    (relief : ∀ a, mitigated a → diminishedWill a) :
    choosesIgnorance act ∧ ¬ mitigated act := ⟨choice,Aquinas.MoralIgnorance.sought_ignorance_does_not_mitigate_as_an_involuntary_defect choosesIgnorance diminishedWill mitigated act choice evasion relief⟩

/-- III.47.5, s. c.. The counterauthority joins 1 Corinthians 2:8, Acts 3:17 and the prayer in Luke 23:34. Paul’s counterfactual supports a modus tollens for the stipulated persons and the particular object of knowledge. It leaves open other knowledge and different circumstances of individuals. -/
theorem pauls_counterfactual_and_the_reported_act_exclude_one_specified_kind_of_knowledge
    {P : Type}
    (actor : P)
    (recognizedLordOfGlory participated : P → Prop)
    (paul : ∀ p, recognizedLordOfGlory p → ¬ participated p)
    (occurrence : participated actor) :
    ¬ recognizedLordOfGlory actor := fun h => paul _ h occurrence

/-- III.47.6, arg. 1. The objection takes the prayer for forgiveness in Luke 23 as evidence of ignorance. Under the proposed rule that an excuse counts against the severest verdict, one particular excused person supplies a limit. Who is within the prayer is a further question. -/
theorem a_prayer_invoking_an_excuse_for_a_person_would_preclude_the_unmitigated_verdict_on_the_proposed_rule
    {P : Type}
    (recipient : P)
    (excused unmitigated : P → Prop)
    (appeal : excused recipient)
    (mitigation : ∀ p, excused p → ¬ unmitigated p) :
    ¬ unmitigated recipient := mitigation _ appeal

/-- III.47.6, ad 1. Aquinas restricts the excuse invoked by the objector to some participants, while attributing sought ignorance to certain leaders. Under the proposed descriptions one case may have the excuse and another lack it. No membership category by itself supplies either description. -/
theorem limiting_a_claim_of_mitigating_ignorance_to_some_agents_blocks_its_extension_to_all_agents
    {P : Type}
    (first second : P)
    (participated excused soughtIgnorance : P → Prop)
    (one : participated first ∧ excused first)
    (two : participated second ∧ soughtIgnorance second)
    (limit : ∀ p, soughtIgnorance p → ¬ excused p) :
    (∃ p, participated p ∧ excused p) ∧ ¬ (∀ p, participated p → excused p) := ⟨⟨first,one⟩,fun all => limit _ two.2 (all _ two.1)⟩

/-- III.47.6, arg. 2. John 19 compares Pilate’s fault with that of the person who handed Christ over to him. Identifying that party as Judas yields the objection’s conclusion but is an additional premise concerning whom the pronoun designates. -/
theorem the_comparative_word_in_john_19_does_not_name_judas_without_an_identification_of_the_immediate_agent
    {P : Type}
    (named judas pilate : P)
    (greater : P → P → Prop)
    (saying : greater named pilate)
    (identification : named = judas) :
    greater judas pilate := identification ▸ saying

/-- III.47.6, ad 2. Aquinas distinguishes Judas handing Jesus to the chief priests from the authorities handing him to Pilate. If the target of each immediate handing over is fixed, these different targets exclude identifying the two acts. This accounts for the immediate reference without a universal judgment about anyone’s fault. -/
theorem the_person_who_hands_someone_to_an_intermediary_need_not_be_the_direct_donor_to_the_final_recipient
    {A P : Type}
    (first next : A)
    (leaders pilate : P)
    (recipient : A → P)
    (judas : recipient first = leaders)
    (john : recipient next = pilate)
    (different : leaders ≠ pilate) :
    first ≠ next := fun eq => different (judas.symm.trans ((congrArg recipient eq).trans john))

/-- III.47.6, arg. 3. The objection invokes Aristotle on suffering an injustice willingly. Its inference needs the premise that willingness regarding what is undergone amounts to willingness regarding what the agent does in acting unjustly. The reply differentiates those objects and adds duties to others. -/
theorem consent_to_the_event_would_exclude_an_injustice_only_if_it_were_consent_to_the_agents_wrongful_act
    {A : Type}
    (event : A)
    (acceptsEvent consentsToWrong suffersInjustice : A → Prop)
    (voluntary : acceptsEvent event)
    (transfer : ∀ a, acceptsEvent a → consentsToWrong a)
    (aristotle : ∀ a, consentsToWrong a → ¬ suffersInjustice a) :
    ¬ suffersInjustice event := aristotle _ (transfer _ voluntary)

/-- III.47.6, ad 3. Aquinas distinguishes the Passion willed by Christ and God from the unjust action of another person. Lombard I.48 supplies the formal distinction between willing the redemptive end and willing the fault. The reply also observes that obligations can concern the common good and God. Historical culpability is not a premise of this deduction. -/
theorem willing_the_redemptive_event_does_not_consist_in_consent_to_the_wrongful_act_that_produces_it
    {A : Type}
    (passion wrong : A)
    (occurs wills prevents authors permits : A → Prop)
    (redemption : wills passion)
    (offense : occurs wrong)
    (notAuthor : ¬ authors wrong)
    (positive : ∀ a, wills a → authors a)
    (prevention : ∀ a, prevents a → ¬ occurs a)
    (permission : permits wrong) :
    (wills passion ∧ ¬ wills wrong) ∧ passion ≠ wrong := by
  have master := Lombard.willing_the_redemptive_passion_does_not_include_willing_the_culpable_act passion wrong occurs wills prevents authors permits redemption offense notAuthor positive prevention permission
  exact ⟨⟨master.1,master.2.1⟩,master.2.2⟩

/-- III.47.6, s. c.. The counterauthority on Matthew 23 distinguishes the dignity of the victim in the act then under discussion. Under a rule comparing objective gravity by the person against whom the act is directed, a difference can follow in that respect. The later judgment about an agent’s knowledge does not follow from this premise alone. -/
theorem the_comparison_ascribed_to_chrysostom_uses_the_dignity_of_the_person_as_its_ground
    {A P : Type}
    (first next : A)
    (one other : P)
    (against : A → P → Prop)
    (rankedAbove : P → P → Prop)
    (graverInObject : A → A → Prop)
    (acts : against first one ∧ against next other)
    (dignity : rankedAbove one other)
    (rule : ∀ a b p q, against a p → against b q → rankedAbove p q → graverInObject a b) :
    graverInObject first next := rule _ _ _ _ acts.1 acts.2 dignity

end Aquinas.TheDistinctAgentsAndEpistemicConditionsInTheAccounts
