import Scholasticism.Aquinas.TheTwoCompanionsAndTheSubjectOfThePassion

namespace Aquinas.DirectAgencyObedienceAndTheMeaningOfHandingOver

/-- III.47.1, arg. 1. John 10:18 denies anyone’s taking Christ’s life from him. If that denial covered every direct external cause, his death could have no such cause. The reply restricts taking in the text to taking against the will. -/
theorem the_negative_in_john_excludes_other_agents_only_if_taking_life_is_used_in_one_unrestricted_sense
    {P : Type}
    (takes directlyCauses : P → Prop)
    (john : ∀ p, ¬ takes p)
    (bridge : ∀ p, directlyCauses p → takes p) :
    ¬ (∃ p, directlyCauses p) := fun ⟨p,c⟩ => john p (bridge p c)

/-- III.47.1, ad 1. The text of John excludes taking against Christ’s will. An actual external agent allowed to act may therefore supply a direct cause although compulsion of Christ is excluded. The qualification belongs to the sense of taking. -/
theorem denying_that_life_was_taken_against_the_will_leaves_open_the_external_agents_role
    {P : Type}
    (agent : P)
    (causes againstWill : P → Prop)
    (narrative : causes agent)
    (willing : ∀ p, ¬ againstWill p) :
    (causes agent ∧ ¬ againstWill agent) ∧ ¬ (∀ p, causes p → againstWill p) := ⟨⟨narrative,willing _⟩,fun rule => willing _ (rule _ narrative)⟩

/-- III.47.1, arg. 2. The objection compares Augustine’s account of a usual protracted decline with the final cry reported by Matthew. If every death caused from without showed precisely that ordinary progression and the reported case did not, direct external agency would be excluded. The reply disputes the universal premise. -/
theorem the_unusual_features_of_the_narrative_exclude_ordinary_expectations_only_under_the_objects_generalization
    {E : Type}
    (passion : E)
    (externallyCaused usualCourse : E → Prop)
    (ordinary : ∀ e, externallyCaused e → usualCourse e)
    (narrative : ¬ usualCourse passion) :
    ¬ externallyCaused passion := fun h => narrative (ordinary _ h)

/-- III.47.1, ad 2. Aquinas regards the centurion’s response in Mark and Pilate’s surprise as testimony to the manner and time of death. Treating the observed manner as evidence of willing acceptance provides no inference against the external event itself. The proof tests that distinction in the hearing of the final cry. -/
theorem the_centurions_report_joins_an_external_event_to_the_unusual_manner_of_christs_death
    {E : Type}
    (passion : E)
    (externallyCaused cryAttested takenAsSignOfWillingness : E → Prop)
    (event : externallyCaused passion)
    (mark : cryAttested passion)
    (interpretation : ∀ e, cryAttested e → takenAsSignOfWillingness e) :
    (externallyCaused passion ∧ takenAsSignOfWillingness passion) ∧ ¬ (∀ e, takenAsSignOfWillingness e → ¬ externallyCaused e) := by
  have sign := interpretation _ mark
  exact ⟨⟨event,sign⟩,fun rule => rule _ sign event⟩

/-- III.47.1, arg. 3. Augustine On the Trinity IV describes the departure of Christ’s spirit as willed. If every externally caused event were involuntary for the affected person, willing acceptance would exclude external causation. -/
theorem identifying_all_external_force_with_an_unwilling_patient_would_conflict_with_augustines_voluntary_departure
    {E : Type}
    (passion : E)
    (externallyCaused willing : E → Prop)
    (augustine : willing passion)
    (universal : ∀ e, externallyCaused e → ¬ willing e) :
    ¬ externallyCaused passion := fun e => universal _ e augustine

/-- III.47.1, ad 3. Aquinas distinguishes violence inflicted on the body from willing permission of the Passion. Under this division exterior causation indicates bodily passivity, while permission concerns the willing agent. Their coincidence prevents an inference from bodily passivity to an unwilling choice. -/
theorem external_force_on_the_body_and_voluntary_acceptance_can_belong_to_the_same_event
    {E : Type}
    (passion : E)
    (external bodilyPassive permits willing : E → Prop)
    (cause : external passion)
    (body : ∀ e, external e → bodilyPassive e)
    (permission : permits passion)
    (will : ∀ e, permits e → willing e) :
    (bodilyPassive passion ∧ willing passion) ∧ ¬ (∀ e, bodilyPassive e → ¬ willing e) := by
  have received := body _ cause
  have chosen := will _ permission
  exact ⟨⟨received,chosen⟩,fun all => all _ received chosen⟩

/-- III.47.1, s. c.. Luke 18 as cited predicts an act by others. If its subject is an agent distinct from the one who undergoes it, the attribution is sufficient to exclude the claim that every active subject in the narrative must be the recipient himself. -/
theorem lukes_prediction_assigns_the_action_to_agents_distinguished_from_its_recipient
    {P : Type}
    (agent christ : P)
    (actsUpon : P → P → Prop)
    (luke : actsUpon agent christ)
    (distinguish : agent ≠ christ) :
    (∃ p, actsUpon p christ) ∧ ¬ (∀ p, actsUpon p christ → p = christ) := ⟨⟨agent,luke⟩,fun only => distinguish (only _ luke)⟩

/-- III.47.1, co.. Aquinas uses rain entering through a window. Given a person who can close it but leaves it open, and rain entering from outside, there is scope for attribution through nonprevention without making the person the direct source of the rain. In the Passion he separates voluntary nonprevention and the agents who directly act. -/
theorem the_open_window_example_distinguishes_a_nonpreventing_person_from_the_direct_source_of_the_event
    {P E : Type}
    (occupant : P)
    (rain : E)
    (couldPrevent allows direct indirect : P → E → Prop)
    (capacity : couldPrevent occupant rain)
    (opening : allows occupant rain)
    (naturalSource : ¬ direct occupant rain)
    (omission : ∀ p e, couldPrevent p e → allows p e → indirect p e) :
    (indirect occupant rain ∧ ¬ direct occupant rain) ∧ ¬ (∀ p e, indirect p e → direct p e) := by
  have attributed := omission _ _ capacity opening
  exact ⟨⟨attributed,naturalSource⟩,fun rule => naturalSource (rule _ _ attributed)⟩

/-- III.47.2, arg. 1. The objection says that a command concerning the Passion is not read. If a relevant command were genuinely absent and obedience required it, obedient performance would be excluded. The reply cites John 10 against the negative premise. -/
theorem failure_to_find_a_command_yields_no_obedience_only_if_the_absence_is_established
    {E : Type}
    (passion : E)
    (commanded obedient : E → Prop)
    (absence : ¬ commanded passion)
    (required : ∀ e, obedient e → commanded e) :
    ¬ obedient passion := fun h => absence (required _ h)

/-- III.47.2, ad 1. John 10 connects the received command with laying down and taking up life. Chrysostom explains that receipt of a command does not imply prior waiting for information. Aquinas then distinguishes charity’s moral commands, sacrificial figures and judicial satisfaction. The proof isolates the epistemic point. -/
theorem a_command_to_lay_down_and_resume_life_can_be_fulfilled_without_prior_ignorance_in_the_son
    {P : Type}
    (christ : P)
    (receivesCommand understandsInAdvance learnsOnlyOnHearing : P → Prop)
    (john : receivesCommand christ)
    (known : understandsInAdvance christ)
    (learning : ∀ p, learnsOnlyOnHearing p → ¬ understandsInAdvance p) :
    (receivesCommand christ ∧ ¬ learnsOnlyOnHearing christ) ∧ ¬ (∀ p, receivesCommand p → learnsOnlyOnHearing p) := by
  have free := fun (h : learnsOnlyOnHearing christ) => learning _ h known
  exact ⟨⟨john,free⟩,fun all => free (all _ john)⟩

/-- III.47.2, arg. 2. The objection treats necessitation by the precept as incompatible with willingness. The incompatibility follows if obedience necessarily compels, precisely the premise qualified by the reply. -/
theorem understanding_the_necessity_of_a_command_as_compulsion_would_exclude_free_obedience
    {E : Type}
    (passion : E)
    (obeys compelled willing : E → Prop)
    (necessity : ∀ e, obeys e → compelled e)
    (coercion : ∀ e, compelled e → ¬ willing e)
    (choice : willing passion) :
    ¬ obeys passion := fun h => coercion _ (necessity _ h) choice

/-- III.47.2, ad 2. Aquinas distinguishes the object of natural aversion from the Father’s will freely embraced by reason. Lombard III.17 reads the same cup prayer. His distinction excludes rebellion on the basis of natural recoil, while acceptance supplies the agent’s willing obedience. -/
theorem the_obligation_of_the_precept_and_the_natural_recoil_can_accompany_the_freely_accepted_cup
    {E : Type}
    (passion : E)
    (recoils accepts rebels fulfillsCommand : E → Prop)
    (natural : recoils passion)
    (rational : accepts passion)
    (opposition : ∀ e, rebels e → ¬ accepts e)
    (obedience : ∀ e, accepts e → fulfillsCommand e) :
    (recoils passion ∧ ¬ rebels passion) ∧ fulfillsCommand passion := by
  have master := Lombard.the_prayer_to_remove_the_cup_does_not_reveal_a_rebellious_rational_will passion recoils accepts rebels natural rational opposition
  exact ⟨master.1,obedience _ rational⟩

/-- III.47.2, arg. 3. The objection invokes the priority of charity and Ephesians 5 on the gift made out of love. To infer exclusion of obedience requires a rule assigning an action only to its higher motive. -/
theorem a_higher_virtue_would_exclude_naming_a_lesser_one_only_on_a_rule_of_exclusive_attribution
    {E V : Type}
    (passion : E)
    (charity obedience : V)
    (higher : V → V → Prop)
    (proceedsFrom : E → V → Prop)
    (ephesians : proceedsFrom passion charity)
    (priority : higher charity obedience)
    (exclusion : ∀ e a b, proceedsFrom e a → higher a b → ¬ proceedsFrom e b) :
    ¬ proceedsFrom passion obedience := exclusion _ _ _ ephesians priority

/-- III.47.2, ad 3. The reply locates one act under both virtues. Love of the Father can move the obedient fulfillment of his command, and what the command requires is itself charity. These explanations supply a single counterexample to exclusive attribution. -/
theorem love_of_the_one_who_commands_can_explain_obedience_which_fulfils_a_command_of_love
    {E : Type}
    (passion : E)
    (lovesFather obeys fulfillsLove : E → Prop)
    (charity : lovesFather passion)
    (motive : ∀ e, lovesFather e → obeys e)
    (content : ∀ e, obeys e → fulfillsLove e) :
    (obeys passion ∧ fulfillsLove passion) ∧ ¬ (∀ e, fulfillsLove e → ¬ obeys e) := by
  have act := motive _ charity
  have love := content _ act
  exact ⟨⟨act,love⟩,fun only => only _ love act⟩

/-- III.47.2, s. c.. Philippians 2:8 extends the obedience of Christ to death. This supplies an instance where the death falls under the exercise of obedience, conditional on Aquinas’s reading of Paul’s phrase. -/
theorem philippians_places_the_death_within_the_extent_of_obedience
    {E : Type}
    (passion : E)
    (facedDeath obeyed : E → Prop)
    (philippians : facedDeath passion ∧ obeyed passion) :
    ∃ e, facedDeath e ∧ obeyed e := ⟨passion,philippians⟩

/-- III.47.3, arg. 1. The objection calls it unjust to hand over an innocent person and cites Deuteronomy 32 on the just God. If the act in question entails injustice, that sort of act cannot belong to the Father. The reply distinguishes coerced suffering and a willing offering. -/
theorem deuteronomys_divine_justice_excludes_an_unjust_sense_of_handing_over_the_innocent
    {P : Type}
    (father : P)
    (unjust deliversInThisSense : P → Prop)
    (deuteronomy : ¬ unjust father)
    (cruelty : ∀ p, deliversInThisSense p → unjust p) :
    ¬ deliversInThisSense father := fun h => deuteronomy (cruelty _ h)

/-- III.47.3, ad 1. Aquinas qualifies the objection by the innocent person’s will. The offered Son whose willing response the Father inspires does not meet the condition of being handed over against his will. Thomas then distinguishes severity toward sin and generosity in giving the satisfier. -/
theorem the_cruelty_of_exposing_an_unwilling_innocent_does_not_characterize_the_willing_offering
    {E : Type}
    (offering : E)
    (freelyOffered againstWill coercedDelivery : E → Prop)
    (willing : freelyOffered offering)
    (distinction : ∀ e, freelyOffered e → ¬ againstWill e)
    (coercion : ∀ e, coercedDelivery e → againstWill e) :
    ¬ againstWill offering ∧ ¬ coercedDelivery offering := by
  have free := distinction _ willing
  exact ⟨free,fun h => free (coercion _ h)⟩

/-- III.47.3, arg. 2. The objection reads Isaiah 53 as Christ’s giving himself to death. If every agent described by giving the same person must be identical, the Father cannot be another agent. The reply distinguishes a single divine operation and Christ’s human will. -/
theorem self_offering_excludes_anothers_agency_only_under_a_uniqueness_assumption
    {P : Type}
    (father son : P)
    (gives : P → P → Prop)
    (isaiah : gives son son)
    (distinct : father ≠ son)
    (unique : ∀ a b p, gives a p → gives b p → a = b) :
    ¬ gives father son := fun h => distinct (unique _ _ _ h isaiah)

/-- III.47.3, ad 2. The reply distinguishes the Father and Son willing by the same divine act from the Son’s human will inspired by the Father. These descriptions leave room for handing over by the Father and voluntary self-offering by the Son without a rivalry of independent divine wills. -/
theorem one_divine_willing_and_a_human_willing_inspired_by_the_father_make_two_true_attributions_of_the_offering
    {P A : Type}
    (father son : P)
    (divineAct humanAct : A)
    (wills : P → A → Prop)
    (inspires : P → A → Prop)
    (common : wills father divineAct ∧ wills son divineAct)
    (inspiration : inspires father humanAct)
    (response : ∀ a, inspires father a → wills son a)
    (natures : divineAct ≠ humanAct) :
    (∃ a, wills father a ∧ wills son a) ∧ wills son humanAct ∧ divineAct ≠ humanAct := ⟨⟨divineAct,common⟩,response _ inspiration,natures⟩

/-- III.47.3, arg. 3. The objection adduces John’s accounts of Judas and Pilate. If blame attached to every agent under the shared description irrespective of end, an inculpable agent would be excluded from it. The reply challenges the indiscriminate moral rule. -/
theorem a_condemnation_of_every_agent_described_as_handing_over_would_conflict_with_divine_justice
    {P : Type}
    (father : P)
    (handsOver blameworthy : P → Prop)
    (justice : ¬ blameworthy father)
    (blanket : ∀ p, handsOver p → blameworthy p) :
    ¬ handsOver father := fun h => justice (blanket _ h)

/-- III.47.3, ad 3. The reply distinguishes charity, cupidity, envy, and worldly fear as roots of acts described by the same verb. Lombard III.20 separates willing the Passion from willing the wrongful betrayal that brings it about. The paired use supplies a counterexample to transferring approval of an end indiscriminately to an act leading to it. -/
theorem one_effect_reached_through_betrayal_does_not_transfer_the_goodness_of_its_end_to_the_betrayal
    {A : Type}
    (passion betrayal : A)
    (occurs wills prevents authors permits : A → Prop)
    (brings : A → A → Prop)
    (redemption : wills passion)
    (actual : occurs betrayal)
    (notAuthor : ¬ authors betrayal)
    (creative : ∀ a, wills a → authors a)
    (prevention : ∀ a, prevents a → ¬ occurs a)
    (permission : permits betrayal)
    (outcome : brings betrayal passion) :
    (brings betrayal passion ∧ passion ≠ betrayal) ∧ ¬ (∀ x y, brings x y → wills y → wills x) := Lombard.the_betrayal_and_the_passion_can_differ_although_the_betrayal_brings_about_the_passion passion betrayal occurs wills prevents authors permits brings redemption actual notAuthor creative prevention permission outcome

/-- III.47.3, s. c.. Romans 8:32 supplies what the objection omitted, an explicit scriptural attribution to God of giving the Son for us all. With the stated universal scope it instantiates the gift for a particular beneficiary. -/
theorem romans_presents_the_son_as_given_for_beneficiaries_and_names_the_one_who_gives
    {P : Type}
    (father son recipient : P)
    (givesFor : P → P → P → Prop)
    (paul : ∀ p, givesFor father son p) :
    (∃ p, givesFor father son p) ∧ givesFor father son recipient := ⟨⟨recipient,paul _⟩,paul _⟩

end Aquinas.DirectAgencyObedienceAndTheMeaningOfHandingOver
