import Scholasticism.Aquinas.EffectsOfFaithDisputed
import Scholasticism.Aquinas.TheCreditorTheGiverOfThePriceAndTheInstrument

namespace Aquinas.FromTheCommonCauseToTheIndividualRecipient

/-- III.49.1, arg. 1. The objection takes Isaiah 43:25 to reserve forgiveness to God and observes that Christ suffered in his humanity. It tacitly requires the same nature for suffering and the principal exercise of forgiveness. -/
theorem reserving_all_agency_to_the_nature_that_suffers_would_exclude_divine_efficacy
    {N : Type}
    (humanity : N)
    (divine forgives : N → Prop)
    (nature : ¬ divine humanity)
    (isaiah : ∀ n, forgives n → divine n) :
    ¬ forgives humanity := fun h => nature (isaiah _ h)

/-- III.49.1, ad 1. The conclusion takes up the explicit reference back to III.48.6. From union and the rule of instrumental action it obtains a human instrument effective toward forgiveness together with the abiding power of the principal. -/
theorem principal_divine_efficacy_can_be_exercised_through_the_passible_human_nature
    {E : Type}
    (passion divinity pardon : E)
    (instrumentOf produces : E → E → Prop)
    (passible : E → Prop)
    (union : instrumentOf passion divinity)
    (principal : produces divinity pardon)
    (agency : ∀ x y z, instrumentOf x y → produces y z → produces x z)
    (humanity : passible passion) :
    (produces passion pardon ∧ produces divinity pardon) ∧ passible passion := Aquinas.TheCreditorTheGiverOfThePriceAndTheInstrument.power_derived_from_the_principal_can_belong_to_a_weak_human_instrument passion divinity pardon instrumentOf produces passible union principal agency humanity

/-- III.49.1, arg. 2. The objection locates suffering in a body and guilt in a spiritual soul. Its inference requires the unrestricted causal prohibition across the two orders. -/
theorem a_ban_on_bodily_agency_for_every_spiritual_effect_would_exclude_the_purification_in_question
    {E : Type}
    (passion fault : E)
    (bodily spiritual : E → Prop)
    (removes : E → E → Prop)
    (body : bodily passion)
    (soul : spiritual fault)
    (restriction : ∀ a b, bodily a → spiritual b → ¬ removes a b) :
    ¬ removes passion fault := restriction _ _ body soul

/-- III.49.1, ad 2. The reply attributes a spiritual power to the united flesh. A spiritual effect outside its own natural resources can still lie within the range of the principal operating through it. -/
theorem the_natural_range_of_a_bodily_agent_does_not_exhaust_its_range_as_a_united_instrument
    {E : Type}
    (passion pardon : E)
    (naturalRange receivedRange effects : E → E → Prop)
    (limit : ¬ naturalRange passion pardon)
    (borrowed : receivedRange passion pardon)
    (efficacy : ∀ a b, receivedRange a b → effects a b) :
    effects passion pardon ∧ ¬ (∀ a b, effects a b → naturalRange a b) := by
  have effect := efficacy _ _ borrowed
  exact ⟨effect,fun all => limit (all _ _ effect)⟩

/-- III.49.1, arg. 3. The objection infers from the existence of a later fault to the failure of any single past remission of all faults as already actual. It identifies the date of establishing the cause with the date of each exercise. -/
theorem later_offenses_cannot_be_remitted_as_already_committed_at_an_earlier_date
    {F : Type}
    (futureFault : F)
    (committedAtPassion remittedThen : F → Prop)
    (later : ¬ committedAtPassion futureFault)
    (sequence : ∀ f, remittedThen f → committedAtPassion f) :
    ¬ (∀ f, remittedThen f) := fun all => later (sequence _ (all _))

/-- III.49.1, ad 3. Aquinas uses medicine prepared in advance. Distinguish the remedies available for a fault from actual application. A remedy present earlier can then apply to a fault whose onset is later and whose earlier remission was impossible. -/
theorem a_remedy_prepared_earlier_can_apply_when_a_later_disorder_actually_arises
    {T : Type}
    (early later : T)
    (present remedy applied : T → Prop)
    (sequence : ¬ present early ∧ present later)
    (prepared : remedy early ∧ remedy later)
    (whenApplied : ∀ t, present t → remedy t → applied t)
    (requires : ∀ t, applied t → present t) :
    (remedy early ∧ ¬ applied early) ∧ applied later := ⟨⟨prepared.1,fun h => sequence.1 (requires _ h)⟩,whenApplied _ sequence.2 prepared.2⟩

/-- III.49.1, arg. 4. Baptism and penance are the objection’s examples. If a cause by itself invariably produced every particular remission, a case lacking the required application would contradict the generalization. -/
theorem a_remaining_condition_would_disqualify_a_cause_alleged_to_produce_every_individual_effect_unconditionally
    {P : Type}
    (person : P)
    (applied remitted : P → Prop)
    (absent : ¬ applied person)
    (necessary : ∀ p, remitted p → applied p) :
    ¬ (∀ p, remitted p) := fun all => absent (necessary _ (all _))

/-- III.49.1, ad 4. The reply calls the Passion a universal cause whose action is applied to individuals through baptism, penance and the other sacraments. The same origin can stand behind distinct applications while rates of reception differ. -/
theorem one_common_origin_can_supply_each_sacramental_application_without_every_person_having_already_received_it
    {P : Type}
    (one other : P)
    (available applied pardoned : P → Prop)
    (common : ∀ p, available p)
    (rite : applied one)
    (absent : ¬ applied other)
    (fruit : ∀ p, available p → applied p → pardoned p)
    (need : ∀ p, pardoned p → applied p) :
    (pardoned one ∧ available other) ∧ ¬ pardoned other := ⟨⟨fruit _ (common _) rite,common _⟩,fun h => absent (need _ h)⟩

/-- III.49.1, arg. 5. The objector cites Proverbs on charity, mercy and faith. Given another object both believed and productive of charity, being such an object does not identify the Passion uniquely. -/
theorem another_object_of_belief_can_also_stir_charity_so_the_motive_is_not_unique_under_that_description
    {E : Type}
    (passion another : E)
    (believed movesToLove : E → Prop)
    (distinct : another ≠ passion)
    (witness : believed another ∧ movesToLove another) :
    ¬ (∀ e, believed e → movesToLove e → e = passion) := fun only => distinct (only _ witness.1 witness.2)

/-- III.49.1, ad 5. Romans 3 supplies faith as a mode of receiving the Passion. The article distinguishes assent in the intellect from the movement of charity in affection. II–II.7.2 already permits faith alongside impurity. Given the further premise about formed faith, the faithful recipient can be distinguished from that counterinstance. -/
theorem faith_in_the_passion_as_formed_by_love_qualifies_the_claim_about_purifying_faith
    {P : Type}
    (believer other : P)
    (faith charity impure receives : P → Prop)
    (faithful : faith believer)
    (love : charity believer)
    (union : ∀ p, faith p → charity p → receives p)
    (unformed : faith other)
    (fault : impure other) :
    receives believer ∧ ¬ (∀ p, faith p → ¬ impure p) := ⟨union _ faithful love,Aquinas.EffectsOfFaithDisputed.unformed_faith_supplies_an_objection_to_the_claim_of_automatic_complete_purity faith impure other unformed fault⟩

/-- III.49.1, s. c.. Aquinas reads Revelation 1:5 with the Latin lavit, washed, and takes the blood as a reference to the Passion. On the stated spiritual reading cleansing from sins gives remission of the persons so cleansed. -/
theorem the_washing_reading_of_revelation_can_support_a_claim_about_remission_through_the_passion
    {P E : Type}
    (people : P)
    (blood passion : E)
    (washes remits : E → P → Prop)
    (text : washes blood people)
    (reference : blood = passion)
    (reading : ∀ e p, washes e p → remits e p) :
    remits passion people := reference ▸ reading _ _ text

/-- III.49.2, arg. 1. Job 1–2 and Matthew 8 are cases of action requiring leave. The objector makes independence from that leave a necessary condition of possession of power. Under this added definition the conclusion follows. -/
theorem requiring_independence_of_permission_would_deny_every_such_power_to_the_adversary
    {A : Type}
    (agent : A)
    (dependsOnLeave independent hasPower : A → Prop)
    (stories : dependsOnLeave agent)
    (constraint : ∀ a, dependsOnLeave a → ¬ independent a)
    (definition : ∀ a, hasPower a → independent a) :
    ¬ hasPower agent := fun h => constraint _ stories (definition _ h)

/-- III.49.2, ad 1. Aquinas says that exercise could be permitted after human consent to temptation. Lombard III.20 distinguishes the justice of permitting from the adverse agent’s title. Applying this distinction allows limited action under government while withholding an independent claim. -/
theorem a_just_permission_can_describe_a_real_restricted_power_without_conferring_an_independent_right
    {C : Type}
    (event : C)
    (deserved permitted wrongs title : C → Prop)
    (consent : deserved event)
    (government : ∀ c, deserved c → permitted c)
    (wrongful : wrongs event)
    (right : ∀ c, title c → ¬ wrongs c) :
    (permitted event ∧ ¬ title event) ∧ ¬ (∀ c, permitted c → title c) := Lombard.just_permission_of_a_captivity_does_not_give_the_captor_a_just_claim event deserved permitted wrongs title consent government wrongful right

/-- III.49.2, arg. 2. The objection observes that temptation and affliction continue. The remaining case defeats only the universal interpretation on which release excludes every such event. -/
theorem continuing_temptation_would_refute_release_if_release_excluded_every_exercise_of_power
    {P : Type}
    (person : P)
    (tempted released : P → Prop)
    (continued : tempted person)
    (exhaustive : ∀ p, released p → ¬ tempted p) :
    ¬ released person := fun h => exhaustive _ h continued

/-- III.49.2, ad 2. The reply separates bodily or mental trial from its final outcome. The available remedy can make resistance possible even where trial continues. Aquinas also distinguishes earlier faith looking forward to the Passion from the subsequent access discussed below. -/
theorem a_present_trial_can_coexist_with_the_means_of_resisting_its_final_effect
    {P : Type}
    (believer : P)
    (tried hasRemedy canResist : P → Prop)
    (trial : tried believer)
    (passion : hasRemedy believer)
    (protection : ∀ p, hasRemedy p → canResist p) :
    (tried believer ∧ canResist believer) ∧ ¬ (∀ p, tried p → ¬ canResist p) := by
  have resistance := protection _ passion
  exact ⟨⟨trial,resistance⟩,fun all => all _ trial resistance⟩

/-- III.49.2, arg. 3. Hebrews 10 is read as giving permanent efficacy. A contrary instance at some time or place, including the objection drawn from 2 Thessalonians 2, contradicts an unrestricted local effect. The inference needs that additional premise. -/
theorem a_permanent_cause_would_be_disproved_by_one_failure_only_on_a_rule_of_automatic_local_effect
    {T : Type}
    (time : T)
    (available safeguarded : T → Prop)
    (permanent : ∀ t, available t)
    (contrary : ¬ safeguarded time) :
    ¬ (∀ t, available t → safeguarded t) := fun all => contrary (all _ (permanent _))

/-- III.49.2, ad 3. The reply distinguishes availability at every time and place from a particular person’s omission. When reception requires use, the fact that the person missed the benefit gives no failure of availability. -/
theorem a_remedy_can_remain_available_even_to_someone_who_does_not_make_use_of_it
    {P : Type}
    (person : P)
    (available used benefits : P → Prop)
    (alwaysReady : ∀ p, available p)
    (negligence : ¬ used person)
    (uptake : ∀ p, benefits p → used p) :
    (available person ∧ ¬ benefits person) ∧ ¬ (∀ p, available p → benefits p) := by
  have missed : ¬ benefits person := fun h => negligence (uptake _ h)
  exact ⟨⟨alwaysReady _,missed⟩,fun all => missed (all _ (alwaysReady _))⟩

/-- III.49.2, s. c.. Aquinas reads John 12:31–33 together. The evangelist’s interpretation of being lifted up supplies the referent for the expulsion mentioned alongside it. The proof models this identification of the occasion. -/
theorem johns_identification_of_being_lifted_up_locates_the_promised_expulsion_at_the_passion
    {E : Type}
    (lifting passion : E)
    (castOut drawnToChrist : E → Prop)
    (john : castOut lifting ∧ drawnToChrist lifting)
    (gloss : lifting = passion) :
    castOut passion ∧ drawnToChrist passion := gloss ▸ john

/-- III.49.2, co.. Augustine On the Trinity XIII.14.18 expressly joins the debtors who believe to the judgment about one who suffered without owing death. The allegation concerning the creditor’s overreach needs this further rule of justice before one can infer release of believers. -/
theorem augustines_innocent_and_the_debtors_occupy_different_positions_in_the_argument_for_release
    {P : Type}
    (christ debtor : P)
    (owes underwent free : P → Prop)
    (believesIn : P → P → Prop)
    (innocent : ¬ owes christ)
    (passion : underwent christ)
    (prior : owes debtor)
    (faith : believesIn debtor christ)
    (judgment : ∀ a b, underwent a → ¬ owes a → owes b → believesIn b a → free b) :
    free debtor ∧ debtor ≠ christ := ⟨judgment _ _ passion innocent prior faith,fun same => innocent (same ▸ prior)⟩

/-- III.49.3, arg. 1. The objection cites those already finally condemned. A single person still subject to the penalty contradicts release of every person without qualification. The question of the requisite union is addressed in the reply. -/
theorem an_unreleased_person_would_refute_the_unrestricted_claim_about_the_effect_of_the_passion
    {P : Type}
    (person : P)
    (liable released : P → Prop)
    (sentence : liable person)
    (incompatible : ∀ p, released p → ¬ liable p) :
    ¬ (∀ p, released p) := fun all => incompatible _ (all _) sentence

/-- III.49.3, ad 1. Aquinas names faith, charity and the sacraments of faith as the modes of union. In the case specified as lacking such union, the necessity of application explains why the person fails to receive the fruit under discussion. -/
theorem absence_of_the_requisite_union_excludes_reception_of_the_particular_effect
    {P : Type}
    (person : P)
    (joined applies receives : P → Prop)
    (absence : ¬ joined person)
    (application : ∀ p, applies p → joined p)
    (fruit : ∀ p, receives p → applies p) :
    ¬ receives person := fun h => absence (application _ (fruit _ h))

/-- III.49.3, arg. 2. The objection reasons from satisfactions assigned in penance. If complete release excluded every such assignment without distinction of time or kind, this penitent would be a counterexample. -/
theorem the_continued_imposition_of_satisfaction_would_conflict_with_a_release_that_excluded_every_penal_obligation
    {P : Type}
    (penitent : P)
    (assigned released : P → Prop)
    (penance : assigned penitent)
    (excludes : ∀ p, released p → ¬ assigned p) :
    ¬ (∀ p, released p) := fun all => excludes _ (all _) penance

/-- III.49.3, ad 2. Romans 6 supplies sacramental conformity in baptism and 1 Peter 3 the once-for-all death. Aquinas applies the nonrepeatability of baptism to a later fault and allows the penitent’s lesser satisfaction to cooperate with Christ’s. Distinguish the first rite and the subsequent penitential act. -/
theorem a_single_baptism_and_a_subsequent_fault_distinguish_two_ways_of_participating_in_satisfaction
    {T : Type}
    (initial later : T)
    (baptism penance : T → Prop)
    (initialRite : baptism initial)
    (laterFault : initial ≠ later)
    (singular : ∀ a b, baptism a → baptism b → a = b)
    (satisfaction : penance later) :
    (baptism initial ∧ ¬ baptism later) ∧ penance later := ⟨⟨initialRite,fun h => laterFault (singular _ _ initialRite h)⟩,satisfaction⟩

/-- III.49.3, arg. 3. Romans 6 calls death the wages of sin. If release already entailed present bodily immortality, an instance of present mortality would defeat that interpretation. -/
theorem continued_mortality_would_exclude_release_if_the_bodily_effect_had_to_be_immediate
    {P : Type}
    (person : P)
    (mortal released : P → Prop)
    (observation : mortal person)
    (immediacy : ∀ p, released p → ¬ mortal p) :
    ¬ released person := fun h => immediacy _ h observation

/-- III.49.3, ad 3. Aquinas reads Romans 8 on heirs and fellow heirs. The initial state has adoption and mortality. The promised inheritance can be fully possessed at a distinct stage. The proof distinguishes a title which is already present from the bodily state in which it is realized. -/
theorem present_adoption_and_later_immortality_assign_the_fruits_of_union_to_different_stages
    {T : Type}
    (now later : T)
    (adopted heir mortal immortal : T → Prop)
    (adoption : adopted now)
    (inheritance : ∀ t, adopted t → heir t)
    (condition : mortal now)
    (fulfillment : immortal later)
    (opposition : ∀ t, immortal t → ¬ mortal t) :
    (heir now ∧ mortal now) ∧ (immortal later ∧ now ≠ later) := ⟨⟨inheritance _ adoption,condition⟩,fulfillment,fun same => opposition _ fulfillment (same ▸ condition)⟩

/-- III.49.3, s. c.. Isaiah 53 identifies a subject who bears what the speakers call their afflictions. Taking the speaker group and the servant as distinct yields a relational premise about bearing something on another’s behalf. The passage’s interpretation as satisfaction adds a further theological premise. -/
theorem the_servants_bearing_of_affliction_can_have_beneficiaries_other_than_the_bearer
    {P : Type}
    (servant speaker : P)
    (bearsFor : P → P → Prop)
    (isaiah : bearsFor servant speaker)
    (persons : servant ≠ speaker) :
    (∃ p, bearsFor p speaker ∧ p ≠ speaker) ∧ ¬ (∀ p q, bearsFor p q → p = q) := ⟨⟨servant,isaiah,persons⟩,fun all => persons (all _ _ isaiah)⟩

end Aquinas.FromTheCommonCauseToTheIndividualRecipient
