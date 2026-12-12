import Scholasticism.Lombard.DecalogueAndVeracityArguments
namespace Lombard

/-- III.39.1–3. On the preferred account an erroneous rash oath disproves the restriction of perjury to intentional lying. SCTA pl-l3d39c1-d1e115, pl-l3d39c1-d1e121, pl-l3d39c1-d1e124, pl-l3d39c2-d1e112, pl-l3d39c3-d1e112, pl-l3d39c3-d1e115, pl-l3d39c3-d1e124, pl-l3d39c3-d1e127, pl-l3d39c3-d1e131, pl-l3d39c3-d1e134, pl-l3d39c3-d1e137. -/
theorem a_rash_false_oath_can_be_perjury_without_an_intention_to_speak_against_ones_mind {Oath : Type}
    (rash : Oath)
    (falseSworn contraryToMind perjury : Oath → Prop)
    (error : falseSworn rash)
    (honestBelief : ¬ contraryToMind rash)
    (ruleOfOaths : ∀ x, falseSworn x → perjury x) :
    perjury rash ∧ ¬ (∀ x, perjury x → contraryToMind x) := by
  have liability := ruleOfOaths rash error
  exact ⟨liability, fun convert => honestBelief (convert rash liability)⟩

/-- III.39.3. Later failure in a promissory oath need not be an initial false intent. SCTA pl-l3d39c3-d1e140, pl-l3d39c3-d1e143. -/
theorem a_sincere_promise_can_incur_liability_at_breach_without_initial_fraud {Stage : Type}
    (promise deadline : Stage)
    (sincere breached liable fraudulent : Stage → Prop)
    (first : sincere promise)
    (honesty : ∀ t, sincere t → ¬ fraudulent t)
    (later : breached deadline)
    (forfeit : ∀ t, breached t → liable t) :
    ¬ fraudulent promise ∧ liable deadline := by
  exact ⟨honesty promise first, forfeit deadline later⟩

/-- III.39.5–8. Augustine’s good pact is distinguished from the invocation used by the person promising. SCTA pl-l3d39c5-d1e127, pl-l3d39c8-d1e115, pl-l3d39c8-d1e118. -/
theorem reliance_on_a_faithfully_kept_pact_does_not_require_approval_of_the_improper_invocation {Aspect : Type}
    (pact invocation : Aspect)
    (good improper approved relyOn : Aspect → Prop)
    (performance : good pact)
    (wrong : improper invocation)
    (useGood : ∀ x, good x → relyOn x)
    (reject : ∀ x, improper x → ¬ approved x) :
    relyOn pact ∧ ¬ approved invocation := by
  exact ⟨useGood pact performance, reject invocation wrong⟩

/-- III.39.9–12. The wrong is in the illicit undertaking, without an obligation to carry out its forbidden content. SCTA pl-l3d39c9-d1e115, pl-l3d39c9-d1e118, pl-l3d39c9-d1e127, pl-l3d39c9-d1e134, pl-l3d39c9-d1e140, pl-l3d39c9-d1e152, pl-l3d39c9-d1e161, pl-l3d39c10-d1e115, pl-l3d39c10-d1e121, pl-l3d39c10-d1e127. -/
theorem refusal_to_perform_a_wrongful_oath_does_not_remove_fault_in_having_sworn_it {Oath : Type}
    (oath : Oath)
    (forbidden taken guiltySwearing dutyToPerform : Oath → Prop)
    (bad : forbidden oath)
    (undertaken : taken oath)
    (fault : ∀ x, taken x → forbidden x → guiltySwearing x)
    (right : ∀ x, dutyToPerform x → ¬ forbidden x) :
    guiltySwearing oath ∧ ¬ dutyToPerform oath := by
  exact ⟨fault oath undertaken bad, fun duty => right oath duty bad⟩

/-- III.40.1. The additional explicit object of a prohibition supplies a witness differentiating it from exterior acts alone. SCTA pl-l3d40c1-d1e115, pl-l3d40c1-d1e121, pl-l3d40c1-d1e127, pl-l3d40c1-d1e146, pl-l3d40c1-d1e149. -/
theorem prohibiting_an_internal_desire_reaches_a_case_without_the_corresponding_external_act {Case : Type}
    (desire : Case)
    (covets takes forbiddenByLast : Case → Prop)
    (interior : covets desire)
    (unperformed : ¬ takes desire)
    (command : ∀ x, covets x → forbiddenByLast x) :
    forbiddenByLast desire ∧ ¬ (∀ x, forbiddenByLast x → takes x) := by
  have bar := command desire interior
  exact ⟨bar, fun all => unperformed (all desire bar)⟩

/-- III.40.2–3. Binding prohibition, absence of the required grace, and the goodness of the precept. SCTA pl-l3d40c2-d1e115, pl-l3d40c3-d1e115, pl-l3d40c3-d1e118. -/
theorem a_good_command_can_add_transgression_when_its_observance_requires_grace {Person : Type}
    (hearer : Person)
    (bound grace fulfills transgresses : Person → Prop)
    (goodLaw : Prop)
    (good : goodLaw)
    (command : bound hearer)
    (unaided : ¬ grace hearer)
    (required : ∀ p, fulfills p → grace p)
    (failure : ∀ p, bound p → ¬ fulfills p → transgresses p) :
    goodLaw ∧ transgresses hearer := by
  exact ⟨good, failure hearer command (fun obedient => unaided (required hearer obedient))⟩

/-- III.39. The Gospel’s distinction between from evil and evil. SCTA pl-l3d39c4-d1e115, pl-l3d39c4-d1e118, pl-l3d39c4-d1e124, pl-l3d39c4-d1e140, pl-l3d39c4-d1e149. -/
theorem an_oath_needed_because_of_anothers_weakness_need_not_be_wrong_in_the_speaker {Subject Act : Type}
    (hearer : Subject)
    (oath : Act)
    (weak : Subject → Prop)
    (occasionedBy : Act → Subject → Prop)
    (sinful : Act → Prop)
    (infirm : weak hearer)
    (occasion : occasionedBy oath hearer)
    (permitted : ¬ sinful oath) :
    ¬ (∀ a p, occasionedBy a p → weak p → sinful a) := by
  exact fun general => permitted (general oath hearer occasion infirm)

/-- III.39. Two formulas of attestation. SCTA pl-l3d39c7-d1e121, pl-l3d39c7-d1e130, pl-l3d39c7-d1e159. -/
theorem different_oath_formulas_can_invoke_the_same_witness {Formula Witness : Type}
    (byGod godIsWitness : Formula)
    (divine : Witness)
    (invokes : Formula → Witness)
    (words : byGod ≠ godIsWitness)
    (first : invokes byGod = divine)
    (second : invokes godIsWitness = divine) :
    ∃ x y, x ≠ y ∧ invokes x = invokes y := by
  exact ⟨byGod, godIsWitness, words, first.trans second.symm⟩

/-- III.39. The person who demands the oath. SCTA pl-l3d39c12-d1e115, pl-l3d39c12-d1e118, pl-l3d39c12-d1e130. -/
theorem knowledge_of_impending_perjury_changes_the_assessment_of_exacting_an_oath {Demand : Type}
    (honestInquiry trap : Demand)
    (requests knowsFalse culpable : Demand → Prop)
    (sameKind : requests honestInquiry ∧ requests trap)
    (inquiry : ¬ culpable honestInquiry)
    (foreknowledge : knowsFalse trap)
    (incites : ∀ x, requests x → knowsFalse x → culpable x) :
    (∃ x, requests x ∧ culpable x) ∧ (∃ x, requests x ∧ ¬ culpable x) := by
  exact ⟨⟨trap, sameKind.2, incites trap sameKind.2 foreknowledge⟩, ⟨honestInquiry, sameKind.1, inquiry⟩⟩

/-- III.39. Augustine distinguishes calling God to witness from obligating a creature to God. SCTA pl-l3d39c7-d1e177. -/
theorem creation_can_be_pledged_to_god_in_an_oath_without_becoming_its_divine_witness {Formula Reality : Type}
    (byGod byChild : Formula)
    (god child : Reality)
    (witness pledged : Formula → Reality → Prop)
    (toGod : Formula → Prop)
    (invokes : witness byGod god)
    (pledge : pledged byChild child)
    (address : toGod byChild)
    (distinction : ¬ witness byChild child) :
    (∃ f x, pledged f x ∧ toGod f ∧ ¬ witness f x) ∧ (∃ f x, witness f x) ∧ ¬ (∀ f x, pledged f x → witness f x) := by
  exact ⟨⟨byChild, child, pledge, address, distinction⟩, ⟨byGod, god, invokes⟩, fun rule => distinction (rule byChild child pledge)⟩

/-- III.39. Lombard and the citation ascribed to Chrysostom rank the Creator before the Gospel and creatures, which receive their holiness from God. This concerns what is expressly named. SCTA pl-l3d39c6-d1e115, pl-l3d39c6-d1e118. -/
theorem the_gospel_derives_its_holiness_from_the_creator_in_the_comparison_of_oaths {Object : Type}
    (god gospel creature : Object)
    (sanctifiedBy : Object → Object → Prop)
    (solemnity : Object → Nat)
    (scripture : sanctifiedBy gospel god)
    (other : sanctifiedBy creature god)
    (sourcePriority : ∀ x y, sanctifiedBy x y → solemnity x < solemnity y) :
    solemnity gospel < solemnity god ∧ solemnity creature < solemnity god ∧ ¬ sanctifiedBy god gospel ∧ ¬ (solemnity god ≤ solemnity gospel) := by
  have book := sourcePriority gospel god scripture
  have created := sourcePriority creature god other
  refine ⟨book, created, ?_, Nat.not_le_of_lt book⟩
  intro reversed
  exact Nat.lt_asymm book (sourcePriority god gospel reversed)

/-- III.39. Under a deliberately misleading private construal the oath is evaluated in the sense understood by the addressee. The text separates misuse of the divine name and deception of the neighbor. SCTA pl-l3d39c11-d1e112. -/
theorem a_private_true_construction_cannot_cancel_the_two_wrongs_in_a_deliberately_equivocal_oath {Oath Meaning : Type}
    (oath : Oath)
    (reserved heard sworn : Oath → Meaning)
    (trueContent : Meaning → Prop)
    (deceptiveIntent misusesName wrongsNeighbor : Oath → Prop)
    (reservation : trueContent (reserved oath))
    (audience : ¬ trueContent (heard oath))
    (judgedByHearer : sworn oath = heard oath)
    (intent : deceptiveIntent oath)
    (name : ∀ v, ¬ trueContent (sworn v) → misusesName v)
    (fraud : ∀ v, deceptiveIntent v → reserved v ≠ heard v → wrongsNeighbor v) :
    reserved oath ≠ heard oath ∧ ¬ trueContent (sworn oath) ∧ misusesName oath ∧ wrongsNeighbor oath := by
  have different : reserved oath ≠ heard oath := fun same => audience (same ▸ reservation)
  have falseOath : ¬ trueContent (sworn oath) := fun h => audience (judgedByHearer ▸ h)
  exact ⟨different, falseOath, name oath falseOath, fraud oath intent different⟩

/-- III.39. Augustine’s rain case is true in content but contrary to the speaker’s belief. The Master places the perjury in swearing against the mind and contrasts the false present assertion rashly sworn in good faith. SCTA pl-l3d39c3-d1e112, pl-l3d39c3-d1e115, pl-l3d39c3-d1e124, pl-l3d39c3-d1e134, pl-l3d39c3-d1e137. -/
theorem a_true_report_of_rain_sworn_against_ones_belief_and_a_rash_false_report_supply_distinct_cases_of_perjury {Oath : Type}
    (mistake calculated rain : Oath)
    (trueContent contrary swornRashly perjury : Oath → Prop)
    (first : ¬ trueContent mistake ∧ swornRashly mistake ∧ ¬ contrary mistake)
    (second : ¬ trueContent calculated ∧ contrary calculated)
    (weather : trueContent rain ∧ contrary rain)
    (recklessness : ∀ report, (¬ trueContent report ∧ swornRashly report) → perjury report)
    (insincerity : ∀ report, contrary report → perjury report) :
    (perjury mistake ∧ perjury calculated ∧ perjury rain) ∧ ¬ (∀ report, perjury report → ¬ trueContent report) ∧ ¬ (∀ report, perjury report → contrary report) ∧ (mistake ≠ rain ∧ calculated ≠ rain) := by
  have error := a_rash_false_oath_can_be_perjury_without_an_intention_to_speak_against_ones_mind mistake (fun report => ¬ trueContent report ∧ swornRashly report) contrary perjury ⟨first.1, first.2.1⟩ first.2.2 recklessness
  have badRain := insincerity rain weather.2
  exact ⟨⟨error.1, insincerity calculated second.2, badRain⟩, fun all => all rain badRain weather.1, error.2, ⟨fun same => first.1 (same.symm ▸ weather.1), fun same => second.1 (same.symm ▸ weather.1)⟩⟩

/-- III.39. The reported school appeals to Paul’s announced visit and imagines him swearing the promise. Lombard later dates liability in a sincere future promise at change of purpose or at breach of the term. SCTA pl-l3d39c2-d1e112, pl-l3d39c3-d1e140, pl-l3d39c3-d1e143. -/
theorem pauls_sincere_announced_journey_is_not_by_that_fact_a_counterexample_to_the_rule_for_a_rash_assertory_oath {Occasion : Type}
    (undertaking change : Occasion)
    (sincere fraudulent currentAssertion breached liable : Occasion → Prop)
    (intent : sincere undertaking)
    (honesty : ∀ t, sincere t → ¬ fraudulent t)
    (promissory : ¬ currentAssertion undertaking)
    (failure : breached change)
    (forfeit : ∀ t, breached t → liable t)
    (initial : ¬ liable undertaking) :
    (¬ fraudulent undertaking ∧ ¬ currentAssertion undertaking ∧ ¬ liable undertaking) ∧ liable change ∧ undertaking ≠ change ∧ ¬ (∀ t, liable t → liable undertaking) := by
  have stages := a_sincere_promise_can_incur_liability_at_breach_without_initial_fraud undertaking change sincere breached liable fraudulent intent honesty failure forfeit
  exact ⟨⟨stages.1,promissory,initial⟩, stages.2, fun same => initial (same.symm ▸ stages.2), fun backdate => initial (backdate change stages.2)⟩

/-- III.39. Lombard says that Joseph names Pharaoh’s life while venerating the judgment of the God who appointed the ruler. Distinct objects of naming and veneration can thus occur in one oath. SCTA pl-l3d39c5-d1e127. -/
theorem the_ruler_named_in_josephs_oath_can_differ_from_the_source_of_authority_revered_in_him {Reading Reality : Type}
    (attestation : Reading)
    (ruler creator : Reality)
    (names reveres : Reading → Reality)
    (name : names attestation = ruler)
    (honor : reveres attestation = creator)
    (distinct : ruler ≠ creator) :
    (names attestation ≠ reveres attestation ∧ reveres attestation = creator) ∧ ¬ (∀ r, names r = reveres r) := by
  have apart : names attestation ≠ reveres attestation := fun same => distinct (name.symm.trans (same.trans honor))
  exact ⟨⟨apart,honor⟩, fun uniform => apart (uniform attestation)⟩

/-- III.39. Jerome explains the concession of swearing by the Creator. In the specific example also found in Gratian, Joseph names Pharaoh and reveres the divine judgment establishing him in office. The Gospel warning also addresses taking an oath by a creature to be nonbinding. SCTA pl-l3d39c5-d1e118, pl-l3d39c5-d1e127. -/
theorem naming_pharaohs_life_can_revere_the_divine_source_of_his_office_without_giving_the_ruler_divine_honor {Formula Referent : Type}
    (joseph misguided careless : Formula)
    (pharaoh creator : Referent)
    (names reveres : Formula → Referent)
    (believesUnbound : Formula → Prop)
    (name : names joseph = pharaoh)
    (honor : reveres joseph = creator)
    (distinct : pharaoh ≠ creator)
    (abuse : names misguided = pharaoh ∧ reveres misguided = pharaoh)
    (levity : believesUnbound careless)
    (fidelity : ¬ believesUnbound joseph) :
    (names joseph ≠ reveres joseph ∧ ¬ believesUnbound joseph) ∧ ¬ (∀ f, names f = reveres f) ∧ (joseph ≠ misguided ∧ joseph ≠ careless) := by
  have roles := the_ruler_named_in_josephs_oath_can_differ_from_the_source_of_authority_revered_in_him joseph pharaoh creator names reveres name honor distinct
  have apart := roles.1.1
  exact ⟨⟨apart, fidelity⟩, fun all => apart (all joseph), ⟨fun same => apart (same.symm ▸ abuse.1.trans abuse.2.symm), fun same => fidelity (same.symm ▸ levity)⟩⟩

/-- III.39. The Master ranks the Creator above the Gospel by the source of its holiness. Gratian separately counts two wrongs in an unlawful false oath by a creature and compares the gravity of swearing by the Creator. SCTA pl-l3d39c6-d1e115, pl-l3d39c6-d1e118. -/
theorem counting_the_faults_in_a_false_oath_and_ranking_the_holiness_of_what_is_named_can_give_opposite_orders {Object : Type}
    (creator gospel creature : Object)
    (sanctifiedBy : Object → Object → Prop)
    (solemnity faults : Object → Nat)
    (scripture : sanctifiedBy gospel creator)
    (dependent : sanctifiedBy creature creator)
    (priority : ∀ x y, sanctifiedBy x y → solemnity x < solemnity y)
    (doubleFault : faults creator < faults creature) :
    (solemnity creature < solemnity creator ∧ faults creator < faults creature) ∧ ¬ (∀ x y, faults x < faults y → solemnity x < solemnity y) ∧ ¬ sanctifiedBy creator gospel := by
  have ranks := the_gospel_derives_its_holiness_from_the_creator_in_the_comparison_of_oaths creator gospel creature sanctifiedBy solemnity scripture dependent priority
  exact ⟨⟨ranks.2.1,doubleFault⟩, fun counting => Nat.lt_asymm ranks.2.1 (counting creator creature doubleFault), ranks.2.2.1⟩

/-- III.39. An execration can pledge something held dear to God against falsehood. A true statement in a conditional oath supplies no inference that harm has already occurred to what was pledged. SCTA pl-l3d39c7-d1e165, pl-l3d39c7-d1e177. -/
theorem the_conditional_pledge_of_health_in_an_execratory_oath_does_not_assert_that_the_penalty_has_already_occurred {Formula Reality : Type}
    (witnessOath truthfulOath : Formula)
    (god health : Reality)
    (witness pledged : Formula → Reality → Prop)
    (toGod falsehood penalty : Formula → Prop)
    (invokes : witness witnessOath god)
    (security : pledged truthfulOath health)
    (address : toGod truthfulOath)
    (created : ¬ witness truthfulOath health)
    (trueOath : ¬ falsehood truthfulOath)
    (condition : ∀ f, penalty f → falsehood f) :
    (∃ f x, pledged f x ∧ toGod f ∧ ¬ witness f x) ∧ (pledged truthfulOath health ∧ ¬ penalty truthfulOath) ∧ ¬ (∀ f x, pledged f x → penalty f) := by
  have roles := creation_can_be_pledged_to_god_in_an_oath_without_becoming_its_divine_witness witnessOath truthfulOath god health witness pledged toGod invokes security address created
  have noPenalty : ¬ penalty truthfulOath := fun harm => trueOath (condition truthfulOath harm)
  exact ⟨roles.1, ⟨security,noPenalty⟩, fun every => noPenalty (every truthfulOath health security)⟩

/-- III.39. The sermon condemns knowingly provoking a false oath but refuses to declare a requester without that knowledge sinless. Two explicit assignments respecting the condemnation disagree on the uncertain case. The Sentences adopt the assignment which clears the specified request for assurance. SCTA pl-l3d39c12-d1e118. -/
theorem condemning_the_known_trap_and_withholding_a_verdict_on_the_uncertain_request_leaves_the_scholastic_acquittal_as_a_further_claim {Demand : Type}
    (honestInquiry trap : Demand)
    (requests knowsFalse : Demand → Prop)
    (sameKind : requests honestInquiry ∧ requests trap)
    (ignorance : ¬ knowsFalse honestInquiry)
    (foreknowledge : knowsFalse trap) :
    ∃ narrow : Demand → Prop, ∃ broader : Demand → Prop, (∀ x, requests x → knowsFalse x → narrow x ∧ broader x) ∧ (¬ narrow honestInquiry ∧ broader honestInquiry) ∧ ((∃ x, requests x ∧ narrow x) ∧ (∃ x, requests x ∧ ¬ narrow x)) := by
  let narrow : Demand → Prop := fun x => requests x ∧ knowsFalse x
  let broader : Demand → Prop := fun x => narrow x ∨ x = honestInquiry
  have clear : ¬ narrow honestInquiry := fun h => ignorance h.2
  have cases := knowledge_of_impending_perjury_changes_the_assessment_of_exacting_an_oath honestInquiry trap requests knowsFalse narrow sameKind clear foreknowledge (fun x h k => ⟨h,k⟩)
  exact ⟨narrow,broader,(fun x h k => ⟨⟨h,k⟩,Or.inl ⟨h,k⟩⟩),⟨clear,Or.inr rfl⟩,cases⟩

/-- III.39. The second sermon distinguishes the liability of the person swearing from that of the person deliberately inducing the act. The claimant’s true ownership does not justify bringing about the false oath. SCTA pl-l3d39c12-d1e130. -/
theorem the_two_persons_complicit_in_the_false_oath_can_be_distinguished_from_the_property_loss_that_occasioned_the_demand {Person : Type}
    (claimant debtor : Person)
    (demandsFalse swearsFalse hasJustClaim liable : Person → Prop)
    (persons : claimant ≠ debtor)
    (demand : demandsFalse claimant)
    (perjury : swearsFalse debtor)
    (property : hasJustClaim claimant)
    (provocation : ∀ p, demandsFalse p → liable p)
    (falseOath : ∀ p, swearsFalse p → liable p) :
    (claimant ≠ debtor ∧ liable claimant ∧ liable debtor) ∧ ¬ (∀ p, hasJustClaim p → ¬ liable p) := by
  have instigator := provocation claimant demand
  exact ⟨⟨persons,instigator,falseOath debtor perjury⟩,fun exemption => exemption claimant property instigator⟩

/-- III.39. The synodal rule concerns the fast ordinarily attached to the swearing of oaths. Its explicit peace exception does not license deliberate procurement of a false oath, nor does it make every peace oath licit in all respects. SCTA pl-l3d39c12-d1e137. -/
theorem the_peacemaking_exception_concerns_the_fast_and_does_not_remove_the_fault_of_knowingly_procuring_a_false_oath {Occasion : Type}
    (settlement : Occasion)
    (peace fasting demandsKnownFalse meetsFastRule morallyLicit : Occasion → Prop)
    (aim : peace settlement)
    (ate : ¬ fasting settlement)
    (trap : demandsKnownFalse settlement)
    (fastRule : ∀ x, meetsFastRule x ↔ (peace x ∨ fasting x))
    (truthRule : ∀ x, demandsKnownFalse x → ¬ morallyLicit x) :
    (meetsFastRule settlement ∧ ¬ fasting settlement ∧ ¬ morallyLicit settlement) ∧ ¬ (∀ x, meetsFastRule x → morallyLicit x) := by
  have covered := (fastRule settlement).2 (Or.inl aim)
  have culpable := truthRule settlement trap
  exact ⟨⟨covered,ate,culpable⟩,fun enough => culpable (enough settlement covered)⟩

/-- III.40. Lombard identifies the killing letter in 2 Cor 3:6 with the Decalogue. Against a reading that confines the problem to a ceremonial ordinance, the Pauline prohibition of coveting names a moral command. Augustine asks whether the Sabbath alone could explain the phrase and invokes Romans 7 and the addition of transgression. SCTA pl-l3d40c2-d1e115. -/
theorem the_law_against_coveting_is_a_moral_instance_of_the_killing_letter_even_without_a_ceremonial_command {Person Command : Type}
    (hearer : Person)
    (coveting : Command)
    (bound fulfills violates : Person → Command → Prop)
    (grace : Person → Prop)
    (good moral ceremonial : Command → Prop)
    (precept : good coveting)
    (obligation : bound hearer coveting)
    (unaided : ¬ grace hearer)
    (required : ∀ p, fulfills p coveting → grace p)
    (failure : ∀ p, bound p coveting → ¬ fulfills p coveting → violates p coveting)
    (matter : moral coveting)
    (distinction : ∀ c, moral c → ¬ ceremonial c) :
    (good coveting ∧ moral coveting ∧ violates hearer coveting) ∧ ¬ (∀ c, good c → violates hearer c → ceremonial c) ∧ ¬ (∀ c, violates hearer c → ¬ good c) := by
  have judgment := a_good_command_can_add_transgression_when_its_observance_requires_grace hearer (fun p => bound p coveting) grace (fun p => fulfills p coveting) (fun p => violates p coveting) (good coveting) precept obligation unaided required failure
  have outside := distinction coveting matter
  exact ⟨⟨judgment.1,matter,judgment.2⟩,fun all => outside (all coveting judgment.1 judgment.2),fun all => all coveting judgment.2 judgment.1⟩

/-- III.40. Augustine on Psalm 73.2 names the shared precepts, distinguishes sacraments promising the Savior from those giving salvation, and rejects two different divine donors. Lombard specifies the differences in promises, ceremonies and conferral of grace beside continuity of the moral commands. SCTA pl-l3d40c3-d1e115. -/
theorem the_same_moral_command_can_bind_under_both_covenants_without_identity_of_their_promises_or_sacramental_effects {Covenant Rule Gift Rite Donor : Type}
    (old new : Covenant)
    (prohibition : Rule)
    (giver : Donor)
    (moral : Rule → Prop)
    (binding : Covenant → Rule → Prop)
    (promise : Covenant → Gift)
    (rite : Covenant → Rite)
    (confers : Rite → Prop)
    (source : Covenant → Donor)
    (command : moral prohibition)
    (continuity : ∀ r, moral r → binding old r ∧ binding new r)
    (promiseDiff : promise old ≠ promise new)
    (oldSign : ¬ confers (rite old))
    (newGift : confers (rite new))
    (oldGiver : source old = giver)
    (newGiver : source new = giver) :
    (binding old prohibition ∧ binding new prohibition) ∧ (promise old ≠ promise new ∧ rite old ≠ rite new) ∧ source old = source new ∧ ¬ (∀ x y, source x = source y → rite x = rite y) := by
  have both := continuity prohibition command
  have rites : rite old ≠ rite new := fun e => oldSign (e.symm ▸ newGift)
  have fromOne := oldGiver.trans newGiver.symm
  exact ⟨both,⟨promiseDiff,rites⟩,fromOne,fun all => rites (all old new fromOne)⟩

/-- III.40. The conclusion of the third book joins its earlier two tables of three and seven to the ten-stringed psaltery. The Quaracchi and Magister editions read vitiorum. Augustine’s Sermon 9 directs the same fidelity to both spouses, sets the musician beside the hunter of the vices and distinguishes action from fear and from love. In Psalm 91.5 the further contrast is bearing the instrument or making music. SCTA pl-l3d40c3-d1e118. -/
theorem the_ten_strings_bind_both_spouses_while_the_love_with_which_they_are_played_distinguishes_two_ways_of_performing_the_same_deed {Command Person Act : Type}
    (husband wife : Person)
    (fearful loving : Act)
    (firstTable secondTable godLove neighborLove : Command → Prop)
    (bound : Person → Command → Prop)
    (outward fromLove plays : Act → Prop)
    (table : ∀ c, firstTable c ∨ secondTable c)
    (first : ∀ c, firstTable c → godLove c)
    (second : ∀ c, secondTable c → neighborLove c)
    (applies : ∀ c, (godLove c ∨ neighborLove c) → bound husband c ∧ bound wife c)
    (acts : outward fearful ∧ outward loving)
    (fear : ¬ fromLove fearful)
    (love : fromLove loving)
    (performance : ∀ x, plays x ↔ outward x ∧ fromLove x) :
    (∀ c, bound husband c ∧ bound wife c) ∧ (outward fearful ∧ ¬ plays fearful ∧ plays loving) ∧ ¬ (∀ x, outward x → plays x) := by
  have ends := two_tables_refer_each_command_to_one_of_the_loves firstTable secondTable godLove neighborLove table first second
  have both := fun c => applies c (ends c)
  have carries : ¬ plays fearful := fun h => fear ((performance fearful).1 h).2
  have sings := (performance loving).2 ⟨acts.2,love⟩
  exact ⟨both,⟨acts.1,carries,sings⟩,fun all => carries (all fearful acts.1)⟩

end Lombard
