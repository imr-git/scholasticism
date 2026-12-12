import Scholasticism.Aquinas.ReligiousHonorAndTheUseOfVisibleSignsDisputed

namespace Aquinas.SincereIntentionAndTheTwoDebtsOfAnOathDisputed

/-- II-II.89.7, arg. 1. The objector invokes Paul’s planned visit in 2 Corinthians 1. Truthfully stating a present intention does not imply that the visit later takes place. -/
theorem an_unfulfilled_plan_to_visit_corinth_is_compatible_with_pauls_sincerity_in_announcing_it
    {A : Type}
    (sincerelyAnnounced cameToPass : A → Prop)
    (visit : A)
    (paulsIntention : sincerelyAnnounced visit)
    (changedJourney : ¬ cameToPass visit) :
    ¬ (∀ a, sincerelyAnnounced a → cameToPass a) := fun h => changedJourney (h visit paulsIntention)

/-- II-II.89.7, arg. 2. The objection tests the obligation against the thesis that virtue cannot require a contrary act. A wrongful promise defeats the universal inference from swearing to a duty to perform. -/
theorem a_sworn_intention_to_do_wrong_refutes_the_claim_that_every_oath_binds_to_performance
    {A : Type}
    (sworn justContent bindsToPerform : A → Prop)
    (act : A)
    (undertaken : sworn act)
    (wrong : ¬ justContent act)
    (virtue : ∀ a, bindsToPerform a → justContent a) :
    ¬ (∀ a, sworn a → bindsToPerform a) := fun h => wrong (virtue act (h act undertaken))

/-- II-II.89.7, arg. 3. The objection cites papal releases. An oath that was made and whose obligation was subsequently released excludes a rule that every oath always remains binding. -/
theorem historical_releases_from_oaths_under_duress_supply_counterexamples_to_perpetual_obligation
    {A : Type}
    (historicallySworn released stillObligatory : A → Prop)
    (coercedPromise : A)
    (sworn : historicallySworn coercedPromise)
    (decretal : released coercedPromise)
    (afterRelease : ∀ a, released a → ¬ stillObligatory a) :
    ¬ (∀ a, historicallySworn a → stillObligatory a) := fun h => afterRelease coercedPromise decretal (h coercedPromise sworn)

/-- II-II.89.7, arg. 4. The objector supposes that speaker and hearer intend incompatible acts. If those acts cannot jointly be required, at least their conjunction must be denied. -/
theorem opposed_intentions_cannot_both_define_binding_performance_under_a_single_undivided_obligation
    {A : Type}
    (binding : A → Prop)
    (incompatible : A → A → Prop)
    (speakersObject hearersObject : A)
    (conflict : incompatible speakersObject hearersObject)
    (consistency : ∀ a b, incompatible a b → binding a → ¬ binding b) :
    ¬ (binding speakersObject ∧ binding hearersObject) := fun h => consistency speakersObject hearersObject conflict h.1 h.2

/-- II-II.89.7, s. c.. The contrary cites Matthew 5 on rendering one’s oaths. The precept supplies an instance of obligation once an undertaking is within its proper matter. -/
theorem matthews_injunction_to_render_supposes_a_real_debt_in_at_least_the_oath_that_is_duly_rendered
    {A : Type}
    (owedUnderPrecept requiresPerformance : A → Prop)
    (properPromise : A)
    (matthew : owedUnderPrecept properPromise)
    (obligation : ∀ a, owedUnderPrecept a → requiresPerformance a) :
    ∃ a, requiresPerformance a := ⟨properPromise, obligation properPromise matthew⟩

/-- II-II.89.7, ad 1. Aquinas locates the truth of a simple statement about a plan in the agent’s present intention. A proper promissory oath also binds that agent to performance within its fitting scope. -/
theorem truthful_announcement_of_a_plan_and_the_duty_to_make_a_sworn_undertaking_true_differ_in_time
    {A : Type}
    (plans saysHePlans swearsProperly owesPerformance : A → Prop)
    (project : A)
    (intention : plans project)
    (announcement : saysHePlans project)
    (oath : swearsProperly project)
    (norm : ∀ a, swearsProperly a → owesPerformance a) :
    (saysHePlans project ∧ plans project) ∧ owesPerformance project := ⟨⟨announcement, intention⟩, norm project oath⟩

/-- II-II.89.7, ad 2. Aquinas reads Herod’s promise as originally limited to things fitting to give. The earlier result about just content excludes a later wrongful demand from the duty to perform. -/
theorem an_indeterminate_request_later_found_wrong_cannot_become_obligatory_by_a_prior_sworn_promise
    {A : Type}
    (bindsToPerform withinPower justContent : A → Prop)
    (laterDemand : A)
    (judgment : ∀ a, bindsToPerform a → withinPower a)
    (justice : ∀ a, bindsToPerform a → justContent a)
    (wrong : ¬ justContent laterDemand) :
    ¬ bindsToPerform laterDemand := Aquinas.OathsAndTestimony.a_promissory_oath_concerns_what_the_speaker_can_rightly_perform bindsToPerform withinPower justContent laterDemand judgment justice (Or.inr wrong)

/-- II-II.89.7, ad 3. Aquinas distinguishes what the coercer can claim from what his account of conscience initially retains toward God. A release for cause is conceptually later than the distinction between these two titles. -/
theorem removal_of_the_extorters_claim_and_a_duty_of_conscience_are_distinguished_by_their_recipients
    {A P : Type}
    (owesUnderOath : A → P → Prop)
    (undertaking : A)
    (coercer god : P)
    (humanClaim : ¬ owesUnderOath undertaking coercer)
    (conscience : owesUnderOath undertaking god) :
    coercer ≠ god ∧ ¬ (∀ p, owesUnderOath undertaking p) := ⟨fun e => humanClaim (e ▸ conscience), fun h => humanClaim (h coercer)⟩

/-- II-II.89.7, ad 4. Each argument is the sense reasonably at issue in its case. -/
def governingSense {I : Type} (deceit : Bool) (speaker hearer : I) : I :=
  if deceit then hearer else speaker

theorem the_reasonable_sense_of_the_hearer_and_the_intent_of_the_speaker_govern_different_cases {I : Type} (speaker hearer : I) (disagreement : speaker ≠ hearer) :
    governingSense false speaker hearer = speaker ∧
      governingSense true speaker hearer = hearer ∧
      governingSense false speaker hearer ≠ governingSense true speaker hearer :=
  ⟨rfl, rfl, disagreement⟩

/-- II-II.89.8, arg. 1. The argument counts the appeal to a witness as an addition to an ordinary promise. The inference to greater obligation depends on a premise connecting addition and moral weight. -/
theorem an_oath_adds_an_appeal_to_a_witness_but_the_number_of_features_is_not_a_comparison_of_obligations
    {A : Type}
    (addsWitnessTo strongerThan : A → A → Prop)
    (oath promise : A)
    (addition : addsWitnessTo oath promise)
    (comparison : ∀ a b, addsWitnessTo a b → strongerThan a b) :
    strongerThan oath promise := comparison oath promise addition

/-- II-II.89.8, arg. 2. The objector cites actual confirmation of vows by oaths. The direction of comparative obligation follows only under a principle which assigns the stronger obligation to the confirmer. -/
theorem strengthening_a_vow_by_an_oath_implies_superiority_only_if_confirmation_is_always_by_something_stronger
    {A : Type}
    (confirms stronger : A → A → Prop)
    (oath vow : A)
    (practice : confirms oath vow)
    (principle : ∀ a b, confirms a b → stronger a b) :
    stronger oath vow := principle oath vow practice

/-- II-II.89.8, arg. 3. The objector assigns the vow to the agent’s deliberation and the oath to divine truth. An ordering of the two grounds transfers to the undertakings only if these are the relevant grounds for that ordering. -/
theorem the_comparison_between_divine_truth_and_human_deliberation_needs_an_exhaustive_account_of_the_sources_of_each_debt
    {A G : Type}
    (ground : A → G)
    (higherGround : G → G → Prop)
    (stronger : A → A → Prop)
    (vow oath : A)
    (deliberation divineTruth : G)
    (speaker : ground vow = deliberation)
    (testimony : ground oath = divineTruth)
    (ranking : higherGround divineTruth deliberation)
    (transfer : ∀ a b, higherGround (ground a) (ground b) → stronger a b) :
    stronger oath vow := transfer oath vow (by simpa [speaker, testimony] using ranking)

/-- II-II.89.8, s. c.. Aquinas compares the vow made to God with an oath sometimes given to a human being. The argument compares this pair on the specified priority of its recipients. -/
theorem the_contrary_compares_the_creditors_of_a_vow_and_a_promise_given_under_oath_to_another_person
    {A P : Type}
    (givenTo : A → P)
    (prior : P → P → Prop)
    (greaterDebt : A → A → Prop)
    (vow swornPromise : A)
    (god person : P)
    (vowed : givenTo vow = god)
    (sworn : givenTo swornPromise = person)
    (ranking : prior god person)
    (transfer : ∀ a b, prior (givenTo a) (givenTo b) → greaterDebt a b) :
    greaterDebt vow swornPromise := transfer vow swornPromise (by simpa [vowed, sworn] using ranking)

/-- II-II.89.8, ad 1. Aquinas identifies the recipient as the feature omitted by the comparison with a simple promise. Lombard’s definition supplies an attested promise made to God, which excludes interpreting the vow as testimony only to promises lacking that recipient. -/
theorem lombards_definition_places_a_proper_vow_among_promises_whose_recipient_is_god
    {U P : Type}
    (v : U)
    (attests : U → P → Prop)
    (voluntary toGod concerningGod : P → Prop)
    (proper : Lombard.IsProperVow attests voluntary toGod concerningGod v) :
    ¬ (∀ p, attests v p → ¬ toGod p) := (Lombard.a_proper_vow_attests_a_voluntary_promise_to_god_concerning_the_things_of_god v attests voluntary toGod concerningGod proper).2

/-- II-II.89.8, ad 2. Aquinas appeals to two immutable things. When each independently supports the undertaking, the combined assurance can contain both without requiring a strict order of strength between the grounds. -/
theorem two_grounds_of_assurance_can_coincide_without_one_of_them_outranking_the_other
    {G : Type}
    (supports : G → Prop)
    (outranks : G → G → Prop)
    (promise witness : G)
    (first : supports promise)
    (second : supports witness)
    (equalFirmness : ¬ outranks witness promise) :
    (supports promise ∧ supports witness) ∧ ¬ outranks witness promise := ⟨⟨first, second⟩, equalFirmness⟩

/-- II-II.89.8, ad 3. The reply distinguishes agency from the recipient. Establishing firmness by the vower’s deliberation does not exhaust the grounds when fidelity to God is also operative. -/
theorem deliberation_belongs_to_the_person_vowing_while_the_divine_recipient_supplies_a_distinct_ground_of_fidelity
    {G : Type}
    (groundsVow deliberationOfAgent : G → Prop)
    (divineFidelity : G)
    (recipient : groundsVow divineFidelity)
    (distinction : ¬ deliberationOfAgent divineFidelity) :
    ¬ (∀ g, groundsVow g → deliberationOfAgent g) := fun h => distinction (h divineFidelity recipient)

end Aquinas.SincereIntentionAndTheTwoDebtsOfAnOathDisputed
