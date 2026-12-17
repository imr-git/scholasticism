import Scholasticism.Aquinas.ConsentAndTheProgressOfEnvyDisputed
import Scholasticism.Aquinas.CharityAndDiscord

namespace Aquinas.ConcordDisagreementAndVaingloryDisputed

/-- II-II.37.1, arg. 1. The objection starts from the divine will as primary rule and refuses to treat every divergence from a neighbor’s preference as a breach. -/
theorem a_neighbors_preference_taken_alone_need_not_impose_a_rule_on_another_will
    {P : Type}
    (dissentsFromNeighbor violatesPrimaryRule sinful : P → Prop)
    (dissenter : P)
    (difference : dissentsFromNeighbor dissenter)
    (independence : ¬ violatesPrimaryRule dissenter)
    (ruleOfSin : ∀ p, sinful p → violatesPrimaryRule p) :
    ∃ p, dissentsFromNeighbor p ∧ ¬ sinful p := ⟨dissenter, difference, fun h => independence (ruleOfSin dissenter h)⟩

/-- II-II.37.1, arg. 2. The objector notes the division of Pharisees and Sadducees over resurrection after Paul spoke and takes his intervention as permissible. -/
theorem pauls_speech_in_acts_twenty_three_tests_the_claim_that_producing_any_disagreement_is_wrong
    {A : Type}
    (producesDisagreement wrongful : A → Prop)
    (testimony : A)
    (acts : producesDisagreement testimony)
    (paul : ¬ wrongful testimony) :
    ¬ (∀ a, producesDisagreement a → wrongful a) := fun h => paul (h testimony acts)

/-- II-II.37.1, arg. 3. Acts 15 supplies the dispute. The objector invokes the saints’ freedom from mortal fault to challenge an unconditional generalization. -/
theorem the_disagreement_of_paul_and_barnabas_exposes_the_scope_of_the_generalization_about_disagreement
    {A : Type}
    (disagreement actOfSaint mortal : A → Prop)
    (dispute : A)
    (acts : disagreement dispute ∧ actOfSaint dispute)
    (objection : ∀ a, actOfSaint a → ¬ mortal a) :
    ¬ (∀ a, disagreement a → mortal a) := fun h => objection dispute acts.2 (h dispute acts.1)

/-- II-II.37.1, s. c.. Galatians 5 places dissensions among works of the flesh and speaks of exclusion from the kingdom. The argument links that consequence to mortal fault. -/
theorem the_opposing_argument_reads_galatians_exclusion_from_the_kingdom_as_a_sign_of_mortal_fault
    {A : Type}
    (dissension excludes mortal : A → Prop)
    (galatians : ∀ a, dissension a → excludes a)
    (spiritualLife : ∀ a, excludes a → mortal a) :
    ∀ a, dissension a → mortal a := fun a h => spiritualLife a (galatians a h)

/-- II-II.37.1, ad 1. The reply calls the neighbor’s will a regulated rule insofar as it adheres to the divine will. Departure from it can then be a departure from the primary rule. -/
theorem agreement_with_a_neighbor_binds_derivatively_when_the_neighbor_adheres_to_the_divine_rule
    {P G : Type}
    (adheresToGod : P → Prop)
    (wills : P → G)
    (commanded : G → Prop)
    (rejects : P → G → Prop)
    (departsFromDivineRule : P → Prop)
    (neighbor dissenter : P)
    (conformity : adheresToGod neighbor)
    (sharedObject : rejects dissenter (wills neighbor))
    (derivative : ∀ p, adheresToGod p → commanded (wills p))
    (departure : ∀ p g, commanded g → rejects p g → departsFromDivineRule p) :
    departsFromDivineRule dissenter := departure dissenter (wills neighbor) (derivative neighbor conformity) sharedObject

/-- II-II.37.1, ad 2. Aquinas reads Acts 23 and Matthew 10 as allowing dissolution of agreement in evil while Proverbs 6 condemns the destruction of concord in a good. -/
theorem the_unity_disrupted_in_acts_can_be_distinguished_from_the_unity_proverbs_commands_us_to_preserve
    {U : Type}
    (devotedToGood joinedInEvil preserve mayDisrupt : U → Prop)
    (brotherhood faction : U)
    (charity : devotedToGood brotherhood)
    (council : joinedInEvil faction)
    (protection : ∀ u, devotedToGood u → preserve u)
    (permission : ∀ u, joinedInEvil u → mayDisrupt u) :
    preserve brotherhood ∧ mayDisrupt faction := ⟨protection brotherhood charity, permission faction council⟩

/-- II-II.37.1, ad 3. Aquinas reads Acts 15 as disagreement over a practical judgment, outside what is necessary for salvation. The prior proof about concord applies to the two agents. -/
theorem paul_and_barnabas_can_seek_a_common_good_while_judging_the_means_differently
    {P E M : Type}
    (aimsAt : P → E)
    (judgesMeans : P → M)
    (paul barnabas : P)
    (good : aimsAt paul = aimsAt barnabas)
    (disagreement : judgesMeans paul ≠ judgesMeans barnabas) :
    ¬ (∀ x y, aimsAt x = aimsAt y → judgesMeans x = judgesMeans y) := Aquinas.CharityAndDiscord.disagreement_in_opinion_can_leave_concord_of_wills_intact aimsAt judgesMeans paul barnabas good disagreement

/-- II-II.37.2, arg. 1. The objection cites Proverbs 15 on anger stirring up quarrels, assimilates quarrels to discord, and excludes a second source. -/
theorem proverbs_on_quarrels_excludes_vainglory_as_another_source_only_if_every_quarrel_and_discord_share_a_unique_cause
    {V : Type}
    (causesDiscord : V → Prop)
    (anger vainglory : V)
    (proverbsReading : causesDiscord anger)
    (distinct : anger ≠ vainglory)
    (exclusive : ∀ v w, causesDiscord v → causesDiscord w → v = w) :
    ¬ causesDiscord vainglory := fun h => distinct (exclusive anger vainglory proverbsReading h)

/-- II-II.37.2, arg. 2. Augustine on John describes envy separating and charity uniting. The objection identifies the resulting separation as the sufficient basis for assigning discord to envy. -/
theorem the_objection_from_augustine_associates_the_separation_in_discord_with_envys_divisive_effect
    {V : Type}
    (separates sourcesDiscord : V → Prop)
    (envy : V)
    (augustine : separates envy)
    (identification : ∀ v, separates v → sourcesDiscord v) :
    sourcesDiscord envy := identification envy augustine

/-- II-II.37.2, arg. 3. The objection takes Matthew 12 and Jerome on the decline of divided undertakings as signs that discord itself is capital. -/
theorem the_objection_from_a_divided_kingdom_requires_destructive_consequences_to_indicate_a_capital_source
    {V : Type}
    (dividesEnterprise bringsDownGoods capital : V → Prop)
    (discord : V)
    (division : dividesEnterprise discord)
    (jerome : ∀ v, dividesEnterprise v → bringsDownGoods v)
    (causalTest : ∀ v, bringsDownGoods v → capital v) :
    capital discord := causalTest discord (jerome discord division)

/-- II-II.37.2, s. c.. Gregory is the opposing authority. Taking the relation of daughterhood in the stated genealogy as a source relation gives the attribution. -/
theorem gregorys_genealogy_places_discord_among_the_effects_of_vainglory
    {V : Type}
    (daughterOf arisesFrom : V → V → Prop)
    (discord vainglory : V)
    (gregory : daughterOf discord vainglory)
    (genealogy : ∀ x y, daughterOf x y → arisesFrom x y) :
    arisesFrom discord vainglory := genealogy discord vainglory gregory

/-- II-II.37.2, ad 1. The reply places outward quarrelling under anger and the preference for one’s own will under pride or vainglory. The second account uses the earlier result on inordinate private preference. -/
theorem the_quarrel_and_the_rupture_of_wills_can_have_different_immediate_sources
    {P : Type}
    (privateFirst refusesCommon agrees angry quarrels : P → Prop)
    (person : P)
    (preference : privateFirst person)
    (obstinacy : ∀ p, privateFirst p → refusesCommon p)
    (concord : ∀ p, agrees p → ¬ refusesCommon p)
    (anger : angry person)
    (exterior : ∀ p, angry p → quarrels p) :
    ¬ agrees person ∧ quarrels person := ⟨Aquinas.CharityAndDiscord.inordinate_private_preference_can_fracture_concord privateFirst refusesCommon agrees person preference obstinacy concord, exterior person anger⟩

/-- II-II.37.2, ad 2. Aquinas relates envy to departure from another’s will and vainglory to the private good insisted upon. He gives the latter priority from the priority of the end. -/
theorem the_end_of_discord_and_the_starting_point_of_separation_assign_sources_under_different_respects
    {V R : Type}
    (grounds : V → R)
    (prior : R → R → Prop)
    (principalOver : V → V → Prop)
    (envy vainglory : V)
    (departure destination : R)
    (fromOther : grounds envy = departure)
    (towardOwn : grounds vainglory = destination)
    (finality : prior destination departure)
    (priority : ∀ v w, prior (grounds v) (grounds w) → principalOver v w) :
    principalOver vainglory envy := priority vainglory envy (by simpa [towardOwn, fromOther] using finality)

/-- II-II.37.2, ad 3. Aquinas reads the collapse of an undertaking as the proper effect of division. The formal counterexample distinguishes loss of common efficacy from the generation of distinct vices. -/
theorem loss_of_a_whole_by_division_can_follow_without_any_new_fault_being_generated
    {V F : Type}
    (breaksJointWork : V → Prop)
    (generatesNewFault : V → F → Prop)
    (division : V)
    (loss : breaksJointWork division)
    (noNewKind : ∀ f, ¬ generatesNewFault division f) :
    ¬ (∀ v, breaksJointWork v → ∃ f, generatesNewFault v f) := fun h => let ⟨f, hf⟩ := h division loss; noNewKind f hf

end Aquinas.ConcordDisagreementAndVaingloryDisputed
