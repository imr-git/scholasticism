import Scholasticism.Lombard.AngelicInnocenceArguments
namespace Lombard

/-- II.5.3–5. SCTA pll2d5c3-d1e3514, pll2d5c4-d1e3514, pl-l2d5c5-d1e106. Initially innocent recipients distinguish healing from help to progress. -/
theorem an_innocent_angel_can_need_assistance_without_needing_to_be_restored_from_fault {Angel : Type}
    (angel : Angel)
    (vicious needsHealing attainsPerfectLove aided : Angel → Prop)
    (innocence : ¬ vicious angel)
    (restoration : ∀ x, needsHealing x → vicious x)
    (love : attainsPerfectLove angel)
    (cooperation : ∀ x, attainsPerfectLove x → aided x) :
    aided angel ∧ ¬ needsHealing angel := by
  exact ⟨cooperation angel love, fun h => innocence (restoration angel h)⟩

/-- II.5.6. SCTA pll2d5c6-d1e3523, pll2d5c6-d1e3526, pll2d5c6-d1e3529. Alternative chronologies of confirmation exclude different temporal comparisons. -/
theorem a_reward_given_before_later_service_is_not_temporally_earned_by_that_service
    (eventTime meritTime laterService : Nat)
    (simultaneous : meritTime = eventTime)
    (afterReward : eventTime < laterService) :
    ¬ (meritTime < eventTime) ∧ ¬ (laterService < eventTime) := by
  omega

/-- II.6.5. SCTA pll2d6c5-d1e3517. The tentative suggestion of alternating guards distinguishes continuous occupation from a permanent individual guard. -/
theorem occupation_of_a_prison_at_every_time_need_not_fix_which_spirit_is_there {Time Spirit : Type}
    (inPrison : Spirit → Time → Prop)
    (staffed : ∀ t, ∃ s, inPrison s t)
    (rotation : ∀ s, ∃ t, ¬ inPrison s t) :
    (∀ t, ∃ s, inPrison s t) ∧ ¬ (∃ s, ∀ t, inPrison s t) := by
  refine ⟨staffed, ?_⟩
  rintro ⟨s, permanent⟩
  obtain ⟨t, away⟩ := rotation s
  exact away (permanent t)

/-- II.6.6. SCTA pll2d6c6-d1e3514, pll2d6c6-d1e3529. Across disputed place accounts, later access differs from present access. -/
theorem loss_of_access_now_is_distinct_from_the_future_grant_of_access {Time : Type}
    (present future : Time)
    (canTempt : Time → Prop)
    (bound : ¬ canTempt present)
    (released : canTempt future) :
    present ≠ future ∧ ¬ (∀ t u, canTempt t → canTempt u) := by
  exact ⟨fun same => bound (same ▸ released), fun uniform => bound (uniform future present released)⟩

/-- II.7.2–4. SCTA pll2d7c3-d1e3540, pll2d7c4-d1e3517, pll2d7c4-d1e3534. Jerome’s claim is indexed to creation rather than the later state of confirmation. -/
theorem permanent_good_choice_need_not_be_an_original_impossibility_of_sin {Angel : Type}
    (angel : Angel)
    (canSinAtCreation canSinConfirmed choosesFreely : Angel → Prop)
    (original : canSinAtCreation angel)
    (stable : ¬ canSinConfirmed angel)
    (spontaneous : choosesFreely angel) :
    choosesFreely angel ∧ ¬ (∀ a, ¬ canSinConfirmed a → ¬ canSinAtCreation a) := by
  exact ⟨spontaneous, fun general => general angel stable original⟩

/-- II.7.5. SCTA pll2d7c5-d1e3514, pll2d7c5-d1e3517, pll2d7c5-d1e3523. Fallen spirits have some temporal knowledge from sources other than moral rectitude. -/
theorem empirical_knowledge_can_survive_the_loss_of_a_good_will {Spirit Fact : Type}
    (fallen : Spirit)
    (event : Fact)
    (experienced knows : Spirit → Fact → Prop)
    (goodWill : Spirit → Prop)
    (occasion : experienced fallen event)
    (learning : ∀ s f, experienced s f → knows s f)
    (corruption : ¬ goodWill fallen) :
    knows fallen event ∧ ¬ (∀ s, knows s event → goodWill s) := by
  have knowledge := learning fallen event occasion
  exact ⟨knowledge, fun moral => corruption (moral fallen knowledge)⟩

/-- II.7.10. SCTA pll2d7c10-d1e3514, pll2d7c10-d1e3517. The walking and flying examples distinguish natural ability and permission. -/
theorem a_prohibition_and_a_natural_impossibility_block_performance_in_different_ways {Work : Type}
    (walking flying : Work)
    (natural permitted executable : Work → Prop)
    (capacity : natural walking)
    (barred : ¬ permitted walking)
    (noWings : ¬ natural flying)
    (leave : permitted flying)
    (requiresBoth : ∀ x, executable x → natural x ∧ permitted x) :
    (natural walking ∧ ¬ executable walking) ∧ (permitted flying ∧ ¬ executable flying) := by
  exact ⟨⟨capacity, fun h => barred (requiresBoth walking h).2⟩, ⟨leave, fun h => noWings (requiresBoth flying h).1⟩⟩

/-- II.5 c.5, SCTA pl-l2d5c5-d1e104, pl-l2d5c5-d1e106. Reply to the objection from absent assistance. -/
theorem a_voluntary_fall_can_be_imputed_without_imputing_the_absence_of_grace {Stage : Type}
    (initial : Stage)
    (canStand canAdvance hasGrace deservesGrace : Stage → Prop)
    (fellWillingly culpable : Prop)
    (standing : canStand initial)
    (unassisted : ¬ hasGrace initial)
    (advance : ∀ s, canAdvance s → hasGrace s)
    (merit : ∀ s, deservesGrace s → canAdvance s)
    (turned : fellWillingly)
    (imputes : canStand initial → fellWillingly → culpable) :
    culpable ∧ ¬ deservesGrace initial := by
  obtain ⟨able, _, unearned⟩ := standing_and_meritorious_advance_have_different_conditions initial canStand canAdvance hasGrace deservesGrace standing unassisted advance merit
  exact ⟨imputes able turned, unearned⟩

/-- II.6 c.4, SCTA pll2d6c4-d1e3514. Mammon is named for the use of riches, without the authority to distribute or remove riches at will. -/
theorem ability_to_use_wealth_for_temptation_does_not_give_disposal_of_every_fortune {Fortune : Type}
    (occasion withheld : Fortune)
    (uses mayAssign : Fortune → Prop)
    (temptation : uses occasion)
    (limit : ¬ mayAssign withheld) :
    (∃ x, uses x) ∧ ¬ (∀ x, mayAssign x) := by
  exact ⟨⟨occasion, temptation⟩, fun unrestricted => limit (unrestricted withheld)⟩

/-- II.7 c.2. Jerome’s words supply a proposed reading, followed by Lombard’s qualified answer. SCTA pll2d7c2-d1e3517, pll2d7c2-d1e3532. -/
theorem the_opposed_angelic_cases_refute_a_uniform_two_way_test_for_free_choice {Agent : Type}
    (confirmed hardened : Agent)
    (free mayTurnGood mayTurnEvil : Agent → Prop)
    (freeGood : free confirmed)
    (freeEvil : free hardened)
    (grace : ¬ mayTurnEvil confirmed)
    (obduracy : ¬ mayTurnGood hardened) :
    ¬ (∀ a, free a → mayTurnEvil a) ∧ ¬ (∀ a, free a → mayTurnGood a) := by
  exact ⟨fun rule => grace (rule confirmed freeGood), fun rule => obduracy (rule hardened freeEvil)⟩

/-- II.5 c.1. The account of blindness distinguishes assistance never added from a prior grace removed. SCTA pll2d5c1-d1e3526. -/
theorem grace_never_previously_bestowed_cannot_have_been_withdrawn_as_the_cause_of_angelic_aversion {Angel : Type}
    (fallen : Angel)
    (previouslyGiven nowWithheld withdrawn : Angel → Prop)
    (neverGiven : ¬ previouslyGiven fallen)
    (left : nowWithheld fallen)
    (withdrawal : ∀ a, withdrawn a → previouslyGiven a) :
    ¬ withdrawn fallen ∧ ¬ (∀ a, nowWithheld a → withdrawn a) := by
  have noLoss : ¬ withdrawn fallen := fun h => neverGiven (withdrawal fallen h)
  exact ⟨noLoss, fun uniform => noLoss (uniform fallen left)⟩

/-- II.7. Augustine contrasts different results as reported in Exodus before discussing permission and purpose. SCTA pll2d7c6-d1e3519. -/
theorem success_in_the_serpent_case_and_failure_in_the_gnat_case_exclude_unrestricted_power {Sign : Type}
    (serpent gnats : Sign)
    (accomplished : Sign → Prop)
    (first : accomplished serpent)
    (thirdPlague : ¬ accomplished gnats) :
    serpent ≠ gnats ∧ ¬ (∀ p, accomplished p) ∧ (∃ p, accomplished p) := by
  exact ⟨fun same => thirdPlague (same ▸ first), fun all => thirdPlague (all gnats), ⟨serpent, first⟩⟩

/-- II.5. Lombard distinguishes the common capacity bestowed at creation from its opposite later exercises. SCTA pll2d5c2-d1e3514. -/
theorem a_shared_original_capacity_does_not_select_either_of_the_subsequent_angelic_choices {Angel : Type}
    (faithful fallen : Angel)
    (canDiscern canChoose laterTurnsToGod : Angel → Prop)
    (creation : ∀ a, canDiscern a ∧ canChoose a)
    (conversion : laterTurnsToGod faithful)
    (aversion : ¬ laterTurnsToGod fallen) :
    faithful ≠ fallen ∧ ¬ (∀ a, canDiscern a ∧ canChoose a → laterTurnsToGod a) ∧ ¬ (∀ a, canDiscern a ∧ canChoose a → ¬ laterTurnsToGod a) := by
  exact ⟨fun same => aversion (same ▸ conversion), fun forced => aversion (forced fallen (creation fallen)), fun forced => forced faithful (creation faithful) conversion⟩

/-- II.6. Gregory reads the surrounding stones as other angels. Lombard distinguishes the single personal subject of Isaiah from a whole order; the dragon is accompanied by consenting followers in the continuation. Compare pll2d6c2-d1e3514. SCTA pll2d6c1-d1e3559. -/
theorem a_single_leading_spirit_in_the_dragon_image_does_not_make_the_fall_solitary {Spirit End : Type}
    (leader follower : Spirit)
    (equalPower imitation : End)
    (aim : Spirit → End)
    (falls : Spirit → Prop)
    (assentsTo : Spirit → Spirit → Prop)
    (different : follower ≠ leader)
    (leading : falls leader)
    (assent : assentsTo follower leader)
    (companions : ∀ p, assentsTo p leader → falls p)
    (ambition : aim leader = equalPower)
    (contrast : equalPower ≠ imitation) :
    (falls leader ∧ aim leader ≠ imitation) ∧ (∃ p, p ≠ leader ∧ falls p ∧ assentsTo p leader) ∧ ¬ (∀ p, falls p → p = leader) := by
  have joins := companions follower assent
  exact ⟨⟨leading, fun eq => contrast (ambition.symm.trans eq)⟩, ⟨follower, different, joins, assent⟩, fun alone => different (alone follower joins)⟩

/-- II.6. The heavenly description in Ephesians is interpreted as the nearby air, while expulsion from heaven concerns the empyrean. The air is in turn assigned as prison until judgment. Compare pll2d6c2-d1e3514 and pll2d6c3-d1e3514. SCTA pll2d6c2-d1e3546. -/
theorem being_cast_out_of_the_empyrean_is_compatible_with_dwelling_in_the_air_called_heaven {Sense Place Stage : Type}
    (expulsion struggle : Sense)
    (empyrean air pit : Place)
    (now futureVerdict : Stage)
    (denotes : Sense → Place)
    (assigned : Stage → Place)
    (former : denotes expulsion = empyrean)
    (paul : denotes struggle = air)
    (apart : empyrean ≠ air)
    (present : assigned now = air)
    (sentence : assigned futureVerdict = pit)
    (change : air ≠ pit) :
    denotes expulsion ≠ denotes struggle ∧ assigned now = denotes struggle ∧ assigned now ≠ denotes expulsion ∧ now ≠ futureVerdict := by
  have difference : denotes expulsion ≠ denotes struggle := fun same => apart (former.symm.trans (same.trans paul))
  have current := present.trans paul.symm
  exact ⟨difference, current, fun eq => difference (eq.symm.trans current), fun same => change (present.symm.trans ((congrArg assigned same).trans sentence))⟩

/-- II.6. The Christological reason for retaining an occupied lower prison concerns persons released and left there. It is distinct from the probable schedule of particular angelic guards. SCTA pll2d6c5-d1e3517. -/
theorem the_release_of_just_captives_and_retention_of_the_unjust_excludes_a_universal_emptying {Person : Type}
    (just unjust : Person)
    (formerlyHeld broughtOut remains : Person → Prop)
    (righteous : formerlyHeld just ∧ broughtOut just)
    (wicked : formerlyHeld unjust ∧ remains unjust)
    (retention : ∀ p, remains p → ¬ broughtOut p) :
    just ≠ unjust ∧ (∃ p, formerlyHeld p ∧ broughtOut p) ∧ (∃ p, formerlyHeld p ∧ ¬ broughtOut p) ∧ ¬ (∀ p, formerlyHeld p → broughtOut p) := by
  have left := retention unjust wicked.2
  exact ⟨fun eq => left (eq ▸ righteous.2), ⟨just, righteous⟩, ⟨unjust, wicked.1, left⟩, fun emptied => left (emptied unjust wicked.1)⟩

/-- II.7. Applying an unrestricted two-way test to the two settled conditions would remove freedom from both. Their spontaneous activity supplies the principle by which Lombard rejects the test. Compare pll2d7c2-d1e3517 and pll2d7c2-d1e3532. SCTA pll2d7c2-d1e3514. -/
theorem an_all_times_reading_of_jeromes_two_way_choice_would_remove_freedom_from_each_kind_of_angel {Agent : Type}
    (confirmed hardened : Agent)
    (spontaneous free mayTurnGood mayTurnEvil : Agent → Prop)
    (willing : spontaneous confirmed ∧ spontaneous hardened)
    (liberty : ∀ p, spontaneous p → free p)
    (grace : ¬ mayTurnEvil confirmed)
    (obduracy : ¬ mayTurnGood hardened) :
    ((∀ p, free p → mayTurnGood p ∧ mayTurnEvil p) → ¬ free confirmed ∧ ¬ free hardened) ∧ (free confirmed ∧ free hardened) ∧ ¬ (∀ p, free p → mayTurnEvil p) ∧ ¬ (∀ p, free p → mayTurnGood p) := by
  have good := liberty confirmed willing.1
  have bad := liberty hardened willing.2
  have limits := the_opposed_angelic_cases_refute_a_uniform_two_way_test_for_free_choice confirmed hardened free mayTurnGood mayTurnEvil good bad grace obduracy
  exact ⟨fun test => ⟨fun h => grace ((test confirmed h).2), fun h => obduracy ((test hardened h).1)⟩, ⟨good, bad⟩, limits⟩

/-- II.7. Lombard distinguishes increased liberty from servitude to sin in the confirmed angel and damaged liberty in the hardened angel. Both lack a contrary moral direction, with different objects excluded. SCTA pll2d7c3-d1e3519. -/
theorem having_a_single_available_moral_direction_does_not_make_the_confirmed_and_hardened_equally_free_from_sin {Agent Direction : Type}
    (confirmed hardened : Agent)
    (good evil : Direction)
    (can : Agent → Direction → Prop)
    (enslaved : Agent → Prop)
    (opposition : good ≠ evil)
    (confirmedDirection : ∀ d, can confirmed d ↔ d = good)
    (hardenedDirection : ∀ d, can hardened d ↔ d = evil)
    (liberation : ¬ enslaved confirmed)
    (bondage : enslaved hardened) :
    (∃ d, can confirmed d ∧ (∀ x, can confirmed x → x = d)) ∧ (∃ d, can hardened d ∧ (∀ x, can hardened x → x = d)) ∧ (¬ can confirmed evil ∧ ¬ can hardened good) ∧ ¬ (enslaved confirmed ↔ enslaved hardened) := by
  refine ⟨⟨good, (confirmedDirection good).2 rfl, fun x h => (confirmedDirection x).1 h⟩, ⟨evil, (hardenedDirection evil).2 rfl, fun x h => (hardenedDirection x).1 h⟩, ?_, fun alike => liberation (alike.2 bondage)⟩
  exact ⟨fun h => opposition ((confirmedDirection evil).1 h).symm, fun h => opposition ((hardenedDirection good).1 h)⟩

/-- II.7. Augustine’s contrast between the two plagues constrains the inference to unbounded power. The reported purpose of warning the faithful also constrains the inference from impressive results to admirable ends. Compare pll2d7c6-d1e3519. SCTA pll2d7c6-d1e3514. -/
theorem the_magicians_power_to_perform_a_permitted_sign_does_not_make_it_a_worthy_object_of_ambition {Sign : Type}
    (serpent gnats : Sign)
    (accomplished permitted warns toBeSought : Sign → Prop)
    (serpentSign : accomplished serpent)
    (thirdPlague : ¬ accomplished gnats)
    (bound : ∀ x, accomplished x → permitted x)
    (lesson : warns serpent)
    (caution : ∀ x, warns x → ¬ toBeSought x) :
    (permitted serpent ∧ warns serpent ∧ ¬ toBeSought serpent) ∧ ¬ (∀ x, accomplished x → toBeSought x) ∧ ¬ (∀ x, accomplished x) := by
  have restricted := success_in_the_serpent_case_and_failure_in_the_gnat_case_exclude_unrestricted_power serpent gnats accomplished serpentSign thirdPlague
  have discouraged := caution serpent lesson
  exact ⟨⟨bound serpent serpentSign, lesson, discouraged⟩, fun glorify => discouraged (glorify serpent serpentSign), restricted.2.1⟩

/-- II.7. Isidore distinguishes holy angels being taught by God from three sources for fallen angels. Augustine explains an ordered disclosure by a holy angel. An experienced temporal truth need not have arrived by that disclosure. SCTA pll2d7c5-d1e3523. SCTA pll2d7c5-d1e3517. -/
theorem a_truth_known_by_experience_and_a_truth_disclosed_by_a_holy_angel_need_not_be_known_in_the_same_way {Spirit Fact : Type}
    (holy fallen : Spirit)
    (observed reported : Fact)
    (experienced knows taughtByGod : Spirit → Fact → Prop)
    (goodWill : Spirit → Prop)
    (discloses : Spirit → Spirit → Fact → Prop)
    (experience : experienced fallen observed)
    (learning : ∀ s f, experienced s f → knows s f)
    (loss : ¬ goodWill fallen)
    (holyWill : goodWill holy)
    (firstSource : taughtByGod holy reported)
    (commission : discloses holy fallen reported)
    (transmission : ∀ h s f, taughtByGod h f → discloses h s f → knows s f)
    (independent : ¬ discloses holy fallen observed) :
    (knows fallen observed ∧ knows fallen reported ∧ holy ≠ fallen ∧ observed ≠ reported) ∧ ¬ (∀ f, knows fallen f → discloses holy fallen f) ∧ ¬ (∀ s, knows s observed → goodWill s) := by
  have acquired := empirical_knowledge_can_survive_the_loss_of_a_good_will fallen observed experienced knows goodWill experience learning loss
  have received := transmission holy fallen reported firstSource commission
  have spirits : holy ≠ fallen := fun eq => loss (eq ▸ holyWill)
  have facts : observed ≠ reported := fun eq => independent (eq.symm ▸ commission)
  exact ⟨⟨acquired.1,received,spirits,facts⟩,fun rule => independent (rule observed acquired.1),acquired.2⟩

/-- II.7. Augustine adds advance reports of actions the speaker itself intends. That case supplies a further explanation for an apparently prophetic success without entailing knowledge of other agents’ future acts. SCTA pll2d7c5-d1e3523. -/
theorem announcing_an_intended_deed_can_give_the_appearance_of_divination_without_a_disclosure_about_someone_elses_future {Spirit Event : Type}
    (speaker : Spirit)
    (planned other : Event)
    (intends announces knowsPlan : Spirit → Event → Prop)
    (willOccur : Event → Prop)
    (revealedExternally : Spirit → Event → Prop)
    (purpose : intends speaker planned)
    (selfKnowledge : ∀ s x, intends s x → knowsPlan s x)
    (report : announces speaker planned)
    (fulfilled : willOccur planned)
    (ownSource : ¬ revealedExternally speaker planned)
    (outside : ¬ knowsPlan speaker other) :
    (knowsPlan speaker planned ∧ announces speaker planned ∧ willOccur planned ∧ planned ≠ other) ∧ ¬ (∀ s x, announces s x → willOccur x → revealedExternally s x) ∧ ¬ (∀ x, knowsPlan speaker x) := by
  have known := selfKnowledge speaker planned purpose
  have different : planned ≠ other := fun eq => outside (eq ▸ known)
  exact ⟨⟨known,report,fulfilled,different⟩,fun infers => ownSource (infers speaker planned report fulfilled),fun all => outside (all other)⟩

/-- II.7. Augustine denies that visible matter obeys the fallen spirits at a nod. The preceding serpent and gnats supply a counterinstance to an unrestricted power to realize what they attempt. SCTA pll2d7c7-d1e3514. -/
theorem the_failure_at_the_gnats_excludes_matter_obeying_the_magicians_at_every_command {Sign : Type}
    (serpent gnats : Sign)
    (attempted accomplished : Sign → Prop)
    (obeysAtEveryCommand : Prop)
    (success : accomplished serpent)
    (failure : ¬ accomplished gnats)
    (request : attempted gnats)
    (unrestricted : obeysAtEveryCommand → ∀ x, attempted x → accomplished x) :
    (serpent ≠ gnats ∧ (∃ x, accomplished x) ∧ ¬ obeysAtEveryCommand) ∧ ¬ (∀ x, attempted x → accomplished x) := by
  have powers := success_in_the_serpent_case_and_failure_in_the_gnat_case_exclude_unrestricted_power serpent gnats accomplished success failure
  have refused : ¬ (∀ x, attempted x → accomplished x) := fun all => failure (all gnats request)
  exact ⟨⟨powers.1,powers.2.2,fun h => refused (unrestricted h)⟩,refused⟩

/-- II.7. Augustine compares the parent and the farmer with the angel who brings the appropriate materials together. External action can affect the occasion of generation without conferring original creation on these ministers. SCTA pll2d7c8-d1e3514. -/
theorem the_parent_the_farmer_and_the_angel_can_supply_conditions_for_growth_without_creating_the_principles_they_use {Act Seed : Type}
    (parenting cultivation angelicWork : Act)
    (uses : Act → Seed → Prop)
    (helpsGeneration createsFromNothing : Act → Prop)
    (parentSeed : ∃ s, uses parenting s)
    (farmerSeed : ∃ s, uses cultivation s)
    (angelSeed : ∃ s, uses angelicWork s)
    (occasion : ∀ x s, uses x s → helpsGeneration x)
    (creation : ∀ x, createsFromNothing x → ∀ s, ¬ uses x s) :
    (helpsGeneration parenting ∧ ¬ createsFromNothing parenting) ∧ (helpsGeneration cultivation ∧ ¬ createsFromNothing cultivation) ∧ (helpsGeneration angelicWork ∧ ¬ createsFromNothing angelicWork) ∧ ¬ (∀ x, helpsGeneration x → createsFromNothing x) := by
  have cases (x : Act) (seeds : ∃ s, uses x s) : helpsGeneration x ∧ ¬ createsFromNothing x := by
    obtain ⟨s,h⟩ := seeds
    exact ⟨occasion x s h,seed_mediation_is_not_creation_from_nothing x uses createsFromNothing ⟨s,h⟩ creation⟩
  have parentCase := cases parenting parentSeed
  exact ⟨parentCase,cases cultivation farmerSeed,cases angelicWork angelSeed,fun rule => parentCase.2 (rule parenting parentCase.1)⟩

/-- II.7. Pauline planting and watering distinguish an external ministry from God giving increase. The chapter also cites preaching by a good or self-interested person. Neither minister’s moral character supplies the interior cause. SCTA pll2d7c9-d1e3514. -/
theorem a_preacher_can_serve_the_inward_formation_of_a_mind_without_exercising_the_justifying_office_of_its_creator {Agent Patient : Type}
    (god sincere opportunist : Agent)
    (hearer : Patient)
    (preaches judgesRightMotive : Agent → Prop)
    (servesOutwardly formsInwardly : Agent → Patient → Prop)
    (preachers : preaches sincere ∧ preaches opportunist)
    (motives : judgesRightMotive sincere ∧ ¬ judgesRightMotive opportunist)
    (office : ∀ p, preaches p → servesOutwardly p hearer)
    (creatures : sincere ≠ god ∧ opportunist ≠ god)
    (unique : ∀ p h, formsInwardly p h → p = god)
    (gift : formsInwardly god hearer) :
    (sincere ≠ opportunist ∧ servesOutwardly sincere hearer ∧ servesOutwardly opportunist hearer) ∧ (formsInwardly god hearer ∧ ¬ formsInwardly sincere hearer ∧ ¬ formsInwardly opportunist hearer) ∧ ¬ (∀ p h, servesOutwardly p h → formsInwardly p h) := by
  have service := office sincere preachers.1
  have limit : ¬ formsInwardly sincere hearer := fun h => creatures.1 (unique sincere hearer h)
  exact ⟨⟨fun eq => motives.2 (eq ▸ motives.1),service,office opportunist preachers.2⟩,⟨gift,limit,fun h => creatures.2 (unique opportunist hearer h)⟩,fun all => limit (all sincere hearer service)⟩

/-- II.5. Lombard calls the presence of beatitude at confirmation established on the authority of many witnesses. Both schools confess the same event while giving opposite verdicts on whether it was merited at that instant. SCTA pll2d5c6-d1e3519. -/
theorem the_shared_confession_of_beatitude_at_confirmation_does_not_decide_whether_the_act_at_confirmation_earns_it {Account : Type}
    (atOnce later : Account)
    (agreesWithAuthorities blessedAtConfirmation meritsAtConfirmation : Account → Prop)
    (reported : agreesWithAuthorities atOnce ∧ agreesWithAuthorities later)
    (date : ∀ x, agreesWithAuthorities x → blessedAtConfirmation x)
    (division : meritsAtConfirmation atOnce ∧ ¬ meritsAtConfirmation later) :
    (blessedAtConfirmation atOnce ∧ blessedAtConfirmation later) ∧ atOnce ≠ later ∧ ¬ (∀ x, blessedAtConfirmation x → meritsAtConfirmation x) ∧ ¬ (∀ x, blessedAtConfirmation x → ¬ meritsAtConfirmation x) := by
  have first := date atOnce reported.1
  have second := date later reported.2
  have distinct : atOnce ≠ later := fun e => division.2 (e ▸ division.1)
  exact ⟨⟨first,second⟩,distinct,fun earns => division.2 (earns later second),fun denies => denies atOnce first division.1⟩

/-- II.5. On the first opinion grace given at confirmation is meritorious of the reward simultaneously conferred. The priority asserted is causal and is not a claim that the earlier service of angels had already earned glory. SCTA pll2d5c6-d1e3526. -/
theorem causal_priority_can_be_asserted_at_a_common_instant_without_putting_either_that_merit_or_the_later_service_before_confirmation {Time : Type}
    (merit reward ministry : Time)
    (instant : Time → Nat)
    (grounds : Time → Time → Prop)
    (simultaneous : instant merit = instant reward)
    (afterward : instant reward < instant ministry)
    (reason : grounds merit reward) :
    (grounds merit reward ∧ ¬ instant merit < instant reward) ∧ (instant reward < instant ministry ∧ ¬ instant ministry < instant reward) ∧ ¬ (∀ x y, grounds x y → instant x < instant y) := by
  have order := a_reward_given_before_later_service_is_not_temporally_earned_by_that_service (instant reward) (instant merit) (instant ministry) simultaneous afterward
  exact ⟨⟨reason,order.1⟩,⟨afterward,order.2⟩,fun all => order.1 (all merit reward reason)⟩

/-- II.5. Lombard prefers later service as earning the beatitude already given. In the Scriptum Aquinas calls the soldier illustration inappropriate for essential beatitude but permits an accidental joy about those saved through angelic ministry. SCTA pll2d5c6-d1e3529. -/
theorem the_soldiers_later_service_and_the_angels_later_joy_give_different_objects_to_the_two_accounts_of_reward {Act Good : Type}
    (ministry : Act)
    (essential addedJoy : Good)
    (possessedBefore earnedInPreferred earnedInCommentary : Act → Good → Prop)
    (gift : possessedBefore ministry essential)
    (master : earnedInPreferred ministry essential)
    (limit : ∀ x g, possessedBefore x g → g = essential → ¬ earnedInCommentary x g)
    (fruit : earnedInCommentary ministry addedJoy) :
    (possessedBefore ministry essential ∧ earnedInPreferred ministry essential ∧ ¬ earnedInCommentary ministry essential) ∧ addedJoy ≠ essential ∧ ¬ (∀ x g, earnedInPreferred x g ↔ earnedInCommentary x g) := by
  have excluded := limit ministry essential gift rfl
  have different : addedJoy ≠ essential := fun e => excluded (e ▸ fruit)
  exact ⟨⟨gift,master,excluded⟩,different,fun same => excluded ((same ministry essential).1 master)⟩

/-- II.6. The two clauses introducing the rank of Lucifer differ in strength. Every other fallen angel was less excellent, and no standing angel was more excellent. SCTA pll2d6c1-d1e3514. -/
theorem the_opening_comparison_places_every_angel_at_or_below_lucifer_and_any_distinct_equal_among_those_who_stood {Angel : Type}
    (lucifer : Angel)
    (rank : Angel → Nat)
    (stood : Angel → Prop)
    (fallen : ∀ x, ¬ stood x → x ≠ lucifer → rank x < rank lucifer)
    (steadfast : ∀ x, stood x → ¬ rank lucifer < rank x) :
    (∀ x, rank x ≤ rank lucifer) ∧ (∀ x, x ≠ lucifer → rank x = rank lucifer → stood x) := by
  constructor
  · intro x
    by_cases same : x = lucifer
    · simp [same]
    · by_cases remains : stood x
      · exact Nat.le_of_not_lt (steadfast x remains)
      · exact Nat.le_of_lt (fallen x remains same)
  · intro x other level
    apply Classical.byContradiction
    intro failed
    have lower := fallen x failed other
    omega

/-- II.6. Gregory distinguishes Genesis on the human image from Ezekiel’s seal of likeness. The more subtle nature can express the image more fully even when its bearer’s ambition is contrary to imitation in will. SCTA pll2d6c1-d1e3517. -/
theorem the_seal_of_likeness_expresses_natural_excellence_even_in_one_who_fails_to_imitate_god_in_will {Bearer : Type}
    (angel human : Bearer)
    (subtlety image : Bearer → Nat)
    (seeksPower imitates : Bearer → Prop)
    (nature : subtlety human < subtlety angel)
    (expression : ∀ x y, subtlety x < subtlety y → image x < image y)
    (ambition : seeksPower angel)
    (distinction : ∀ x, seeksPower x → ¬ imitates x) :
    (image human < image angel ∧ ¬ imitates angel) ∧ ¬ (∀ x, image human < image x → imitates x) := by
  have clearer := expression human angel nature
  have will := distinction angel ambition
  exact ⟨⟨clearer,will⟩,fun moral => will (moral angel clearer)⟩

/-- II.6. Gregory relates the nine named stones to the nine angelic orders and makes every host subject to the first angel. Lombard reads every other angel as his covering and calls him brighter by comparison. SCTA pll2d6c1-d1e3559. -/
theorem the_stones_read_as_all_the_angelic_hosts_extend_the_strict_comparison_to_every_other_angel {Angel Host Stone : Type}
    (lucifer : Angel)
    (rank : Angel → Nat)
    (inHost : Angel → Host → Prop)
    (signifies : Stone → Host → Prop)
    (beneath : Host → Angel → Prop)
    (orders : ∀ x, x ≠ lucifer → ∃ h, inHost x h)
    (stones : ∀ h, ∃ s, signifies s h)
    (covering : ∀ s h, signifies s h → beneath h lucifer)
    (comparison : ∀ x h, x ≠ lucifer → inHost x h → beneath h lucifer → rank x < rank lucifer) :
    (∀ x, x ≠ lucifer → rank x < rank lucifer) ∧ (∀ x, rank x = rank lucifer → x = lucifer) := by
  have strict : ∀ x, x ≠ lucifer → rank x < rank lucifer := by
    intro x other
    obtain ⟨h,member⟩ := orders x other
    obtain ⟨s,stone⟩ := stones h
    exact comparison x h other member (covering s h stone)
  refine ⟨strict,?_⟩
  intro x equal
  apply Classical.byContradiction
  intro other
  have lower := strict x other
  omega

/-- II.6. Isidore explicitly construes the beginning of the ways of God as priority of angelic order and excludes a temporal interval by that title. Lombard cites Job to support precedence in excellence. SCTA pll2d6c1-d1e3517. -/
theorem primacy_of_order_in_the_reading_of_job_does_not_require_that_the_first_angel_was_created_at_an_earlier_instant {Angel : Type}
    (lucifer other : Angel)
    (rank created : Angel → Nat)
    (otherAngel : other ≠ lucifer)
    (preeminence : ∀ x, x ≠ lucifer → rank x < rank lucifer)
    (commonOrigin : created lucifer = created other) :
    (rank other < rank lucifer ∧ ¬ created lucifer < created other) ∧ ¬ (∀ x y, rank y < rank x → created x < created y) := by
  have higher := preeminence other otherAngel
  have together : ¬ created lucifer < created other := by omega
  exact ⟨⟨higher,together⟩,fun earlier => together (earlier lucifer other higher)⟩

/-- II.6. The present-tense distribution of government in each of the three named classes entails a distinct superior and subject in each. The end of this government concerns every one of these ordered pairs. It does not by itself settle a future office across orders. SCTA pll2d6c4-d1e3514. -/
theorem the_three_present_orders_attest_distinct_superiors_and_subjects_without_perpetuating_any_case_of_peer_rule {Person Order Stage : Type}
    (fallen : Order)
    (present final : Stage)
    (kind : Person → Order)
    (governs : Stage → Person → Person → Prop)
    (instances : ∀ k, ∃ x y, kind x = k ∧ kind y = k ∧ governs present x y)
    (strict : ∀ x, ¬ governs present x x)
    (peerEnd : ∀ x y, kind x = kind y → ¬ governs final x y) :
    (∀ k, ∃ x y, kind x = k ∧ kind y = k ∧ x ≠ y ∧ governs present x y ∧ ¬ governs final x y) ∧ present ≠ final ∧ ¬ (∀ x y, governs present x y → governs final x y) ∧ (∀ x y, governs final x y → kind x ≠ kind y) := by
  have change : ∀ k, ∃ x y, kind x = k ∧ kind y = k ∧ x ≠ y ∧ governs present x y ∧ ¬ governs final x y := by
    intro k
    obtain ⟨x,y,hx,hy,rules⟩ := instances k
    exact ⟨x,y,hx,hy,fun e => strict y (e ▸ rules),rules,peerEnd x y (hx.trans hy.symm)⟩
  obtain ⟨x,y,_,_,_,before,after⟩ := change fallen
  exact ⟨change,fun e => after (e ▸ before),fun all => after (all x y before),fun u v rules same => peerEnd u v same rules⟩

end Lombard
