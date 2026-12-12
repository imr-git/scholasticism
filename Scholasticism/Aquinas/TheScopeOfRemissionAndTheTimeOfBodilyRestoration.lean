import Scholasticism.Aquinas.ConsentParentalCareAndTheLimitsOfHumanMinistry

namespace Aquinas.TheScopeOfRemissionAndTheTimeOfBodilyRestoration

/-- III.69.1, arg. 1. The objector treats the scope of spiritual rebirth as an exact reversal of the transmission through bodily birth. This symmetry would exclude a voluntary fault that bodily generation did not transmit. -/
theorem an_exact_reversal_of_what_is_transmitted_by_birth_would_extend_only_to_inherited_fault
    {F : Type}
    (chosen : F)
    (inherited removed : F → Prop)
    (personal : ¬ inherited chosen)
    (symmetry : ∀ f, removed f → inherited f) :
    ¬ removed chosen := fun h => personal (symmetry _ h)

/-- III.69.1, ad 1. Augustine on Romans 5 distinguishes original from voluntary sins. Both may be remitted, although only the former is transmitted by carnal generation. A single voluntary offense suffices to refute the proposed equality of domains. -/
theorem pauls_asymmetry_between_adam_and_christ_includes_a_voluntary_fault_never_transmitted_at_bodily_birth
    {F : Type}
    (original voluntary : F)
    (inherited former remitted : F → Prop)
    (birth : inherited original ∧ ¬ inherited voluntary)
    (oldLife : former original ∧ former voluntary)
    (grace : ∀ f, former f → remitted f) :
    (remitted original ∧ remitted voluntary) ∧ ¬ (∀ f, remitted f → inherited f) := ⟨⟨grace _ oldLife.1,grace _ oldLife.2⟩,fun h => birth.2 (h _ (grace _ oldLife.2))⟩

/-- III.69.1, arg. 2. The objection reads Acts 2 as requiring repentance of the adult before baptism. To exclude everything subsequently done for that convert would require that an already present pardon exhausted the possible baptismal benefit. -/
theorem the_exclusion_of_a_later_sacramental_benefit_from_prior_repentance_requires_an_exhaustive_account_of_the_benefit
    {T : Type}
    (prior now : T)
    (pardoned largerBenefit : T → Prop)
    (priorPardon : pardoned prior)
    (exhaustion : ∀ t, pardoned t → ¬ largerBenefit now) :
    ¬ largerBenefit now := exhaustion _ priorPardon

/-- III.69.1, ad 2. Aquinas connects the penitent will to the Passion through faith and purpose to participate. He ascribes greater completeness to actual reception. The Master supplies an independently distinguished benefit when satisfaction is still owed after prior pardon. -/
theorem the_presence_of_pardon_through_a_purpose_of_baptism_does_not_make_actual_reception_superfluous
    {T : Type}
    (prior reception : T)
    (pardoned owesSatisfaction : T → Prop)
    (pardon : pardoned prior)
    (debt : owesSatisfaction prior)
    (released : ¬ owesSatisfaction reception) :
    pardoned prior ∧ prior ≠ reception := Lombard.new_baptismal_benefits_are_possible_for_one_whose_guilt_was_already_remitted prior reception pardoned owesSatisfaction pardon debt released

/-- III.69.1, arg. 3. The objector takes different kinds of fault to require disjoint remedies, by the comparison attributed to Jerome. The result would hold if the treatment of an inherited fault excluded every actual fault from its scope. -/
theorem the_analogy_of_the_eye_and_heel_excludes_a_universal_remedy_only_if_every_remedy_is_particular
    {F : Type}
    (inherited actual : F)
    (treated : F → Prop)
    (first : treated inherited)
    (limitation : ∀ x, treated x → x = inherited)
    (difference : actual ≠ inherited) :
    treated inherited ∧ ¬ treated actual := ⟨first,fun h => difference (limitation _ h)⟩

/-- III.69.1, ad 3. The Passion is the general remedy invoked in the reply. Applying a single source of efficacy to two different faults supplies the counterexample to the claimed disjointness of remedies. -/
theorem the_universality_of_the_passions_healing_power_breaks_the_inference_from_particular_remedies
    {F : Type}
    (inherited actual : F)
    (belongsToOldLife healedByPassion : F → Prop)
    (rangeGiven : belongsToOldLife inherited ∧ belongsToOldLife actual)
    (universal : ∀ f, belongsToOldLife f → healedByPassion f)
    (difference : inherited ≠ actual) :
    healedByPassion inherited ∧ healedByPassion actual ∧ inherited ≠ actual := ⟨universal _ rangeGiven.1,universal _ rangeGiven.2,difference⟩

/-- III.69.1, s. c.. Aquinas reads Ezekiel 36:25 baptismally. Romans 6 supplies his identification of a past fault with the life left behind. Instantiating the earlier regeneration result under that interpretation covers every fault in the specified range. -/
theorem the_universal_cleansing_of_ezekiels_oracle_applies_to_each_defilement_classed_with_the_old_life
    {P F : Type}
    (person : P)
    (former remitted : P → F → Prop)
    (regenerates : P → Prop)
    (birth : regenerates person)
    (meaning : ∀ p f, regenerates p → former p f → remitted p f) :
    ∀ f, former person f → remitted person f := fun f old => Aquinas.Tertia.regeneration_removes_faults_belonging_to_the_life_left_behind P F person f former remitted regenerates birth old meaning

/-- III.69.2, arg. 1. The objection joins Romans 13 on order to the punishment due for fault. To infer that a particular person must remain a debtor requires excluding credited satisfaction offered by another. -/
theorem remitting_a_personal_debt_would_destroy_the_order_of_justice_only_if_no_other_satisfaction_could_count
    {P : Type}
    (recipient : P)
    (ordered personallyOwes hasCreditedSatisfaction : P → Prop)
    (justice : ordered recipient)
    (alternatives : ∀ p, ordered p → personallyOwes p ∨ hasCreditedSatisfaction p)
    (exclusion : ¬ hasCreditedSatisfaction recipient) :
    personallyOwes recipient := (alternatives _ justice).resolve_right exclusion

/-- III.69.2, ad 1. The offense retains its relation to a penalty through the Passion whose satisfaction the recipient shares as a member. The argument in the earlier treatment of imposed satisfaction yields the discharge of an additional personal debt. -/
theorem the_satisfaction_shared_by_a_member_of_christ_sustains_justice_after_the_personal_debt_is_released
    {P : Type}
    (recipient : P)
    (shares satisfied owes : P → Prop)
    (member : shares recipient)
    (passion : ∀ p, shares p → satisfied p)
    (release : ∀ p, satisfied p → ¬ owes p) :
    shares recipient ∧ ¬ owes recipient := ⟨member,Aquinas.TheTimingOfBaptismAndTheDispositionsOfAdultCandidates.membership_in_christ_supplies_the_relation_by_which_his_satisfaction_is_applied_to_the_recipient recipient shares satisfied owes member passion release⟩

/-- III.69.2, arg. 2. The objection takes away a supposed effect from an alleged absence of corresponding likeness. Its inference depends on a requirement that every effect be visibly signified and on a denial of the signification of penalty. -/
theorem the_washing_image_would_preclude_penal_release_only_if_its_known_resemblances_exhausted_its_effects
    {G : Type}
    (release : G)
    (effect signifies : G → Prop)
    (signRule : ∀ g, effect g → signifies g)
    (denial : ¬ signifies release) :
    ¬ effect release := fun h => denial (signRule _ h)

/-- III.69.2, ad 2. Aquinas assigns washing to removal of the stain and cooling to relief from punishment. The first signification does not exhaust the properties by which the sign signifies. -/
theorem the_same_water_can_signify_cleansing_and_relief_by_distinct_properties
    {G : Type}
    (cleansing relief : G)
    (byWashing byCooling signified : G → Prop)
    (water : byWashing cleansing ∧ byCooling relief)
    (first : ∀ g, byWashing g → signified g)
    (second : ∀ g, byCooling g → signified g)
    (distinction : cleansing ≠ relief) :
    signified cleansing ∧ signified relief ∧ cleansing ≠ relief := ⟨first _ water.1,second _ water.2,distinction⟩

/-- III.69.2, arg. 3. The objection reasons from the remission of one debt to the injustice of public judgment. Formalizing its suppressed premise shows that it assumes liability before God is necessary for every outstanding social claim. -/
theorem the_objection_against_later_human_judgment_identifies_liability_before_god_with_liability_to_people_harmed
    {P : Type}
    (agent : P)
    (owesGod owesCommunity : P → Prop)
    (release : ¬ owesGod agent)
    (identityClaim : ∀ p, owesCommunity p → owesGod p) :
    ¬ owesCommunity agent := fun h => release (identityClaim _ h)

/-- III.69.2, ad 3. The reply distinguishes the obligation to those injured or scandalized. An outstanding human claim is compatible with the divine pardon in question. Aquinas also allows the ruler to extend clemency. This argument concerns the scope of liability. -/
theorem remission_before_god_and_a_continuing_obligation_toward_an_injured_community_have_different_creditors
    {P : Type}
    (agent : P)
    (owesGod owesPeople injuredPeople : P → Prop)
    (release : ¬ owesGod agent)
    (injury : injuredPeople agent)
    (obligation : ∀ p, injuredPeople p → owesPeople p) :
    (¬ owesGod agent ∧ owesPeople agent) ∧ ¬ (∀ p, owesPeople p → owesGod p) := ⟨⟨release,obligation _ injury⟩,fun h => release (h _ (obligation _ injury))⟩

/-- III.69.2, s. c.. The gloss on Romans 11:29 appears under Ambrose’s name. Gratuitous remission is compatible with an actual satisfaction supplied by Christ. The proof uses the earlier result excluding further payment by the recipient. -/
theorem gratuitous_remission_in_the_romans_gloss_excludes_a_penal_price_for_a_recipient_sharing_christs_satisfaction
    {P : Type}
    (person : P)
    (shares discharged owes : P → Prop)
    (participation : shares person)
    (satisfaction : ∀ p, shares p → discharged p)
    (settled : ∀ p, discharged p → ¬ owes p) :
    ¬ owes person := Aquinas.Tertia.sufficient_satisfaction_through_christ_excludes_an_additional_penalty_as_a_price_of_baptism P person shares discharged owes participation satisfaction settled

/-- III.69.3, arg. 1. The objection compares the gift with the entry of death through Adam in Romans 5. To conclude that the gift has removed mortality already requires moving from its power to its present timing. -/
theorem the_greater_power_of_the_gift_would_imply_present_immortality_only_if_its_time_were_also_fixed
    {P : Type}
    (recipient : P)
    (underGift ultimatelyFreed freedNow : P → Prop)
    (gift : underGift recipient)
    (efficacy : ∀ p, underGift p → ultimatelyFreed p)
    (timing : ∀ p, ultimatelyFreed p → freedNow p) :
    freedNow recipient := timing _ (efficacy _ gift)

/-- III.69.3, ad 1. The gloss on Romans 6 represents a power already bound whose final end is yet to come. The illustrated inference is about time and dominion. A penalty still experienced after its dominion has fallen rules out identifying those predicates. -/
theorem the_defeat_of_a_penaltys_dominion_can_precede_its_final_disappearance
    {T : Type}
    (present : T)
    (experienced dominates : T → Prop)
    (remains : experienced present)
    (dispossessed : ¬ dominates present) :
    ¬ (∀ t, experienced t → dominates t) := fun h => dispossessed (h _ remains)

/-- III.69.3, arg. 2. The objector takes an analogy from penalties consequential on actual fault. If every inherited bodily condition were itself a remaining obligation before God, discharge of the latter would exclude the former. -/
theorem extending_the_remission_of_the_personal_debt_to_every_inherited_bodily_condition_requires_an_additional_identification
    {P : Type}
    (person : P)
    (hasBodilyPenalty owesBeforeGod : P → Prop)
    (release : ¬ owesBeforeGod person)
    (transfer : ∀ p, hasBodilyPenalty p → owesBeforeGod p) :
    ¬ hasBodilyPenalty person := fun h => release (transfer _ h)

/-- III.69.3, ad 2. The reply separates present mortality, hunger or thirst from the final penal liability of the baptized and truly penitent. It assigns a later disappearance even to the bodily burden. -/
theorem a_temporal_burden_can_remain_while_the_personal_liability_to_final_punishment_is_removed
    {P : Type}
    (person : P)
    (temporal finalLiability futureFreedom : P → Prop)
    (present : temporal person ∧ ¬ finalLiability person)
    (promise : futureFreedom person) :
    (temporal person ∧ futureFreedom person) ∧ ¬ (∀ p, temporal p → finalLiability p) := ⟨⟨present.1,promise⟩,fun h => present.2 (h _ present.1)⟩

/-- III.69.3, arg. 3. The objector invokes cessation of the effect when its cause is removed. Treating current personal guilt as indispensable to mortality would give the conclusion at once. The reply instead assigns bodily penalties to a nature still awaiting its restoration. -/
theorem the_removed_cause_argument_needs_a_present_dependence_of_mortality_on_personal_guilt
    {P : Type}
    (person : P)
    (guilt mortality : P → Prop)
    (pardon : ¬ guilt person)
    (dependence : ∀ p, mortality p → guilt p) :
    ¬ mortality person := fun h => pardon (dependence _ h)

/-- III.69.3, ad 3. In the Fall the person affects nature and nature subsequent persons. Aquinas gives restoration the reverse sequence in the relevant respects: persons are individually reconciled now and their common nature is bodily restored at the resurrection. A continuing natural defect cannot therefore be used to infer continuing personal guilt. -/
theorem individual_reconciliation_can_precede_the_common_restoration_of_nature_on_aquinas_order_of_repair
    {T : Type}
    (present future : T)
    (personReconciled natureRestored bodilyDefect : T → Prop)
    (nowGiven : personReconciled present ∧ bodilyDefect present)
    (later : natureRestored future)
    (complete : ∀ t, natureRestored t → ¬ bodilyDefect t) :
    (personReconciled present ∧ ¬ natureRestored present) ∧ present ≠ future := ⟨⟨nowGiven.1,fun h => complete _ h nowGiven.2⟩,fun eqn => complete _ later (eqn ▸ nowGiven.2)⟩

/-- III.69.3, s. c.. The gloss on Romans 6:6 preserves Augustine’s distinction concerning infants. A remaining inclination that is no longer imputed to the child disproves the general inference from its presence to personal liability. The subsequent discussion of the child grown to deliberation introduces possible consent. -/
theorem the_romans_gloss_distinguishes_the_presence_of_an_inclination_from_its_harming_the_regenerated_child
    {P : Type}
    (child : P)
    (inclination imputed : P → Prop)
    (remains : inclination child)
    (released : ¬ imputed child) :
    inclination child ∧ ¬ (∀ p, inclination p → imputed p) := ⟨remains,fun h => released (h _ remains)⟩

/-- III.69.3, co.. The second reason appeals to spiritual exercise with divine aid. Lombard IV.4 had distinguished the present opportunity for victory from a condition of immediate immortality where there would be no such encounter. Aquinas adds conformity with the Head and a distinct reason about motive. -/
theorem the_opportunity_for_spiritual_victory_distinguishes_the_present_purpose_of_baptism_from_immediate_immortality
    {S : Type}
    (present immediate : S)
    (immortal contest wins : S → Prop)
    (presentCase : contest present)
    (alternative : immortal immediate)
    (peace : ∀ s, immortal s → ¬ contest s)
    (victory : ∀ s, wins s → contest s) :
    (¬ contest immediate ∧ ¬ wins immediate) ∧ ¬ immortal present ∧ present ≠ immediate := Lombard.immediate_immortality_at_baptism_would_remove_the_mortal_contest_and_its_possible_victory present immediate immortal contest wins presentCase alternative peace victory

/-- III.69.3, co.. Aquinas’s third reason is motivational and invokes 1 Corinthians 15. Lombard IV.4 had distinguished the temporal immunity one might seek from the eternal end promised. This bears on the motive one would give candidates by assuring them present invulnerability. -/
theorem immunity_from_present_affliction_and_the_ultimate_good_promised_in_christ_are_distinct_objects_of_intention
    {G : Type}
    (ease life : G)
    (temporal ultimate expected : G → Prop)
    (passes : temporal ease)
    (promise : ultimate life)
    (enduring : ∀ g, ultimate g → ¬ temporal g)
    (hope : expected ease) :
    (expected ease ∧ ¬ ultimate ease) ∧ ease ≠ life ∧ ¬ (∀ g, expected g → ultimate g) := Lombard.the_motive_to_receive_baptism_for_immediate_ease_differs_from_its_promised_good ease life temporal ultimate expected passes promise enduring hope

end Aquinas.TheScopeOfRemissionAndTheTimeOfBodilyRestoration
