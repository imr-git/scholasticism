import Scholasticism.Aquinas.MoralNeedForGrace
import Scholasticism.Aquinas.TheGoodPreservedByPatienceTheFruitOfItsActAndItsPlaceAmongVirtuesDisputed

namespace Aquinas.TheGoodOfGraceTheScopeOfEnduranceAndSorrowAtDelayDisputed

/-- II-II.136.3, arg. 1. The objector compares endurance for a wrong with endurance for a greater good. The earlier account of charity shows how a good’s worth can exceed what an agent readily attains unaided. This restricts the comparison presupposed by the objection. -/
theorem greater_rational_desirability_does_not_alone_establish_greater_ease_for_a_finite_will
    {G : Type}
    (highestInReason easiestForRecipient reachesUnaided : G → Prop)
    (goodOfGrace : G)
    (rank : highestInReason goodOfGrace)
    (limitation : ¬ reachesUnaided goodOfGrace)
    (ease : ∀ g, easiestForRecipient g → reachesUnaided g) :
    ¬ (∀ g, highestInReason g → easiestForRecipient g) := Aquinas.SubjectGiftAndIntensityDisputed.the_object_most_lovable_in_itself_can_exceed_what_is_easiest_for_a_limited_recipient highestInReason easiestForRecipient reachesUnaided goodOfGrace rank limitation ease

/-- II-II.136.3, arg. 2. The objection cites people outside the state of grace who refused to betray their country. The earlier account of a particular natural good permits the genuine civic good of this choice to be retained along with the need for grace in the fuller theological order. -/
theorem the_case_of_civic_fidelity_can_exhibit_a_particular_natural_good_while_leaving_a_need_of_healing
    {P : Type}
    (civicGood wounded needsHealing : P → Prop)
    (citizen : P)
    (civic : civicGood citizen)
    (condition : wounded citizen)
    (healing : ∀ p, wounded p → needsHealing p) :
    civicGood citizen ∧ needsHealing citizen := Aquinas.MoralNeedForGrace.a_particular_natural_good_does_not_establish_self_sufficiency civicGood wounded needsHealing citizen civic condition healing

/-- II-II.136.3, arg. 3. The objection observes that people willingly bear unpleasant treatment for health and draws a parallel to spiritual health. That parallel requires the sources of these loves to be relevantly alike. Merely finding two desirable ends fails to supply this identity. -/
theorem the_good_of_ones_health_does_not_equate_the_sources_of_love_of_natural_and_supernatural_goods
    {G : Type}
    (desirable naturallyAttainable : G → Prop)
    (health supernaturalGood : G)
    (natural : desirable health ∧ naturallyAttainable health)
    (higher : desirable supernaturalGood ∧ ¬ naturallyAttainable supernaturalGood) :
    ¬ (∀ g, desirable g → naturallyAttainable g) ∧ naturallyAttainable health := ⟨fun h => higher.2 (h supernaturalGood higher.1),natural.2⟩

/-- II-II.136.3, s. c.. The contrary attributes patience to God in the Psalm. Aquinas gives the theological connection in the answer: endurance for the good of grace involves charity, and Romans 5 attributes charity to divine gift. The result depends on both premises. -/
theorem the_psalms_attribution_of_patience_to_god_is_explained_by_the_charity_given_in_romans
    {P : Type}
    (prefersGrace hasCharity aidedByGrace : P → Prop)
    (person : P)
    (preference : prefersGrace person)
    (love : ∀ p, prefersGrace p → hasCharity p)
    (gift : ∀ p, hasCharity p → aidedByGrace p) :
    aidedByGrace person := Aquinas.PatienceAndSorrow.patience_ordered_to_grace_depends_on_charity_in_the_articles_argument prefersGrace hasCharity aidedByGrace person preference love gift

/-- II-II.136.3, ad 1. Aquinas distinguishes reason’s judgment from the prevailing inclination of corrupted human nature. A pair of contrary strict comparisons models how a rationally better future good can be harder for this appetite to choose. -/
theorem preference_in_fallen_desire_can_reverse_the_rational_order_between_present_gratification_and_a_future_good
    {G : Type}
    (reasonRanks appetiteRanks : G → G → Prop)
    (futureGood presentGratification : G)
    (reason : reasonRanks futureGood presentGratification)
    (appetite : appetiteRanks presentGratification futureGood)
    (asymmetric : ∀ g h, appetiteRanks g h → ¬ appetiteRanks h g) :
    ¬ (∀ g h, reasonRanks g h → appetiteRanks g h) := fun h => asymmetric presentGratification futureGood appetite (h futureGood presentGratification reason)

/-- II-II.136.3, ad 2. Aquinas affirms divine aid even for the pursuit of a good proportionate to human nature. The selected civic example may lack sanctifying grace and still require divine aid. For the supernatural good he separately denies the sufficiency of natural power. -/
theorem general_divine_aid_and_sanctifying_grace_have_different_roles_in_the_case_of_a_civic_good
    {P : Type}
    (pursuesCivicGood aidedByGod hasSanctifyingGrace : P → Prop)
    (citizen : P)
    (civil : pursuesCivicGood citizen)
    (ordinaryAid : ∀ p, pursuesCivicGood p → aidedByGod p)
    (exampleCase : ¬ hasSanctifyingGrace citizen) :
    ∃ p, pursuesCivicGood p ∧ aidedByGod p ∧ ¬ hasSanctifyingGrace p := ⟨citizen,civil,ordinaryAid citizen civil,exampleCase⟩

/-- II-II.136.3, ad 3. The reply grounds treatment endured for health in natural love of one’s body. Its analogy cannot identify the cause of supernatural love. The earlier distinction of natural goods and divine fellowship makes the limit precise. -/
theorem a_natural_love_of_health_cannot_supply_an_unaided_natural_cause_for_love_of_supernatural_fellowship
    {E : Type}
    (withinNature producedByNature participatesInDivineLife : E → Prop)
    (supernaturalLove : E)
    (fellowship : participatesInDivineLife supernaturalLove)
    (higher : ∀ e, participatesInDivineLife e → ¬ withinNature e)
    (naturalPower : ∀ e, producedByNature e → withinNature e) :
    ¬ producedByNature supernaturalLove := Aquinas.SubjectGiftAndIntensityDisputed.a_supernatural_fellowship_requires_an_explanation_beyond_natural_love_of_the_divine_good withinNature producedByNature participatesInDivineLife supernaturalLove fellowship higher naturalPower

/-- II-II.136.4, arg. 1. The objection takes endurance as proper to both habits. The same proposed identification was examined in the division of fortitude. The inference would follow under a rule permitting no distinct habits of endurance. -/
theorem the_common_act_of_enduring_identifies_patience_and_fortitude_only_on_a_rule_of_unique_habit
    {V : Type}
    (enduresDifficulty : V → Prop)
    (patience fortitude : V)
    (common : enduresDifficulty patience ∧ enduresDifficulty fortitude)
    (unique : ∀ v w, enduresDifficulty v → enduresDifficulty w → v = w) :
    patience = fortitude := Aquinas.PartsOfFortitude.identifying_habits_by_endurance_would_identify_patience_and_fortitude enduresDifficulty patience fortitude common unique

/-- II-II.136.4, arg. 2. The objector places fortitude in the irascible and patience in the concupiscible. That difference would prevent an affiliation only if allied virtues always inhabited one and the same power. -/
theorem distinct_appetitive_powers_exclude_affiliation_only_if_affiliation_requires_the_same_subject
    {V P : Type}
    (power : V → P)
    (allied : V → V → Prop)
    (patience fortitude : V)
    (subjects : power patience ≠ power fortitude)
    (identityOfSubject : ∀ v w, allied v w → power v = power w) :
    ¬ allied patience fortitude := fun h => subjects (identityOfSubject patience fortitude h)

/-- II-II.136.4, arg. 3. The objection contrasts cases where the courageous person responds to wrong with passive endurance. It would defeat affiliation only on the assumption that patience excludes every active response. The model confines itself to this question of moral duty. -/
theorem an_active_duty_to_oppose_injustice_defeats_only_the_inference_that_patience_means_enduring_every_wrong_without_response
    {A : Type}
    (responseDue forbidsResponse : A → Prop)
    (publicDuty : A)
    (justice : responseDue publicDuty)
    (consistency : ∀ a, responseDue a → ¬ forbidsResponse a) :
    ∃ a, responseDue a ∧ ¬ forbidsResponse a := ⟨publicDuty,justice,consistency publicDuty justice⟩

theorem patience_as_a_part_in_ciceros_division_has_a_place_among_the_modes_and_stages_of_fortitude : ∃ mode stage, Aquinas.PartsOfFortitude.component mode stage = .patience :=
  Aquinas.PartsOfFortitude.each_of_ciceros_four_parts_answers_a_distinct_work_of_fortitude.1 .patience

/-- II-II.136.4, ad 1. The reply distinguishes the kinds of evil borne. One genuine hardship requiring patience outside mortal danger suffices to show that the scopes differ. -/
theorem the_scope_of_patience_extends_to_hardships_that_are_outside_the_specific_mortal_danger_of_fortitude
    {A : Type}
    (requiresPatience mortalDanger : A → Prop)
    (hardship : A)
    (endurance : requiresPatience hardship)
    (lesser : ¬ mortalDanger hardship) :
    ¬ (∀ a, requiresPatience a → mortalDanger a) := Aquinas.PatienceAndSorrow.patience_extends_beyond_the_proper_subject_of_fortitude requiresPatience mortalDanger hardship endurance lesser

/-- II-II.136.4, ad 2. The reply distinguishes future fear from present sorrow and the moral form of steadfastness from the power in which a virtue principally resides. Patience’s preservation of a good through present sorrow can give the affinity. -/
theorem two_virtues_can_agree_in_preserving_the_good_under_distress_without_inhabiting_the_same_appetitive_power
    {V P : Type}
    (power : V → P)
    (steadyUnderAdversity : V → Prop)
    (patience fortitude : V)
    (shared : steadyUnderAdversity patience ∧ steadyUnderAdversity fortitude)
    (different : power patience ≠ power fortitude) :
    ¬ (∀ v w, steadyUnderAdversity v → steadyUnderAdversity w → power v = power w) := fun h => different (h patience fortitude shared.1 shared.2)

/-- II-II.136.4, ad 3. The reply distinguishes patience as integral in fortitude’s special matter from its broader alliance. Chrysostom and Augustine support distinctions between regarding a personal injury and standing under a public duty. The proposition concerns the coexistence of these two obligations. -/
theorem personal_forbearance_can_coexist_with_a_duty_to_preserve_justice_for_others
    {A : Type}
    (properForbearance publicDuty : A → Prop)
    (personal publicCase : A)
    (personalInjury : properForbearance personal)
    (obligation : publicDuty publicCase)
    (distinguishing : ¬ publicDuty personal) :
    (∃ a, properForbearance a ∧ ¬ publicDuty a) ∧ (∃ a, publicDuty a) := ⟨⟨personal,personalInjury,distinguishing⟩,⟨publicCase,obligation⟩⟩

/-- II-II.136.5, arg. 1. The objection cites God’s waiting for conversion without suffering evil. This defeats the universal transfer from that attribution to creaturely suffering. It does not equate the created habits of patience and longanimity. -/
theorem augustines_attribution_of_waiting_to_god_shows_that_an_attribution_of_patience_need_not_imply_suffering
    {P : Type}
    (waitsForConversion suffersEvil : P → Prop)
    (God : P)
    (augustine : waitsForConversion God)
    (impassibility : ¬ suffersEvil God) :
    ¬ (∀ p, waitsForConversion p → suffersEvil p) := fun h => impassibility (h God augustine)

/-- II-II.136.5, arg. 2. The objection appeals to impatience at delay as well as at other evils. It needs the subjects of that opposition to be identical in every respect. -/
theorem sharing_an_opposition_to_impatience_would_identify_patience_and_longanimity_only_if_that_opposition_were_unique
    {V : Type}
    (opposedToImpatience : V → Prop)
    (patience longanimity : V)
    (common : opposedToImpatience patience ∧ opposedToImpatience longanimity)
    (unique : ∀ v w, opposedToImpatience v → opposedToImpatience w → v = w) :
    patience = longanimity := unique patience longanimity common.1 common.2

/-- II-II.136.5, arg. 3. The objector treats time and place as parallel circumstances. The inference from absence of a virtue regarding place to absence of one concerning prolonged waiting depends on the proposed symmetry. -/
theorem the_analogy_with_place_requires_time_and_place_to_introduce_the_same_kind_of_difficulty
    {C : Type}
    (specialDifficulty : C → Prop)
    (place time : C)
    (placeAlone : ¬ specialDifficulty place)
    (symmetry : specialDifficulty time → specialDifficulty place) :
    ¬ specialDifficulty time := fun h => placeAlone (symmetry h)

/-- II-II.136.5, s. c.. The Gloss on Romans 2 gives a prolonged weakness and an obstinately willed fault as different grounds for bearing with another. Aquinas accepts this distinction in the final reply. -/
theorem the_gloss_on_romans_distinguishes_the_duration_of_weakness_from_the_burden_of_obstinate_wrong
    {C : Type}
    (burdensByDuration burdensByObstinacy : C → Prop)
    (weakness obstinacy : C)
    (first : burdensByDuration weakness ∧ ¬ burdensByObstinacy weakness)
    (second : burdensByObstinacy obstinacy) :
    weakness ≠ obstinacy ∧ (∃ c, burdensByDuration c ∧ ¬ burdensByObstinacy c) := ⟨fun h => first.2 (h ▸ second),⟨weakness,first⟩⟩

/-- II-II.136.5, ad 3. The reply grants that a spatially remote good can be harder to obtain because it takes longer to arrive. The connection to patience is mediated by delay and its sorrow. A future good is also remote by its own temporal condition. -/
theorem distance_in_place_can_explain_waiting_when_it_increases_the_time_until_a_good_arrives
    {A : Type}
    (distanceDelays deferred goodDelayedCausesSorrow callsForPatience : A → Prop)
    (delivery : A)
    (travel : distanceDelays delivery)
    (time : ∀ a, distanceDelays a → deferred a)
    (sorrow : ∀ a, deferred a → goodDelayedCausesSorrow a)
    (patience : ∀ a, goodDelayedCausesSorrow a → callsForPatience a) :
    callsForPatience delivery := Aquinas.PatienceAndSorrow.delay_of_a_hoped_for_good_can_generate_a_sorrow_to_be_borne deferred goodDelayedCausesSorrow callsForPatience delivery (time delivery travel) sorrow patience

/-- II-II.136.5, ad 4. Aquinas explicitly grants the contrary and then supplies its reason. Continuing weakness is difficult through its duration; the proud act can itself be burdensome. Acceptance of the Gloss thus concerns the respective grounds, with no claim that the habits are mutually exclusive. -/
theorem the_conceded_distinction_in_the_gloss_orders_weakness_to_longanimity_by_its_duration_and_pride_to_patience_by_its_character
    {A : Type}
    (longContinuance inherentlyBurdensome callsForLonganimity callsForPatience : A → Prop)
    (weakness pride : A)
    (duration : longContinuance weakness)
    (resistant : inherentlyBurdensome pride)
    (waiting : ∀ a, longContinuance a → callsForLonganimity a)
    (bearing : ∀ a, inherentlyBurdensome a → callsForPatience a) :
    callsForLonganimity weakness ∧ callsForPatience pride := ⟨waiting weakness duration,bearing pride resistant⟩

end Aquinas.TheGoodOfGraceTheScopeOfEnduranceAndSorrowAtDelayDisputed
