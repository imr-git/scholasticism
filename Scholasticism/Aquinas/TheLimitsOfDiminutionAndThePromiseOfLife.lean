import Scholasticism.Aquinas.Perfection
import Scholasticism.Aquinas.AdamsConditionalPreservationAndTheHealthOfTheRisenBody
import Scholasticism.Aquinas.TheCorruptionOfACompositeAndTheContinuedLifeOfItsForm
import Scholasticism.Aquinas.TheStoneTheLyrePlayerAndTheMovedMover
import Scholasticism.Aquinas.MaterialCorruptibilityAndTheGoodConservedByNature

namespace Aquinas.TheLimitsOfDiminutionAndThePromiseOfLife

/-- I-II.85.1, co.. I–II.51.2 counts the directions of practice separately. An equal positive number of contrary acts can produce different dispositions in the same subject. The bare repetition count cannot stand for the direction of habituation. -/
theorem an_equal_number_of_acts_can_dispose_in_opposite_directions_while_the_actor_remains_the_same
    (n : Nat)
    (exercised : 0 < n) :
    Aquinas.TheStoneTheLyrePlayerAndTheMovedMover.effectsOfPractice (List.replicate n true) ≠ Aquinas.TheStoneTheLyrePlayerAndTheMovedMover.effectsOfPractice (List.replicate n false) := by
  have h := Aquinas.TheStoneTheLyrePlayerAndTheMovedMover.equal_numbers_of_well_and_ill_executed_practices_can_form_different_dispositions n
  rw [h.1,h.2]
  intro eq
  have first : n = 0 := congrArg Prod.fst eq
  omega

/-- I-II.85.2, co.. With a common denominator of two to the n, the cumulative portion has numerator two to the n minus one and the remaining portion has numerator one. At the next denominator the old cumulative numerator is doubled and exactly one unit is added. -/
theorem in_repeated_halving_the_total_removed_and_the_positive_remainder_account_for_the_whole_at_every_finite_stage
    (n : Nat) :
    (2 ^ n - 1) + 1 = 2 ^ n ∧ 2 ^ n - 1 < 2 ^ n ∧ (2 ^ (n+1) - 1) = 2 * (2 ^ n - 1) + 1 := by
  have positive := (Aquinas.SubtractionByMeasureAndObstructionOfAStandingCapacity.a_finite_store_can_be_exhausted_by_equal_units_while_the_denominator_of_the_dyadic_remainder_grows_at_every_finite_step 0 n).2.1
  rw [Nat.pow_succ]
  omega

/-- I-II.85.3, co.. Aquinas concludes first to four inherited wounds and then considers how actual fault further impedes practical reason, will, strength and measured desire. The former inference does not require attributing an actual deed to the child in whom its conclusion holds. -/
theorem the_four_derivations_from_lost_original_order_can_hold_before_any_further_personal_act_has_intensified_the_disorders
    {P : Type}
    (child actor : P)
    (lacksJustice losesOrder ignorance malice weakness desire actual : P → Prop)
    (moreDull harderWill moreDifficult strongerDesire : P → Prop)
    (fall : lacksJustice child)
    (loss : ∀ p, lacksJustice p → losesOrder p)
    (cognition : ∀ p, losesOrder p → ignorance p)
    (affection : ∀ p, losesOrder p → malice p)
    (strength : ∀ p, losesOrder p → weakness p)
    (measure : ∀ p, losesOrder p → desire p)
    (history : ¬ actual child ∧ actual actor)
    (reinforcement : ∀ p, actual p → moreDull p ∧ harderWill p ∧ moreDifficult p ∧ strongerDesire p) :
    (ignorance child ∧ malice child ∧ weakness child ∧ desire child ∧ ¬ actual child) ∧ (moreDull actor ∧ harderWill actor ∧ moreDifficult actor ∧ strongerDesire actor) ∧ ¬ (∀ p, ignorance p ∧ malice p ∧ weakness p ∧ desire p → actual p) := by
  have h := Aquinas.TheFourWoundsAndAugustinesTwoPenalConditions.the_loss_of_original_justice_explains_four_distinct_descriptions_through_the_four_powers_ordered_to_truth_good_difficulty_and_measured_pleasure child lacksJustice losesOrder ignorance malice weakness desire fall loss cognition affection strength measure
  exact ⟨⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,history.1⟩,reinforcement _ history.2,fun rule => history.1 (rule _ h.2)⟩

/-- I-II.85.3, ad 2. Aquinas quotes Genesis 8:21 to describe proneness. Genesis 6 associates human wickedness with the announced judgment. After Noah’s offering the text promises against repetition of the devastation while still speaking of this inclination. -/
theorem the_two_genesis_notices_of_a_heart_inclined_to_evil_do_not_make_every_notice_a_prediction_of_another_flood
    {O : Type}
    (before after : O)
    (namesEvilTendency announcesFlood promiseAgainstRepetition : O → Prop)
    (inclination : namesEvilTendency before ∧ namesEvilTendency after)
    (prior : announcesFlood before)
    (promise : promiseAgainstRepetition after)
    (force : ∀ scene, promiseAgainstRepetition scene → ¬ announcesFlood scene) :
    (namesEvilTendency before ∧ announcesFlood before) ∧ (namesEvilTendency after ∧ ¬ announcesFlood after) ∧ ¬ (∀ scene, namesEvilTendency scene → announcesFlood scene) := by
  have n := force _ promise
  exact ⟨⟨inclination.1,prior⟩,⟨inclination.2,n⟩,fun h => n (h _ inclination.2)⟩

/-- I-II.85.4, co.. I.5.5 derives the three determinations of a created good through the form. The fault lacks the order appropriate to this particular action. Applying the derivation at the level of the subject rather than the faulty act prevents a collapse of those two bearers. -/
theorem a_disordered_act_can_lack_its_due_measure_even_while_the_goodness_of_the_acting_subject_requires_its_own_measure_form_and_order
    {B : Type}
    (person action : B)
    (good complete form measure order : B → Prop)
    (subject : good person)
    (perfection : ∀ x, good x → complete x)
    (kind : ∀ x, complete x → form x)
    (degree : ∀ x, form x → measure x)
    (endOrder : ∀ x, form x → order x)
    (fault : ¬ order action) :
    (measure person ∧ form person ∧ order person) ∧ ¬ good action ∧ person ≠ action := by
  have h := Aquinas.Prima.mode_species_and_order B good complete form measure order perfection kind degree endOrder
  have per := h person subject
  exact ⟨per,fun g => fault (h action g).2.2,fun e => fault (e ▸ per.2.2)⟩

/-- I-II.85.5, co.. Aquinas calls death an accidental consequence with respect to the human agent and ordered with respect to divine justice. The missing protection mediates the first causal explanation. The descriptions therefore do not require identical intentions. -/
theorem the_penal_order_ascribed_to_divine_justice_can_include_a_loss_the_wrongdoer_did_not_intend
    {P : Type}
    (offender judge : P)
    (change : P → Prop)
    (removesProtection liabilityToDeath : Prop)
    (intendsLoss ordersConsequence : P → Prop)
    (deed : change offender)
    (inheritance : change offender → removesProtection)
    (exposed : removesProtection → liabilityToDeath)
    (unintended : ¬ intendsLoss offender)
    (justice : liabilityToDeath → ordersConsequence judge) :
    (removesProtection ∧ liabilityToDeath ∧ ¬ intendsLoss offender) ∧ ordersConsequence judge ∧ ¬ (ordersConsequence judge → intendsLoss offender) := by
  have absent := inheritance deed
  have exposedNow := exposed absent
  exact ⟨⟨absent,exposedNow,unintended⟩,justice exposedNow,fun h => unintended (h (justice exposedNow))⟩

/-- I-II.85.5, ad 2. The Summa cites Romans 8:11 with per. His Romans lecture reads propter and explains it by the power of the Spirit dwelling in the person and by the dignity of the body that was his temple. Ezekiel 37:5 and 1 Corinthians 6:19 enter the two explanations separately. -/
theorem the_power_of_the_indwelling_spirit_and_the_dignity_of_his_temple_supply_two_explanations_of_one_promised_resurrection
    {B : Type}
    (believer : B)
    (indwelt stoodAsTemple empowered templeDignity promisedLife : B → Prop)
    (presence : indwelt believer)
    (temple : stoodAsTemple believer)
    (power : ∀ b, indwelt b → empowered b)
    (dignity : ∀ b, stoodAsTemple b → templeDignity b)
    (efficient : ∀ b, empowered b → promisedLife b)
    (fitting : ∀ b, templeDignity b → promisedLife b) :
    (empowered believer ∧ promisedLife believer) ∧ (templeDignity believer ∧ promisedLife believer) := by
  have first := power _ presence
  have second := dignity _ temple
  exact ⟨⟨first,efficient _ first⟩,second,fitting _ second⟩

/-- I-II.85.5, ad 2. The earlier Prima explicitly distinguishes the capacity to merit after repentance from the complete restoration of the body. Here Aquinas adds conformity to Christ’s sufferings in the interval. -/
theorem the_interval_from_pardon_to_resurrection_allows_a_person_to_be_forgiven_and_still_capable_of_suffering_in_christ
    {S : Type}
    (pardon resurrection : S)
    (forgiven canMerit bodyRestored passible conformed : S → Prop)
    (penitent : forgiven pardon ∧ canMerit pardon ∧ ¬ bodyRestored pardon)
    (endState : bodyRestored resurrection)
    (interval : passible pardon)
    (christian : ∀ t, forgiven t → canMerit t → passible t → conformed t) :
    (forgiven pardon ∧ conformed pardon ∧ passible pardon) ∧ pardon ≠ resurrection ∧ ¬ (∀ t, forgiven t → bodyRestored t) := by
  have h := Aquinas.Prima.forgiveness_and_the_capacity_for_merit_after_repentance_can_precede_the_body_repaired_in_christ S pardon resurrection forgiven canMerit bodyRestored penitent endState
  exact ⟨⟨h.1.1,christian _ h.1.1 h.1.2 interval,interval⟩,h.2⟩

/-- I-II.85.6, s. c. 1. Wisdom 1:13 denies that God made death, 1:16 presents the ungodly as summoning it, and 2:23–24 sets the creative intention for incorruption beside the entry of death through envy. -/
theorem wisdoms_denial_that_god_made_death_accents_a_different_agent_from_the_people_who_call_it_to_themselves
    {P : Type}
    (creator wicked : P)
    (summonsDeath delightsInDeath intendsLife : P → Prop)
    (creation : intendsLife creator ∧ ¬ delightsInDeath creator)
    (invitation : summonsDeath wicked)
    (attachment : ∀ p, summonsDeath p → delightsInDeath p) :
    (intendsLife creator ∧ delightsInDeath wicked ∧ creator ≠ wicked) ∧ ¬ (∀ p, summonsDeath p → p = creator) := by
  have rejoices := attachment _ invitation
  have separate : creator ≠ wicked := fun e => creation.2 (e.symm ▸ rejoices)
  exact ⟨⟨creation.1,rejoices,separate⟩,fun h => separate (h _ invitation).symm⟩

/-- I-II.85.6, co.. The Prima derives subsistence from a proper operation unrestricted by a material organ and excludes merely incidental perishing of that subject. The distinction in this article allows a human body composed of contrary elements to dissolve. -/
theorem the_death_of_a_material_composite_need_not_carry_the_subsistent_principle_of_understanding_with_it
    {P K : Type}
    (soul body : P)
    (bodily byOrgan ownAct subsists perishesIncidentally composed dissoluble : P → Prop)
    (canKnow : P → K → Prop)
    (range : ∀ k, canKnow soul k)
    (obstruction : ∀ p, bodily p ∨ byOrgan p → (∃ k, ¬ canKnow p k))
    (operation : ∀ p, ¬ byOrgan p → ownAct p)
    (being : ∀ p, ownAct p → subsists p)
    (incidental : ∀ p, perishesIncidentally p → ¬ subsists p)
    (matter : composed body)
    (dissolution : ∀ p, composed p → dissoluble p) :
    (ownAct soul ∧ subsists soul ∧ ¬ perishesIncidentally soul) ∧ dissoluble body ∧ ¬ (dissoluble body → perishesIncidentally soul) := by
  have h := Aquinas.Prima.a_subsistent_principle_of_understanding_cannot_perish_merely_through_the_death_of_another_subject P K soul bodily byOrgan ownAct subsists perishesIncidentally canKnow range obstruction operation being incidental
  have d := dissolution _ matter
  exact ⟨⟨h.1.1,h.1.2,h.2⟩,d,fun conditional => h.2 (conditional d)⟩

/-- I-II.85.6, co.. Aquinas distinguishes the conserving activity of each living individual from the good of a universe in which generation and corruption alternate. The natural order of succession and the preservation of this very individual are distinct explanatory respects. -/
theorem a_change_that_ends_one_living_individual_can_belong_to_the_order_of_succession_without_being_its_own_self_preservation
    {C : Type}
    (change : C)
    (successor lossOfIndividual servesSuccession preservesIndividual : C → Prop)
    (exchange : successor change ∧ lossOfIndividual change)
    (whole : ∀ c, successor c → servesSuccession c)
    (part : ∀ c, preservesIndividual c → ¬ lossOfIndividual c) :
    (servesSuccession change ∧ ¬ preservesIndividual change) ∧ ¬ (∀ c, servesSuccession c → preservesIndividual c) := by
  have ordered := whole _ exchange.1
  have no := fun h => part _ h exchange.2
  exact ⟨⟨ordered,no⟩,fun h => no (h _ ordered)⟩

end Aquinas.TheLimitsOfDiminutionAndThePromiseOfLife
