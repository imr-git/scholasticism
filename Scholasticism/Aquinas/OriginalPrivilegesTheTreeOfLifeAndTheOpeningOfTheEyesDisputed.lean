import Scholasticism.Aquinas.TertiaNativity
import Scholasticism.Aquinas.TheMaterialConditionTheGiftOfIntegrityAndTheLossOfLifeDisputed

namespace Aquinas.OriginalPrivilegesTheTreeOfLifeAndTheOpeningOfTheEyesDisputed

/-- II-II.164.2, arg. 1. The objection treats pain, subjection, and thorn-bearing as features that could have existed without the Fall. A thorn can feed an animal without yet hindering the cultivation of a field. Its mere presence therefore does not imply the specific burden in Genesis. -/
theorem the_presence_of_thorns_in_an_uncultivated_world_does_not_already_imply_a_penalty_for_the_cultivator
    {S : Type}
    (thorns feedsAnimals impedesGardener : S → Prop)
    (original : S)
    (growth : thorns original)
    (service : feedsAnimals original)
    (ease : ¬ impedesGardener original) :
    (∃ s, thorns s ∧ feedsAnimals s) ∧ ¬ (∀ s, thorns s → impedesGardener s) := ⟨⟨original,growth,service⟩,fun h => ease (h _ growth)⟩

/-- II-II.164.2, arg. 2. The objection contrasts the dignity of fruitfulness with the language of punishment. A desirable end and an adverse condition of reaching it can belong to the same situation. Calling the condition burdensome does not negate the value of the child. -/
theorem the_good_of_generation_can_coexist_with_hardship_in_the_process
    {A : Type}
    (fruitful burdensome : A → Prop)
    (experience : A)
    (child : fruitful experience)
    (burden : burdensome experience) :
    ¬ (∀ a, fruitful a → ¬ burdensome a) := fun h => h experience child burden

/-- II-II.164.2, arg. 3. The objection observes that not every person conceives or performs agricultural labor. A conditional on engaging in a particular activity can hold when some people never engage in it. -/
theorem a_distribution_conditional_on_sowing_or_giving_birth_does_not_make_everyone_a_farmer_or_a_parent
    {P : Type}
    (cultivates labors : P → Prop)
    (other : P)
    (rule : ∀ p, cultivates p → labors p)
    (differentOccupation : ¬ cultivates other) :
    (∀ p, cultivates p → labors p) ∧ ¬ (∀ p, cultivates p) := ⟨rule,fun h => differentOccupation (h other)⟩

/-- II-II.164.2, arg. 4. The objector argues that a place created for humankind would be pointless once it became inaccessible. That inference needs human use to exhaust its purposes. Aquinas also gives it an instructional role. -/
theorem ending_the_gardens_use_as_a_dwelling_does_not_exclude_every_other_purpose
    {L : Type}
    (habitable teaches useful : L → Prop)
    (garden : L)
    (exclusion : ¬ habitable garden)
    (lesson : teaches garden)
    (endRule : ∀ l, teaches l → useful l) :
    ∃ l, useful l ∧ ¬ habitable l := ⟨garden,endRule _ lesson,exclusion⟩

/-- II-II.164.2, arg. 5. The objection calls a further impediment useless if paradise is already inaccessible. Aquinas reads the fiery sword and the cherubim as referring to a material obstacle and its ordering ministry. Naming the two does not require two distinct physical barriers. -/
theorem reporting_an_obstacle_and_its_ordering_cause_does_not_require_two_independent_barriers
    {A : Type}
    (orders : A → A → Prop)
    (isBarrier : A → Prop)
    (minister obstacle : A)
    (ministry : orders minister obstacle)
    (fire : isBarrier obstacle)
    (distinction : ¬ isBarrier minister) :
    ∃ a b, orders a b ∧ isBarrier b ∧ ¬ isBarrier a := ⟨minister,obstacle,ministry,fire,distinction⟩

/-- II-II.164.2, arg. 6. The objection assumes excluding access to the tree is pointless after mortality has been contracted. Lombard II.19 c.6 distinguishes nourishing and maintaining life from perfecting it irrevocably. The continued capacity to die excludes confirming power under that measure. -/
theorem a_tree_without_the_power_to_restore_immortality_can_still_sustain_life_for_a_time
    {S : Type}
    (fallen : S)
    (nourished maintained canDie confirmed : S → Prop)
    (food : nourished fallen)
    (supplies : ∀ s, nourished s → maintained s)
    (mortality : canDie fallen)
    (irrevocability : ∀ s, confirmed s → ¬ canDie s) :
    maintained fallen ∧ ¬ confirmed fallen := Lombard.preserving_health_for_a_time_is_distinct_from_perfecting_it_irrevocably fallen nourished maintained canDie confirmed food supplies mortality irrevocability

/-- II-II.164.2, arg. 7. The objection reads the remark about becoming like one of us as derision of the afflicted and quotes the Psalm on divine mercy. Rejecting derision under the condition of mercy leaves its proposed classification as a rebuke unproved. -/
theorem the_incompatibility_of_mockery_and_mercy_does_not_identify_a_rebuke_with_mockery
    {U : Type}
    (merciful mocks warns : U → Prop)
    (utterance : U)
    (mercy : merciful utterance)
    (notMockery : ∀ u, merciful u → ¬ mocks u)
    (admonition : warns utterance) :
    warns utterance ∧ ¬ mocks utterance := ⟨admonition,notMockery _ mercy⟩

/-- II-II.164.2, arg. 8. The objector moves from the present need for food and covering to a parallel requirement before the Fall. Two items needed together now can have different conditions in the earlier state. -/
theorem first_timothys_pairing_of_food_and_clothing_in_present_need_does_not_imply_they_were_needed_in_every_state
    {S : Type}
    (needsFood needsCover : S → Prop)
    (now original : S)
    (present : needsFood now ∧ needsCover now)
    (former : needsFood original ∧ ¬ needsCover original) :
    (∃ s, needsFood s ∧ needsCover s) ∧ ¬ (∀ s, needsFood s → needsCover s) := ⟨⟨now,present⟩,fun h => former.2 (h _ former.1)⟩

/-- II-II.164.2, arg. 9. The objection proposes that the good of sight would exceed the penalties. Genesis itself says the woman saw the tree before she ate. This observation prevents treating the later opening as the first acquisition of the bodily power. -/
theorem the_opening_of_the_eyes_would_outweigh_the_penalty_only_if_it_conferred_the_good_assumed_by_the_objector
    {T : Type}
    (sees beforeEating : T → Prop)
    (sightOfTree : T)
    (perception : sees sightOfTree)
    (timing : beforeEating sightOfTree) :
    ¬ (∀ t, beforeEating t → ¬ sees t) := fun h => h _ timing perception

/-- II-II.164.2, s. c.. The contrary attributes the penalties to divine determination and cites Wisdom 11 on measure. Its use of the biblical rule depends upon identifying the narrated determinations as instances of divine work. -/
theorem wisdoms_rule_of_number_weight_and_measure_applies_to_penalties_only_with_the_premise_of_divine_determination
    {A : Type}
    (setByGod measured : A → Prop)
    (assessment : A)
    (genesis : setByGod assessment)
    (wisdom : ∀ a, setByGod a → measured a) :
    measured assessment := wisdom _ genesis

/-- II-II.164.2, ad 1. Aquinas prefers the Augustinian reading in which thorns already served other animals in innocence, while Alcuin is reported to deny their existence in paradise. Their accounts agree about the absence of a punitive burden before the Fall and differ on vegetation. -/
theorem the_two_interpreters_of_thorns_disagree_about_their_presence_while_agreeing_about_the_absence_of_a_human_burden
    {R : Type}
    (saysThorns saysBurden : R → Prop)
    (augustine alcuin : R)
    (augustinian : saysThorns augustine ∧ ¬ saysBurden augustine)
    (alcuinian : ¬ saysThorns alcuin ∧ ¬ saysBurden alcuin) :
    (¬ saysBurden augustine ∧ ¬ saysBurden alcuin) ∧ augustine ≠ alcuin := ⟨⟨augustinian.2,alcuinian.2⟩,fun h => alcuinian.1 (h ▸ augustinian.1)⟩

/-- II-II.164.2, ad 2. Aquinas distinguishes the multiplication of burdens during pregnancy from the good of procreation. The Prima Pars traces generation in the original condition to the intended multiplication of persons. That original purpose leaves the subsequent burdens distinguishable. -/
theorem generation_is_assigned_to_the_original_state_before_the_burdens_attached_in_genesis
    {S : Type}
    (original : S)
    (multiplication generation intendedPersons : S → Prop)
    (intention : intendedPersons original)
    (relation : ∀ s, intendedPersons s → multiplication s)
    (institution : ∀ s, multiplication s → generation s) :
    generation original := Aquinas.Prima.the_end_of_human_multiplication_supports_generation_before_sin S original multiplication generation intendedPersons intention relation institution

/-- II-II.164.2, ad 3. The reply explicitly excepts Mary in its treatment of Genesis. The Tertia Pars assigns ordinary birth pain in its explanation to a bodily change and denies that change in Mary’s case on miraculous grounds. This proves the qualified inference inside Aquinas’s historical account. -/
theorem the_qualification_about_marys_childbirth_depends_on_the_specific_theological_account_of_that_birth
    {E : Type}
    (birthOfChrist : E)
    (bodilyOpening ordinaryPain : E → Prop)
    (miracle : ¬ bodilyOpening birthOfChrist)
    (account : ∀ x, ordinaryPain x → bodilyOpening x) :
    ¬ ordinaryPain birthOfChrist := Aquinas.Tertia.the_sources_explanation_of_labor_pain_is_conditional_on_a_bodily_change E birthOfChrist bodilyOpening ordinaryPain miracle account

/-- II-II.164.2, ad 4. The reply specifies two lessons, recollection of the loss and instruction about the heavenly paradise approached through Christ. Either instructional use can give the inaccessible place a purpose. -/
theorem the_garden_can_remain_an_object_of_instruction_when_access_to_it_as_a_dwelling_has_ended
    {L : Type}
    (dwells teachesLoss teachesHope : L → Prop)
    (garden : L)
    (barred : ¬ dwells garden)
    (memory : teachesLoss garden)
    (spiritualReading : teachesHope garden) :
    ∃ l, ¬ dwells l ∧ teachesLoss l ∧ teachesHope l := ⟨garden,barred,memory,spiritualReading⟩

/-- II-II.164.2, ad 5. The reply proposes a premodern cosmological interpretation of the image, taking the heat as a barrier ordered through angelic ministry. The reasoning shows conditional compatibility of levels of explanation. The physical conjecture about solar heat is a premise of the historical reading. -/
theorem an_angelic_ministry_and_a_material_impediment_are_complementary_descriptions_under_a_governance_premise
    {A : Type}
    (obstacle governs : A → A → Prop)
    (heat path minister : A)
    (barrier : obstacle heat path)
    (ministry : governs minister heat) :
    ∃ c b p, governs c b ∧ obstacle b p := ⟨minister,heat,path,ministry,barrier⟩

theorem extending_a_finite_lifespan_can_verify_a_long_duration_without_verifying_endless_survival (span : Nat) :
    ∃ longer limit : Nat, span < longer ∧ longer < limit :=
  ⟨span + 1, span + 2, Nat.lt_succ_self _, Nat.lt_succ_self _⟩

/-- II-II.164.2, ad 7. Following Augustine, Aquinas interprets the speech as a warning to those for whom the account was written. A person who sought a good, failed to obtain it, and lost one already held supplies the content of that warning. -/
theorem genesis_can_address_a_later_reader_by_describing_the_loss_following_the_first_parents_attempt
    {G : Type}
    (sought acquired formerlyHeld stillHolds : G → Prop)
    (divinity originalGood : G)
    (goal : sought divinity ∧ ¬ acquired divinity)
    (loss : formerlyHeld originalGood ∧ ¬ stillHolds originalGood) :
    (∃ g, sought g ∧ ¬ acquired g) ∧ (∃ h, formerlyHeld h ∧ ¬ stillHolds h) := ⟨⟨divinity,goal⟩,⟨originalGood,loss⟩⟩

/-- II-II.164.2, ad 8. The reply distinguishes sustenance from protection against injury or shame. The earlier treatment of nutrition assigns food to animal life in innocence and contrasts it with the spiritual life of the risen. The two reasons for clothing belong to the later situation in this exegesis. -/
theorem bodily_nutrition_belongs_to_the_first_state_even_though_the_two_reasons_for_protective_clothing_are_absent
    {S : Type}
    (original risen : S)
    (animalLife spiritualLife needsFood : S → Prop)
    (condition : animalLife original)
    (consummation : spiritualLife risen)
    (nutrition : ∀ s, animalLife s → needsFood s)
    (transformed : ∀ s, spiritualLife s → ¬ needsFood s) :
    needsFood original ∧ ¬ needsFood risen := Aquinas.Prima.animal_life_requires_nutrition_even_under_a_gift_of_preservation S original risen animalLife spiritualLife needsFood condition consummation nutrition transformed

/-- II-II.164.2, ad 9. Aquinas follows Augustine’s use of Genesis 3:6 to interpret the opening in 3:7. Sight before eating supplies the counterexample to prior physical blindness, while the newly noticed object supplies a sense in which the eyes were opened. -/
theorem seeing_the_tree_before_eating_and_noticing_nakedness_afterwards_distinguish_sight_from_new_attention
    {T : Type}
    (sees noticesNakedness : T → Prop)
    (beforeEating afterwards : T)
    (originalSight : sees beforeEating)
    (lackOfAttention : ¬ noticesNakedness beforeEating)
    (recognition : noticesNakedness afterwards) :
    (∃ t, sees t ∧ ¬ noticesNakedness t) ∧ beforeEating ≠ afterwards := ⟨⟨beforeEating,originalSight,lackOfAttention⟩,fun h => lackOfAttention (h.symm ▸ recognition)⟩

end Aquinas.OriginalPrivilegesTheTreeOfLifeAndTheOpeningOfTheEyesDisputed
