import Scholasticism.Lombard.RepentanceAndUndividedConversionArguments
import Scholasticism.Aquinas.TheGestureOfFullnessAndTheNeedForARemedy

namespace Aquinas.TwoOrdersOfRemedyAndTheInstitutionOfPenance

/-- III.84.6, arg. 1. The Isaiah gloss discourages public display of evil. The objection treats the description of a second plank as uniquely applicable to such concealment, whereas penitential confession discloses a past offense. -/
theorem an_exclusive_use_of_the_plank_image_for_hiding_faults_would_exclude_confession_from_its_scope
    {C : Type}
    (confession : C)
    (discloses hides plank : C → Prop)
    (act : discloses confession)
    (difference : ∀ c, discloses c → ¬ hides c)
    (uniqueMeaning : ∀ c, plank c → hides c) :
    ¬ plank confession := fun h => difference _ act (uniqueMeaning _ h)

/-- III.84.6, ad 1. The gloss concerns additional public scandal incident to wrongdoing. Proverbs 28 concerns subsequent refusal to acknowledge an offense. Diminution of aggravation does not establish remission of the fault. The proof compares those moral classifications. -/
theorem the_avoidance_of_added_scandal_and_the_acknowledgment_of_a_past_fault_have_different_moral_objects
    {C : Type}
    (unpublicized refusal : C)
    (addsScandal remainsGuilty withholdsConfession repents : C → Prop)
    (first : ¬ addsScandal unpublicized ∧ remainsGuilty unpublicized)
    (second : withholdsConfession refusal)
    (confession : ∀ c, repents c → ¬ withholdsConfession c) :
    ¬ (∀ c, ¬ addsScandal c → ¬ remainsGuilty c) ∧ ¬ repents refusal := ⟨fun h => h _ first.1 first.2,fun h => confession _ h second⟩

/-- III.84.6, arg. 2. The objection brings together the foundation of doctrine in Hebrews 6 and the order of Peter’s summons in Acts 2. Applying that priority to postbaptismal penance requires identifying distinct orders. -/
theorem a_single_order_for_every_kind_of_foundation_would_put_each_penitential_act_before_baptism
    {R : Type}
    (penance : R)
    (foundation priorInDoctrine priorToBaptism : R → Prop)
    (image : foundation penance)
    (foundationRule : ∀ r, foundation r → priorInDoctrine r)
    (uniformOrder : ∀ r, priorInDoctrine r → priorToBaptism r) :
    priorToBaptism penance := uniformOrder _ (foundationRule _ image)

/-- III.84.6, ad 2. The foundation in Hebrews concerns teaching. In the second building after a collapse, repentance is first for someone returning. The repentance that Peter demands before baptism is not the postbaptismal sacrament. -/
theorem being_first_in_rebuilding_and_being_a_disposition_before_baptism_assign_different_kinds_of_priority
    {A : Type}
    (rebuilding preparation : A)
    (firstInRecovery priorToBaptism postbaptismal : A → Prop)
    (secondBuilding : firstInRecovery rebuilding ∧ postbaptismal rebuilding)
    (acts : priorToBaptism preparation)
    (temporal : ∀ a, postbaptismal a → ¬ priorToBaptism a) :
    (firstInRecovery rebuilding ∧ ¬ priorToBaptism rebuilding) ∧ ¬ postbaptismal preparation := ⟨⟨secondBuilding.1,temporal _ secondBuilding.2⟩,fun h => temporal _ h acts⟩

/-- III.84.6, arg. 3. The objector counts penance after baptism, confirmation and Eucharist. Calling it second is incompatible with that rank if a single order measures both descriptions. -/
theorem the_fourth_rite_in_a_numbered_list_cannot_be_second_in_that_same_numbering
    {R : Type}
    (penance : R)
    (rank : R → Nat)
    (listOrder : rank penance = 4) :
    rank penance ≠ 2 := by rw [listOrder]; decide

/-- III.84.6, ad 3. The first three rites belong to life in the intact ship. The reply accordingly reads second relative to the states of preservation and restoration. -/
theorem fourth_in_the_list_of_rites_and_second_in_the_order_of_remedies_use_different_orderings
    {R : Type}
    (penance : R)
    (rankInList orderOfRemedy : R → Nat)
    (enumerated : rankInList penance = 4)
    (historical : orderOfRemedy penance = 2) :
    rankInList penance ≠ orderOfRemedy penance ∧ ¬ (∀ r, rankInList r = orderOfRemedy r) := by
  have d : rankInList penance ≠ orderOfRemedy penance := by rw [enumerated,historical]; decide
  exact ⟨d,fun h => d (h _)⟩

/-- III.84.6, s. c.. Lombard IV.14 c.1 applies the shipwreck image to baptismal integrity and restoration. Sharing present integrity does not make the histories of the two persons identical. -/
theorem jeromes_image_distinguishes_the_person_whose_integrity_has_continued_from_the_person_who_recovers_what_was_lost
    {T : Type}
    (first wreck now : T)
    (kept regained : T → Prop)
    (unbroken : ∀ t, kept t)
    (firstGift : regained first)
    (lapse : ¬ regained wreck)
    (recovery : regained now) :
    (kept now ∧ regained now) ∧ (∃ t, kept t ∧ ¬ regained t) ∧ ¬ (∀ t, kept t ↔ regained t) := by
  have h := Lombard.jeromes_intact_ship_and_the_second_resource_after_loss_explain_two_different_histories_of_possession first wreck now kept regained unbroken firstGift lapse recovery
  exact ⟨h.1,h.2.1,h.2.2.2.2⟩

/-- III.84.6, co.. The determination invokes natural priority of what is ordered to life in itself over the remedy needed if an accident occurs. Baptism, confirmation, and Eucharist enter the first order. Penance enters the second after a loss. -/
theorem generation_growth_and_nourishment_belong_to_integrity_while_medicine_presupposes_a_contingent_loss
    {P : Type}
    (intact : P)
    (generation growth food fallen restoration : P → Prop)
    (begins : generation intact)
    (whole : ¬ fallen intact)
    (presupposition : ∀ p, restoration p → fallen p)
    (growthAndFood : growth intact ∧ food intact) :
    ((generation intact ∧ ¬ restoration intact) ∧ growth intact ∧ food intact) ∧ ¬ (∀ p, generation p → restoration p) := by
  have h := Aquinas.Tertia.spiritual_generation_and_a_remedy_after_a_fall_have_different_conditions_of_need P intact generation fallen restoration begins whole presupposition
  exact ⟨⟨h,growthAndFood⟩,fun all => h.2 (all _ h.1)⟩

/-- III.84.7, arg. 1. The objector holds that loving a good entails sorrow about its contrary and infers that penance can receive no further institution. -/
theorem assuming_that_a_natural_duty_cannot_receive_further_determination_would_exclude_the_institution_of_penitential_actions
    {A : Type}
    (repentance : A)
    (naturalDuty institution : A → Prop)
    (reason : naturalDuty repentance)
    (exclusive : ∀ a, naturalDuty a → ¬ institution a) :
    ¬ institution repentance := exclusive _ reason

/-- III.84.7, ad 1. Jonah 3 combines visible signs of sorrow with hope in God’s mercy under the prophet’s preaching. Natural reason can motivate regret and reparation without on its own establishing the promise of pardon. -/
theorem the_ninevites_hope_of_divine_pardon_adds_an_object_of_faith_to_the_natural_recognition_of_wrong
    {P : Type}
    (ninevite : P)
    (recognizesWrong hearsJonah hopesForMercy showsSorrow : P → Prop)
    (wrong : recognizesWrong ninevite)
    (preaching : hearsJonah ninevite)
    (natural : ∀ p, recognizesWrong p → showsSorrow p)
    (faith : ∀ p, hearsJonah p → recognizesWrong p → hopesForMercy p) :
    showsSorrow ninevite ∧ hopesForMercy ninevite := ⟨natural _ wrong,faith _ preaching wrong⟩

/-- III.84.7, arg. 2. Jeremiah 8 presupposes an older obligation to repent. The objection relies on a rule forbidding a new determination to a duty already present. -/
theorem jeremiahs_reproach_would_rule_out_a_new_institution_only_if_penitence_under_both_laws_were_identical_in_every_prescription
    {R : Type}
    (repentance : R)
    (commandedBefore canBeNewlyDetermined : R → Prop)
    (jeremiah : commandedBefore repentance)
    (exclusion : ∀ r, commandedBefore r → ¬ canBeNewlyDetermined r) :
    ¬ canBeNewlyDetermined repentance := exclusion _ jeremiah

/-- III.84.7, ad 2. Offering a ram for an offense implicitly acknowledges a fault. Joel 2 emphasizes inward sorrow. The new determination includes the purpose of submission to the keys through confession and satisfaction in hope grounded in the Passion. -/
theorem the_levitical_offering_can_acknowledge_fault_to_a_priest_before_the_institution_of_the_keys
    {C : Type}
    (offering : C)
    (broughtForOffense acknowledgesFault underKeys : C → Prop)
    (leviticus : broughtForOffense offering)
    (implicitConfession : ∀ c, broughtForOffense c → acknowledgesFault c)
    (chronology : ¬ underKeys offering) :
    acknowledgesFault offering ∧ ¬ (∀ c, acknowledgesFault c → underKeys c) := by
  have told := implicitConfession _ leviticus
  exact ⟨told,fun h => chronology (h _ told)⟩

/-- III.84.7, arg. 3. The objection takes the call in Matthew 4 as prior to Christ’s instruction on baptism, then compares the dates of teaching to the normal order of the remedies. -/
theorem a_public_summons_to_repent_that_preceded_all_instruction_on_baptism_would_reverse_the_proposed_order_on_that_dating
    (baptismTeaching callToRepent : Nat)
    (assumedReading : callToRepent < baptismTeaching) :
    ¬ baptismTeaching < callToRepent := Nat.not_lt_of_ge (Nat.le_of_lt assumedReading)

/-- III.84.7, ad 3. John 3 places Jesus’ instruction to Nicodemus before the imprisonment, while Matthew 4 reports his public summons afterward. The two Gospels need not follow the order in which they happen to be cited. -/
theorem johns_imprisonment_places_the_conversation_with_nicodemus_before_the_matthaean_summons
    (nicodemus prison summons : Nat)
    (john : nicodemus < prison)
    (matthew : prison < summons) :
    nicodemus < summons ∧ ¬ summons < nicodemus := by
  have order := Nat.lt_trans john matthew
  exact ⟨order,Nat.not_lt_of_ge (Nat.le_of_lt order)⟩

/-- III.84.7, arg. 4. The objection assumes Christ must use each rite he institutes. His sinlessness then raises a question excluded by the reply’s distinction between reception and principal efficacy. -/
theorem treating_personal_use_as_a_condition_for_institution_would_preclude_christs_institution_of_penance
    {R : Type}
    (penance : R)
    (institutedByChrist usedByChrist : R → Prop)
    (absence : ¬ usedByChrist penance)
    (necessary : ∀ r, institutedByChrist r → usedByChrist r) :
    ¬ institutedByChrist penance := fun h => absence (necessary _ h)

/-- III.84.7, ad 4. The reply distinguishes Christ’s reception from his giving, and the gift of the effect from a routine external administration. Receiving John’s baptism, the disciples’ baptismal ministry, and Christ’s own Eucharistic participation follow different patterns. -/
theorem christ_can_give_the_effect_of_penance_without_needing_to_receive_the_rite_as_a_penitent
    {A : Type}
    (christ : A)
    (sinned needsPenance givesPardon institutes : A → Prop)
    (sinless : ¬ sinned christ)
    (requirement : ∀ a, needsPenance a → sinned a)
    (authority : institutes christ)
    (gift : ∀ a, institutes a → givesPardon a) :
    (givesPardon christ ∧ ¬ needsPenance christ) ∧ ¬ (∀ a, institutes a → needsPenance a) := by
  have free : ¬ needsPenance christ := fun h => sinless (requirement _ h)
  exact ⟨⟨gift _ authority,free⟩,fun h => free (h _ authority)⟩

/-- III.84.7, s. c.. Luke 24 grounds the scope of the commission in the suffering and rising of Christ. The conjunction of repentance and forgiveness is the object of the proclamation. -/
theorem lukes_commission_joins_penitence_and_remission_in_christs_name_to_preaching_among_all_peoples
    {N : Type}
    (people : N)
    (addressed preachRepentance preachPardon : N → Prop)
    (mission : ∀ n, addressed n)
    (commission : ∀ n, addressed n → preachRepentance n ∧ preachPardon n) :
    preachRepentance people ∧ preachPardon people := commission _ (mission _)

/-- III.84.7, co.. Aquinas distinguishes preexisting matter such as bread or water from divine designation for sacramental use. He associates the summons, grant of keys, and post-resurrection commission with different features of the institution. -/
theorem antecedent_natural_reason_for_repentance_is_compatible_with_christ_determining_its_acts_ministry_and_source_of_efficacy
    {A : Type}
    (prior present : A)
    (natural prescribed keys efficacy : A → Prop)
    (reason : natural prior)
    (before : ¬ prescribed prior)
    (summons : prescribed present)
    (office : keys present)
    (pasch : efficacy present) :
    ¬ (∀ a, natural a → prescribed a) ∧ (prescribed present ∧ keys present ∧ efficacy present) := ⟨Aquinas.Tertia.natural_repentance_can_precede_the_institution_of_its_sacramental_form A prior natural prescribed reason before,summons,office,pasch⟩

end Aquinas.TwoOrdersOfRemedyAndTheInstitutionOfPenance
