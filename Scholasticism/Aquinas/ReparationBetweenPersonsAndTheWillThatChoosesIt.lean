import Scholasticism.Aquinas.JusticeAsVirtue
import Scholasticism.Aquinas.ThePenitentialChoiceAndTheSpecialObjectOfAmendment

namespace Aquinas.ReparationBetweenPersonsAndTheWillThatChoosesIt

/-- III.85.3, arg. 1. The objection takes having God as the party to whom satisfaction is rendered to mean having God for the proper object by which a theological virtue is specified. -/
theorem satisfying_god_would_make_penance_a_theological_virtue_if_the_recipient_of_reparation_were_its_formal_object
    {H : Type}
    (penance : H)
    (towardGod hasGodAsObject theological moralJustice : H → Prop)
    (addressed : towardGod penance)
    (identification : ∀ h, towardGod h → hasGodAsObject h)
    (specific : ∀ h, hasGodAsObject h → theological h)
    (division : ∀ h, theological h → ¬ moralJustice h) :
    ¬ moralJustice penance := division _ (specific _ (identification _ addressed))

/-- III.85.3, ad 1. The object of justice includes what is distributed or exchanged. The recipient stands on the other side of the relation. Addressing an act to God can therefore occur without making the divine being the material object of the act. -/
theorem the_person_to_whom_reparation_is_due_and_the_acts_offered_as_reparation_occupy_distinct_roles
    {X : Type}
    (act god : X)
    (matterOfReparation addressedTo : X → Prop)
    (offering : matterOfReparation act)
    (recipient : addressedTo god)
    (role : ¬ matterOfReparation god) :
    (matterOfReparation act ∧ addressedTo god) ∧ act ≠ god ∧ ¬ (∀ x, addressedTo x → matterOfReparation x) := ⟨⟨offering,recipient⟩,fun h => role (h ▸ offering),fun h => role (h _ recipient)⟩

/-- III.85.3, arg. 2. The objection interprets Jeremiah 6 on mourning an only child as assigning an excess incompatible with the mean of moral justice. -/
theorem bitter_mourning_would_be_incompatible_with_justice_if_the_depth_of_penitential_sorrow_were_itself_an_excess_over_the_mean
    {A : Type}
    (lament : A)
    (bitter exceedsMean just : A → Prop)
    (jeremiah : bitter lament)
    (equation : ∀ a, bitter a → exceedsMean a)
    (mean : ∀ a, just a → ¬ exceedsMean a) :
    ¬ just lament := fun h => mean _ h (equation _ jeremiah)

/-- III.85.3, ad 2. Aquinas allows a superior to accept what the inferior can give even where perfect equality of repayment is unattainable. The argument distinguishes adequacy by acceptance from equality of value. -/
theorem a_person_can_offer_all_within_their_power_and_still_owe_more_than_they_can_equally_repay
    {O : Type}
    (offering : O)
    (allOneCan strictlyEqual accepted countsAsSatisfaction : O → Prop)
    (effort : allOneCan offering)
    (disparity : ¬ strictlyEqual offering)
    (consent : accepted offering)
    (qualification : ∀ x, allOneCan x → accepted x → countsAsSatisfaction x) :
    (countsAsSatisfaction offering ∧ ¬ strictlyEqual offering) ∧ ¬ (∀ x, countsAsSatisfaction x → strictlyEqual x) := by
  have h := qualification _ effort consent
  exact ⟨⟨h,disparity⟩,fun all => disparity (all _ h)⟩

/-- III.85.3, arg. 3. The objection grants the Aristotelian division and denies both possible placements. The reply contests the denial of exchange. -/
theorem an_exhaustive_division_into_distribution_and_exchange_would_exclude_penance_if_neither_kind_applied
    {H : Type}
    (penance : H)
    (just distributes commutes : H → Prop)
    (division : ∀ h, just h → distributes h ∨ commutes h)
    (excluded : ¬ distributes penance ∧ ¬ commutes penance) :
    ¬ just penance := fun h => (division _ h).elim excluded.1 excluded.2

/-- III.85.3, ad 3. The analogy is with giving thanks for a benefit. An offender can take up an amendment voluntarily, while a judge assesses an injury from the other side. Aquinas locates both operations under commutative justice. -/
theorem voluntary_reparation_by_the_offender_and_judicial_requital_can_both_concern_an_exchange_while_their_agents_differ
    {A P : Type}
    (amendment judicialAct : A)
    (penitent judge : P)
    (agent : A → P)
    (recompenses requites commutative : A → Prop)
    (parties : agent amendment = penitent ∧ agent judicialAct = judge)
    (offices : penitent ≠ judge)
    (acts : recompenses amendment ∧ requites judicialAct)
    (relation : ∀ a, recompenses a ∨ requites a → commutative a) :
    (commutative amendment ∧ commutative judicialAct) ∧ amendment ≠ judicialAct := ⟨⟨relation _ (Or.inl acts.1),relation _ (Or.inr acts.2)⟩,fun h => offices (parties.1.symm.trans ((congrArg agent h).trans parties.2))⟩

/-- III.85.3, arg. 4. The gloss on Luke 6 reads the Beatitude about weeping in relation to prudence’s appraisal of earthly and heavenly goods. The objection identifies that role with the proper classification of penance. -/
theorem associating_tears_with_prudence_would_assign_penance_to_prudence_only_if_the_virtue_directing_an_act_were_its_proper_species
    {A : Type}
    (tears : A)
    (penitential prudent specificallyPrudence : A → Prop)
    (act : penitential tears)
    (gloss : prudent tears)
    (transfer : ∀ a, penitential a → prudent a → specificallyPrudence a) :
    specificallyPrudence tears := transfer _ act gloss

/-- III.85.3, ad 4. The reply assigns faith to the Passion, hope to pardon, and charity to hatred of vice. Prudence directs moral action. Justice gives the act its character by ordering restitution, which can also call for temperance and fortitude. -/
theorem the_direction_of_prudence_and_support_of_faith_hope_and_love_can_coincide_in_an_act_specified_by_justice
    {A : Type}
    (amendment : A)
    (just moral prudent faithInPassion hopesPardon rejectsVice : A → Prop)
    (repair : just amendment)
    (character : ∀ a, just a → moral a)
    (direction : ∀ a, moral a → prudent a)
    (disposition : faithInPassion amendment ∧ hopesPardon amendment ∧ rejectsVice amendment) :
    (just amendment ∧ prudent amendment) ∧ (faithInPassion amendment ∧ hopesPardon amendment ∧ rejectsVice amendment) := ⟨⟨repair,direction _ (character _ repair)⟩,disposition⟩

/-- III.85.3, s. c.. The counterauthority combines a penitential definition attributed to Augustine with Cicero’s classification of vindication. The reckoning of the fault is applied by the sorrowing person to their own conduct. -/
theorem a_penitents_voluntary_requital_of_the_fault_can_fall_under_the_general_heading_of_justice
    {A : Type}
    (act : A)
    (redressesOwnFault reckonsInjury justice : A → Prop)
    (definition : redressesOwnFault act)
    (requital : ∀ a, redressesOwnFault a → reckonsInjury a)
    (ciceronian : ∀ a, reckonsInjury a → justice a) :
    justice act := ciceronian _ (requital _ definition)

/-- III.85.3, co.. Ceasing an offense does not by itself repair the relation to the person offended. Recompense places the act among exchanges. The analogy with the prodigal’s return to his father specifies the qualified sense of justice in an unequal relation. -/
theorem the_requirement_to_make_amends_to_an_offended_other_grounds_justice_even_where_civil_equality_is_absent
    {A : Type}
    (amendment : A)
    (repairs seeksRecompense justice equalCivilStanding : A → Prop)
    (offense : repairs amendment)
    (relation : ∀ a, repairs a → seeksRecompense a)
    (exchange : ∀ a, seeksRecompense a → justice a)
    (filial : ¬ equalCivilStanding amendment) :
    (justice amendment ∧ ¬ equalCivilStanding amendment) ∧ ¬ (∀ a, justice a → equalCivilStanding a) := by
  have h := Aquinas.Tertia.reparation_to_an_offended_party_places_penance_within_the_domain_of_justice A amendment repairs seeksRecompense justice offense relation exchange
  exact ⟨⟨h,filial⟩,fun all => filial (all _ h)⟩

/-- III.85.4, arg. 1. The objection relies on the location of sensitive sadness, then treats penitence in every sense as just that species of sadness. -/
theorem identifying_every_penitential_operation_with_sensitive_grief_would_assign_it_to_the_concupiscible_power
    {A : Type}
    (act : A)
    (penitential sensitiveGrief concupiscible : A → Prop)
    (penance : penitential act)
    (univocal : ∀ a, penitential a → sensitiveGrief a)
    (seat : ∀ a, sensitiveGrief a → concupiscible a) :
    concupiscible act := seat _ (univocal _ penance)

/-- III.85.4, ad 1. The reply grants the objection’s location for the passion. Aquinas identifies the seat of the virtuous choice separately, so that the first attribution need not transfer to every case. -/
theorem the_passion_of_penitential_sorrow_and_the_choice_to_amend_can_have_different_immediate_subjects
    {A : Type}
    (feeling choice : A)
    (penitential passion concupiscible : A → Prop)
    (affection : penitential feeling ∧ passion feeling)
    (seat : ∀ a, passion a → concupiscible a)
    (rationalChoice : penitential choice ∧ ¬ concupiscible choice) :
    concupiscible feeling ∧ ¬ (∀ a, penitential a → concupiscible a) := ⟨seat _ affection.2,fun all => rationalChoice.2 (all _ rationalChoice.1)⟩

/-- III.85.4, arg. 2. The objection starts from a penitential definition involving requital and transfers the psychological location of anger to every appetite for requital. -/
theorem classing_all_desire_for_requital_as_anger_would_locate_penitential_requital_in_the_irascible_power
    {A : Type}
    (amendment : A)
    (seeksRequital anger irascible : A → Prop)
    (definition : seeksRequital amendment)
    (assimilation : ∀ a, seeksRequital a → anger a)
    (seat : ∀ a, anger a → irascible a) :
    irascible amendment := seat _ (assimilation _ definition)

/-- III.85.4, ad 2. The reply distinguishes feeling anger against another from choosing a judgment regarding oneself or another through reason. The mode of appetite determines which power is at work. -/
theorem one_can_choose_requital_on_rational_grounds_without_experiencing_the_passion_of_anger_at_another
    {A : Type}
    (amendment angryReaction : A)
    (reasons feelsAnger will irascible : A → Prop)
    (casesGiven : reasons amendment ∧ feelsAnger angryReaction)
    (rational : ∀ a, reasons a → will a)
    (passion : ∀ a, feelsAnger a → irascible a)
    (selfJudgment : ¬ feelsAnger amendment) :
    (will amendment ∧ irascible angryReaction) ∧ ¬ (∀ a, will a → feelsAnger a) := by
  have rationalAct := rational _ casesGiven.1
  exact ⟨⟨rationalAct,passion _ casesGiven.2⟩,fun h => selfJudgment (h _ rationalAct)⟩

/-- III.85.4, arg. 3. The objector combines Aristotle on memory’s object with penance’s reference to earlier wrongdoing. The additional rule identifies every response about the past with cognitive recollection. -/
theorem the_past_object_would_locate_repentance_in_memory_if_every_response_to_a_past_event_were_an_act_of_recollection
    {A : Type}
    (repentance : A)
    (concernsPast recollects locatedInMemory : A → Prop)
    (past : concernsPast repentance)
    (reduction : ∀ a, concernsPast a → recollects a)
    (seat : ∀ a, recollects a → locatedInMemory a) :
    locatedInMemory repentance := seat _ (reduction _ past)

/-- III.85.4, ad 3. The answer distinguishes the apprehensive and the appetitive powers. The will’s response presupposes apprehension of the earlier deed without becoming an act of apprehension itself. -/
theorem presupposing_a_memory_of_the_offense_is_distinct_from_having_memory_as_the_seat_of_the_reparative_choice
    {A : Type}
    (amendment : A)
    (appetitive presupposesMemory actOfMemory : A → Prop)
    (choice : appetitive amendment)
    (dependence : ∀ a, appetitive a → presupposesMemory a)
    (distinction : ∀ a, appetitive a → ¬ actOfMemory a) :
    (presupposesMemory amendment ∧ ¬ actOfMemory amendment) ∧ ¬ (∀ a, presupposesMemory a → actOfMemory a) := by
  have before := dependence _ choice
  have no := distinction _ choice
  exact ⟨⟨before,no⟩,fun all => no (all _ before)⟩

/-- III.85.4, arg. 4. The objection reasons from the expulsion of sins across the powers and the maxim that nothing acts where it is not. An immediate-subject reading is needed for its conclusion. -/
theorem requiring_immediate_presence_in_every_power_affected_would_place_penance_in_each_power_it_reforms
    {P : Type}
    (affects subject : P → Prop)
    (scope : ∀ p, affects p)
    (localPresence : ∀ p, affects p → subject p) :
    ∀ p, subject p := fun p => localPresence p (scope p)

/-- III.85.4, ad 4. Aquinas invokes the will’s power of moving other faculties. This supplies a mediated causal relation from its own operation to several outcomes in distinct powers. -/
theorem the_will_can_produce_an_effect_in_a_second_power_without_seating_the_same_virtue_immediately_in_that_power
    {P : Type}
    (will other : P)
    (moves : P → P → Prop)
    (immediate receivesEffect : P → Prop)
    (subject : immediate will)
    (influence : moves will other)
    (mediation : ∀ p q, immediate p → moves p q → receivesEffect q)
    (distinction : ¬ immediate other) :
    receivesEffect other ∧ ¬ (∀ p, receivesEffect p → immediate p) := by
  have effect := mediation _ _ subject influence
  exact ⟨effect,fun all => distinction (all _ effect)⟩

/-- III.85.4, s. c.. Psalm 50 calls the contrite spirit a sacrifice and Psalm 53 speaks of sacrificing voluntarily. The argument concerns the willing agent of the offering. -/
theorem offering_the_contrite_spirit_as_a_sacrifice_implies_a_voluntary_act_on_the_psalmists_description
    {A : Type}
    (contrition : A)
    (offersSacrifice voluntary inWill : A → Prop)
    (contriteSpirit : offersSacrifice contrition)
    (willingSacrifice : ∀ a, offersSacrifice a → voluntary a)
    (faculty : ∀ a, voluntary a → inWill a) :
    inWill contrition := faculty _ (willingSacrifice _ contriteSpirit)

/-- III.85.4, co.. The account of justice in II–II.58.4 treats the relation of what is due to another as an object grasped by reason. Penance as virtue chooses amendment with respect to that same sort of relation. Its sensitive sorrow still has a different seat. -/
theorem the_relational_object_of_justice_requires_the_rational_appetite_for_the_choice_to_make_amends_to_god
    {P O : Type}
    (will sense : P)
    (due : O)
    (reaches : P → O → Prop)
    (sensible : O → Prop)
    (seatsVirtue : P → Prop)
    (limits : ∀ x, reaches sense x → sensible x)
    (relation : ¬ sensible due)
    (choice : reaches will due)
    (subject : ∀ p, seatsVirtue p ↔ reaches p due) :
    (seatsVirtue will ∧ ¬ seatsVirtue sense) ∧ ¬ reaches sense due := by
  have no := Aquinas.JusticeAsVirtue.a_relational_object_requires_the_appetite_informed_by_reason reaches sensible sense due limits relation
  exact ⟨⟨(subject _).2 choice,fun h => no ((subject _).1 h)⟩,no⟩

end Aquinas.ReparationBetweenPersonsAndTheWillThatChoosesIt
