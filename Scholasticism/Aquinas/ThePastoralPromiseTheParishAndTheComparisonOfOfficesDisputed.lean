import Scholasticism.Aquinas.ThePerfectionOfCharityTheCounselsAndTheTwoSonsDisputed

namespace Aquinas.ThePastoralPromiseTheParishAndTheComparisonOfOfficesDisputed

inductive MinisterCase where | bishop | parish | religious deriving DecidableEq
def hasParticularCare : MinisterCase → Bool | .religious => false | _ => true
def hasEnduringBond : MinisterCase → Bool | .parish => false | _ => true

/-- II-II.184.5, arg. 1. The objection compares the absence of a social class professing to be beginners or proficient with the assignment of particular states to perfection. The inference would work only if every stage were professed in the same respect. An intermediate stage treated as a way to an end disproves that uniformity. -/
theorem a_threefold_division_of_growth_implies_three_classes_of_profession_only_if_each_stage_is_professed_as_an_end
    {S : Type}
    (stage professedEnd : S → Prop)
    (beginning completion : S)
    (start : stage beginning ∧ ¬ professedEnd beginning)
    (goal : stage completion ∧ professedEnd completion) :
    (∃ s, stage s ∧ professedEnd s) ∧ ¬ (∀ s, stage s → professedEnd s) := ⟨⟨completion,goal⟩,fun all => start.2 (all _ start.1)⟩

/-- II-II.184.5, ad 1. Beginning and growth are pursued for the end. Where a promise names completion as its object and the initial stage differs from completion, undertaking that promise does not give it the initial stage as its professed final object. -/
theorem being_committed_to_the_goal_does_not_make_each_intermediate_stage_the_object_of_a_separate_profession
    {S : Type}
    (professed : S → Prop)
    (start goal : S)
    (undertaking : professed goal)
    (onlyEnd : ∀ s, professed s → s = goal)
    (priorStage : start ≠ goal) :
    professed goal ∧ ¬ professed start := ⟨undertaking,fun h => priorStage (onlyEnd _ h)⟩

/-- II-II.184.5, arg. 2. The objection reads profession as claiming present perfection and infers that an imperfect person professing it utters a falsehood in deed. The claim follows if present attainment is what the profession asserts. A promise to pursue an end has a different content. -/
theorem the_accusation_of_pretense_depends_on_what_the_profession_asserts_about_the_present
    {P : Type}
    (claimsAttainment attained falseClaim : P → Prop)
    (novice : P)
    (claim : claimsAttainment novice)
    (stillLearning : ¬ attained novice)
    (mismatch : ∀ p, claimsAttainment p → ¬ attained p → falseClaim p) :
    falseClaim novice := mismatch _ claim stillLearning

/-- II-II.184.5, ad 2. Philippians 3 describes pursuit together with an express denial of having attained. In Aquinas’s reply the content professed is the purpose of moving toward perfection. A person can truthfully profess that purpose while still needing growth. -/
theorem pauls_pursuit_in_philippians_can_make_a_profession_truthful_before_the_promised_end_is_attained
    {P : Type}
    (professesPursuit intends attained sincere : P → Prop)
    (pilgrim : P)
    (actual : professesPursuit pilgrim ∧ intends pilgrim)
    (unfinished : ¬ attained pilgrim)
    (truthRule : ∀ p, professesPursuit p → intends p → sincere p) :
    sincere pilgrim ∧ ¬ (∀ p, sincere p → attained p) := ⟨truthRule _ actual.1 actual.2,fun all => unfinished (all _ (truthRule _ actual.1 actual.2))⟩

/-- II-II.184.5, arg. 3. The objection applies John 15:13 and the gloss on Hebrews 12:4 to the charity expressed in martyrdom. Its proposed identification with a state requires interpreting the supreme act as a standing profession. The same love can be expressed by a person with no such prior undertaking. -/
theorem the_excellence_of_the_love_shown_in_martyrdom_is_a_claim_about_an_act
    {P : Type}
    (supremeAct professed : P → Prop)
    (witness : P)
    (actOfLove : supremeAct witness)
    (noUndertaking : ¬ professed witness) :
    ¬ (∀ p, supremeAct p → professed p) := fun all => noUndertaking (all _ actOfLove)

/-- II-II.184.5, ad 3. The reply grants the perfection of the act and applies the distinction between an act and a state. A state depends on an enduring obligation as well. Its absence therefore blocks the inference from the particular act. -/
theorem an_act_expressing_perfect_charity_can_occur_outside_a_solemn_perpetual_obligation
    {P : Type}
    (actOfLove permanentlyBound inState : P → Prop)
    (witness : P)
    (love : actOfLove witness)
    (absent : ¬ permanentlyBound witness)
    (required : ∀ p, inState p → permanentlyBound p) :
    actOfLove witness ∧ ¬ inState witness := ⟨love,fun h => absent (required _ h)⟩

/-- II-II.184.5, s. c.. Dionysius assigns the role of perfecting to the hierarch and describes the monks as being perfected. Aquinas applies the earlier test of solemn and perpetual undertaking to both, despite the different activities specified in their rites. -/
theorem dionysiuss_two_ranks_can_share_a_solemn_enduring_undertaking_while_having_different_relations_to_perfecting
    {P : Type}
    (solemn enduring stateOfLife : P → Prop)
    (monk bishop : P)
    (religion : solemn monk ∧ enduring monk)
    (pastoral : solemn bishop ∧ enduring bishop)
    (characterOfState : ∀ p, solemn p → enduring p → stateOfLife p) :
    stateOfLife monk ∧ stateOfLife bishop := Aquinas.CharityAndTheStateOfPerfection.religious_profession_and_episcopal_consecration_can_share_a_formal_condition solemn enduring stateOfLife monk bishop religion pastoral characterOfState

/-- II-II.184.6, arg. 1. The objection cites Jerome on Titus concerning the earlier use of presbyter and bishop. Coapplication of two names is compatible with several offices in their extension. Equating everything named by an earlier term would need a further connection between naming and office. -/
theorem the_identity_of_two_earlier_titles_would_establish_identity_of_offices_only_under_an_additional_rule_about_naming
    {P O : Type}
    (namedElder : P → Prop)
    (office : P → O)
    (first second : P)
    (names : namedElder first ∧ namedElder second)
    (different : office first ≠ office second) :
    ¬ (∀ p q, namedElder p → namedElder q → office p = office q) := fun h => different (h _ _ names.1 names.2)

/-- II-II.184.6, ad 1. Aquinas points to Acts 20:17,28 and First Timothy 5:17 to distinguish the use of words from his historical claim about differentiated offices. The same Ephesian addressees can bear two designations. The formal conclusion concerns the naming evidence, leaving the historical chronology dependent on further witnesses. -/
theorem the_elders_addressed_as_overseers_in_acts_can_bear_two_designations_without_the_word_alone_determining_rank
    {P : Type}
    (elder overseer : P → Prop)
    (ephesian : P)
    (summoned : elder ephesian)
    (addressed : overseer ephesian) :
    (∃ p, elder p ∧ overseer p) ∧ ¬ (∀ p, elder p → ¬ overseer p) := ⟨⟨ephesian,summoned,addressed⟩,fun all => all _ summoned addressed⟩

/-- II-II.184.6, arg. 2. The objection uses Acts 6 and the distinction of particular ministers. Aquinas separates sacramental ordination from the commission that assigns a particular cure. The person who can relinquish that commission despite being ordained gives the scope of the formal counterexample. -/
theorem ordination_and_the_assignment_of_a_pastoral_care_can_coincide_without_imposing_a_perpetual_charge
    {P : Type}
    (ordered commissioned bound : P → Prop)
    (minister : P)
    (ordination : ordered minister)
    (commission : commissioned minister)
    (limited : ¬ bound minister) :
    ¬ (∀ p, ordered p → commissioned p → bound p) := Aquinas.CharityAndTheStateOfPerfection.sacred_order_and_a_revocable_charge_do_not_entail_a_perpetual_office ordered commissioned bound minister ordination commission limited

/-- II-II.184.6, ad 2. The reply distinguishes ordination from a simple subsequent assignment to pastoral care. At an earlier time the order can be present without the commission. The same minister then retains the order upon receiving the particular charge. -/
theorem a_consecrated_minister_can_already_hold_an_order_before_a_particular_pastoral_office_is_committed
    {T : Type}
    (ordained charge : T → Prop)
    (first later : T)
    (ordination : ordained first ∧ ¬ charge first)
    (appointment : ordained later ∧ charge later) :
    first ≠ later ∧ ¬ (∀ t, ordained t → charge t) := ⟨fun eq => ordination.2 (eq ▸ appointment.2),fun h => ordination.2 (h _ ordination.1)⟩

/-- II-II.184.6, arg. 3. The objection appeals to pastoral charity as a duty shared with the bishop. Aquinas distinguishes a duty arising from a particular participation in care from being its principal holder. The objector’s inference would require their extensions to coincide. -/
theorem sharing_a_pastoral_duty_does_not_of_itself_make_two_persons_the_principal_holder_of_the_same_care
    {P : Type}
    (pastoral principal : P → Prop)
    (bishop delegate : P)
    (chief : pastoral bishop ∧ principal bishop)
    (portion : pastoral delegate ∧ ¬ principal delegate) :
    pastoral bishop ∧ ¬ (∀ p, pastoral p → principal p) := ⟨chief.1,fun h => portion.2 (h _ portion.1)⟩

/-- II-II.184.6, ad 3. The reply limits a parish holder’s responsibility to the share of care received from the bishop. If duties arise only under that delegation, an unassigned matter falls outside the particular office even while the assigned parish remains a genuine duty. -/
theorem a_delegated_duty_can_bind_a_pastor_in_the_matters_committed_without_extending_to_every_matter_in_the_diocese
    {A : Type}
    (committed obliged : A → Prop)
    (parish beyond : A)
    (assigned : committed parish)
    (ownWork : ∀ a, committed a ↔ obliged a)
    (limitOfCare : ¬ committed beyond) :
    obliged parish ∧ ¬ obliged beyond := ⟨(ownWork _).mp assigned,fun h => limitOfCare ((ownWork _).mpr h)⟩

/-- II-II.184.6, s. c.. Dionysius distinguishes perfecting, illuminating and purifying functions. Classifying all three under ministry leaves the scope of each different. The formal instance records a priest who illuminates while the consummating function is assigned to the bishop. -/
theorem the_three_functions_named_in_the_ecclesiastical_hierarchy_can_differ_even_where_each_is_a_sacred_ministry
    {P : Type}
    (ministry enlightens consummates : P → Prop)
    (bishop priest : P)
    (chief : ministry bishop ∧ consummates bishop)
    (middle : ministry priest ∧ enlightens priest ∧ ¬ consummates priest) :
    (∃ p, ministry p ∧ consummates p) ∧ (∃ p, ministry p ∧ enlightens p ∧ ¬ consummates p) := ⟨⟨bishop,chief⟩,⟨priest,middle⟩⟩

/-- II-II.184.7, arg. 1. The objection ranks the religious above the bishop because the religious renounces property while a bishop may retain possessions. This compares the actual adoption of one instrument. Another person can stand ready to relinquish what the circumstances require without having yet sold it. -/
theorem the_actual_sale_of_possessions_and_the_readiness_to_part_with_them_are_different_grounds_of_comparison
    {P : Type}
    (ready hasSold : P → Prop)
    (bishop monk : P)
    (bishopCase : ready bishop ∧ ¬ hasSold bishop)
    (monkCase : ready monk ∧ hasSold monk) :
    (∃ p, ready p ∧ hasSold p) ∧ ¬ (∀ p, ready p → hasSold p) := ⟨⟨monk,monkCase⟩,fun all => bishopCase.2 (all _ bishopCase.1)⟩

/-- II-II.184.7, ad 1. The reply locates actual renunciation among the instruments of perfection and readiness to yield one’s possessions among the direct demands of pastoral charity. The example needs an actual difference in present holdings and the specified readiness under need. -/
theorem equanimity_under_the_loss_of_goods_can_be_required_of_a_bishop_who_currently_retains_them
    {P : Type}
    (ready hasSold : P → Prop)
    (bishop monk : P)
    (bishopCase : ready bishop ∧ ¬ hasSold bishop)
    (monkCase : ready monk ∧ hasSold monk) :
    (∃ p, ready p ∧ hasSold p) ∧ ¬ (∀ p, ready p → hasSold p) := the_actual_sale_of_possessions_and_the_readiness_to_part_with_them_are_different_grounds_of_comparison ready hasSold bishop monk bishopCase monkCase

/-- II-II.184.7, arg. 2. The objection ascribes divine service to the religious and the care of neighbors to the bishop. It treats these descriptions as exclusive. A pastoral act can immediately help another while having the love of God as its motive. -/
theorem identifying_the_immediate_recipient_of_pastoral_work_does_not_settle_why_the_pastor_serves
    {A : Type}
    (assistsNeighbor forGod : A → Prop)
    (pastoralAct : A)
    (deed : assistsNeighbor pastoralAct ∧ forGod pastoralAct) :
    ¬ (∀ a, assistsNeighbor a → ¬ forGod a) := fun all => all _ deed.1 deed.2

/-- II-II.184.7, ad 2. Aquinas reads the exchange with Peter in John 21 as a question about his love followed by a charge to feed the flock. Carrying out a friend’s commission for another can therefore express the very love presupposed in its undertaking. -/
theorem the_service_of_another_requested_by_a_friend_can_itself_express_love_for_the_friend
    {P A : Type}
    (asked : P → A → Prop)
    (doesFor : A → P → Prop)
    (expresses : A → P → Prop)
    (christ : P)
    (ministry : A)
    (commission : asked christ ministry)
    (motive : doesFor ministry christ)
    (signOfLove : ∀ a p, asked p a → doesFor a p → expresses a p) :
    expresses ministry christ := signOfLove _ _ commission motive

/-- II-II.184.7, arg. 3. The objection appeals to Isaiah’s readiness to preach and Jeremiah’s wish to remain with God. The earlier account of Gregory’s bishop is a counterexample to classifying a bishop’s entire life by the active work of preaching. Both offices of attention remain required of the pastor. -/
theorem gregorys_images_of_isaiah_and_jeremiah_do_not_assign_the_entire_pastoral_office_exclusively_to_active_life
    {P L : Type}
    (attends : P → L → Prop)
    (ruler : P)
    (work contemplation : L)
    (gregory : attends ruler work ∧ attends ruler contemplation)
    (different : work ≠ contemplation) :
    ¬ (∀ l, attends ruler l → l = work) := Aquinas.TheTwoSistersTheMeasureOfMeritAndTheOrderOfLearningDisputed.gregorys_requirement_that_a_ruler_contemplate_blocks_the_identification_of_office_with_action_alone attends ruler work contemplation gregory different

/-- II-II.184.7, ad 3. Gregory commends the pastor’s excellence in work and contemplation. Aquinas adds that a pastor considers divine things for the sake of instructing others. One reflection can therefore contribute to the knowledge of two people through a later act of teaching. -/
theorem the_pastors_consideration_can_be_for_the_instruction_of_a_hearer_as_well_as_for_the_pastor
    {P A : Type}
    (considers learns : P → A → Prop)
    (teaches : P → P → A → Prop)
    (pastor hearer : P)
    (truthSeen : A)
    (own : considers pastor truthSeen)
    (instruction : teaches pastor hearer truthSeen)
    (communicate : ∀ p q a, considers p a → teaches p q a → learns q a) :
    considers pastor truthSeen ∧ learns hearer truthSeen := ⟨own,communicate _ _ _ own instruction⟩

/-- II-II.184.7, s. c.. The counterargument invokes the canon permitting a monk to become a bishop. With the stated rule forbidding transfer to a lower state it excludes a strict demotion. A strict superiority would require further grounds excluding equality. Aquinas supplies a different agent-and-recipient argument in his response. -/
theorem permission_for_a_monks_episcopal_consecration_excludes_a_lower_rank_given_the_rule_against_a_downward_transfer
    {S : Type}
    (mayMove lower : S → S → Prop)
    (monk bishop : S)
    (canon : mayMove monk bishop)
    (restriction : ∀ a d, lower d a → ¬ mayMove a d) :
    ¬ lower bishop monk := fun down => restriction _ _ down canon

/-- II-II.184.8, arg. 1. The objection treats Chrysostom’s praise of a steadfast public pastor as a ranking of states. His pilot analogy considers a practitioner who steers well under greater difficulty. Greater evidence in that test concerns the demonstrated ability of the individual. -/
theorem chrysostoms_pilot_at_sea_compares_the_evidence_of_excellence_under_distinct_difficulties
    {P : Type}
    (difficult perseveres tested : P → Prop)
    (pastor : P)
    (conditions : difficult pastor ∧ perseveres pastor)
    (evidence : ∀ p, difficult p → perseveres p → tested p) :
    tested pastor := evidence _ conditions.1 conditions.2

/-- II-II.184.8, ad 1. Aquinas offers both an episcopal interpretation of the dialogue and a reading focused on difficulty. The second reading distinguishes evidence furnished by a danger overcome from a recommendation that everyone seek that danger. -/
theorem the_pilots_safe_passage_in_chrysostom_is_evidence_of_skill_in_the_one_who_persevered
    {P : Type}
    (difficult perseveres tested : P → Prop)
    (pastor : P)
    (conditions : difficult pastor ∧ perseveres pastor)
    (evidence : ∀ p, difficult p → perseveres p → tested p) :
    tested pastor := chrysostoms_pilot_at_sea_compares_the_evidence_of_excellence_under_distinct_difficulties difficult perseveres tested pastor conditions evidence

/-- II-II.184.8, arg. 2. The objector cites Augustine’s letter to Valerius on the difficulty and blessedness of the episcopal, priestly or diaconal office. The passage qualifies its praise by faithful conduct. The conditional does not confer the same benefit on an officeholder who lacks the relevant conduct. -/
theorem augustines_praise_of_public_ministry_in_his_letter_to_valerius_depends_on_how_the_office_is_performed
    {P : Type}
    (inOffice faithful blessed : P → Prop)
    (good poor : P)
    (one : inOffice good ∧ faithful good)
    (other : inOffice poor ∧ ¬ blessed poor)
    (promise : ∀ p, inOffice p → faithful p → blessed p) :
    blessed good ∧ ¬ (∀ p, inOffice p → blessed p) := ⟨promise _ one.1 one.2,fun all => other.2 (all _ other.1)⟩

/-- II-II.184.8, ad 2. The reply applies the preceding distinction about difficulty as evidence of virtue in someone who acts well. A difficulty attached to an office does not by itself establish that every holder has the same virtue. -/
theorem the_blessedness_mentioned_by_augustine_is_qualified_by_faithful_exercise_of_the_office
    {P : Type}
    (inOffice faithful blessed : P → Prop)
    (good poor : P)
    (one : inOffice good ∧ faithful good)
    (other : inOffice poor ∧ ¬ blessed poor)
    (promise : ∀ p, inOffice p → faithful p → blessed p) :
    blessed good ∧ ¬ (∀ p, inOffice p → blessed p) := augustines_praise_of_public_ministry_in_his_letter_to_valerius_depends_on_how_the_office_is_performed inOffice faithful blessed good poor one other promise

/-- II-II.184.8, arg. 3. Augustine warns against treating desertion of a monastery as a qualification for ordination. The objection generalizes a judgment about clerical fitness into a universal ranking of states. The earlier case of two clerics who differ in state while sharing order and work restricts that inference. -/
theorem augustines_warning_to_aurelius_about_ordaining_a_bad_monk_does_not_identify_order_office_and_state
    {P O J S : Type}
    (orderOf : P → O)
    (office : P → J)
    (stateOf : P → S)
    (religious secular : P)
    (sameOrder : orderOf religious = orderOf secular)
    (sameWork : office religious = office secular)
    (stateDifferent : stateOf religious ≠ stateOf secular) :
    ¬ (∀ p q, orderOf p = orderOf q → office p = office q → stateOf p = stateOf q) := Aquinas.CharityAndTheStateOfPerfection.shared_order_and_office_leave_state_as_a_separate_dimension_of_comparison orderOf office stateOf religious secular sameOrder sameWork stateDifferent

/-- II-II.184.8, ad 3. Aquinas reads the letter to Aurelius as comparing qualifications for clerical order. Augustine’s example of the suitable monk whose capacity for ministry still requires examination distinguishes the requirements of the two works. -/
theorem being_well_suited_for_a_monastery_does_not_by_itself_establish_fitness_for_sacred_order
    {P : Type}
    (goodMonk fitCleric : P → Prop)
    (candidate : P)
    (monastic : goodMonk candidate)
    (notFit : ¬ fitCleric candidate) :
    ¬ (∀ p, goodMonk p → fitCleric p) := fun all => notFit (all _ monastic)

/-- II-II.184.8, arg. 4. The objection draws a comparison from Gelasius’s permission to ordain a monk and Jerome’s counsel to Rusticus. Acquiring a pastoral commission can leave the previous profession in force. The premise about transferring from one exclusive state to a lesser one then fails to describe this case. -/
theorem a_monks_promotion_to_an_office_can_add_a_duty_and_need_not_exchange_one_state_for_another
    {T : Type}
    (vowed hasCure : T → Prop)
    (before after : T)
    (first : vowed before ∧ ¬ hasCure before)
    (appointment : vowed after ∧ hasCure after) :
    (vowed before ∧ vowed after) ∧ ¬ (∀ t, hasCure t → ¬ vowed t) := ⟨⟨first.1,appointment.1⟩,fun h => h _ appointment.2 appointment.1⟩

/-- II-II.184.8, ad 4. The reply distinguishes a religious who receives pastoral care while retaining profession from a secular priest who relinquishes a cure to enter religion. The new state in the latter example is compatible with ceasing to hold the particular office, unlike the retention in the former example. -/
theorem the_direction_of_change_depends_on_whether_a_new_ministry_is_added_or_an_existing_cure_is_relinquished
    {P : Type}
    (professed holdsCure : P → Prop)
    (newPastor entrant : P)
    (retention : professed newPastor ∧ holdsCure newPastor)
    (release : professed entrant ∧ ¬ holdsCure entrant) :
    (∃ p, professed p ∧ holdsCure p) ∧ (∃ p, professed p ∧ ¬ holdsCure p) := ⟨⟨newPastor,retention⟩,⟨entrant,release⟩⟩

/-- II-II.184.8, arg. 5. The objection ranks a parish priest above a religious on the ground that the priest shares the bishop’s pastoral care. In the specified comparison the religious without a parish shares the enduring bond instead. Neither resembles the bishop on both coordinates of this example. -/
theorem the_parish_priest_and_the_religious_resemble_the_bishop_on_different_coordinates
:
    hasParticularCare .bishop = hasParticularCare .parish ∧
    hasEnduringBond .bishop ≠ hasEnduringBond .parish ∧
    hasParticularCare .bishop ≠ hasParticularCare .religious ∧
    hasEnduringBond .bishop = hasEnduringBond .religious := by decide

/-- II-II.184.8, ad 5. The reply specifies the respect of comparison. Sharing a pastoral task is one kind of resemblance and having a lasting obligation is another. The explicit three-person comparison supplies counterexamples to each proposed implication between them. -/
theorem similarity_in_care_does_not_entail_similarity_in_the_enduring_obligation_required_for_a_state
:
    ¬ (∀ p, hasParticularCare p = hasParticularCare .bishop →
       hasEnduringBond p = hasEnduringBond .bishop) ∧
    ¬ (∀ p, hasEnduringBond p = hasEnduringBond .bishop →
       hasParticularCare p = hasParticularCare .bishop) := by
  obtain ⟨care, bond, scope, years⟩ := the_parish_priest_and_the_religious_resemble_the_bishop_on_different_coordinates
  exact ⟨fun h => bond (h .parish care.symm).symm,
    fun h => scope (h .religious years.symm).symm⟩

/-- II-II.184.8, arg. 6. The objection moves from the difficulty of parish work to the virtue of anyone who carries it out. Distinguishing an arduous good work from an avoidable external impediment restricts the proposed universal comparison. In the latter case difficulty may result from a refusal of a reasonable precaution. -/
theorem the_claim_that_harder_work_always_implies_greater_virtue_requires_a_single_relevant_kind_of_difficulty
    {A : Type}
    (difficult greaterVirtue : A → Prop)
    (heedlessCare : A)
    (addedBurden : difficult heedlessCare)
    (noSign : ¬ greaterVirtue heedlessCare) :
    ¬ (∀ a, difficult a → greaterVirtue a) := fun h => noSign (h _ addedBurden)

/-- II-II.184.8, ad 6. Aquinas distinguishes the difficulty intrinsic to a good work from external hindrances. Steadfastness under an unexpected or necessary hindrance can indicate excellence, while leaving an avoidable one through indifference does not. The conclusion indexes the sign to the circumstances. -/
theorem fidelity_amid_an_unavoidable_obstacle_and_voluntarily_leaving_an_avoidable_hindrance_in_place_have_different_evidential_force
    {A : Type}
    (burden unavoidable perseveres signOfVirtue : A → Prop)
    (unforeseen avoidable : A)
    (one : burden unforeseen ∧ unavoidable unforeseen ∧ perseveres unforeseen)
    (other : burden avoidable ∧ ¬ signOfVirtue avoidable)
    (sign : ∀ a, unavoidable a → perseveres a → signOfVirtue a) :
    signOfVirtue unforeseen ∧ ¬ (∀ a, burden a → signOfVirtue a) := ⟨sign _ one.2.1 one.2.2,fun h => other.2 (h _ other.1)⟩

/-- II-II.184.8, s. c.. The counterargument cites the canon Duae on a secular clerk entering a monastery and interprets the private law as the Spirit’s direction. The comparison follows for the move described when guidance is taken to incline to the more perfect life. The result does not compare the merit of every person in the two states. -/
theorem the_spirits_private_law_in_the_cited_canon_ranks_a_particular_move_under_the_interpretation_given_to_its_motive
    {S : Type}
    (guided preferable : S → S → Prop)
    (present profession : S)
    (canon : guided present profession)
    (ruleOfDirection : ∀ a d, guided a d → preferable d a) :
    preferable profession present := ruleOfDirection _ _ canon

end Aquinas.ThePastoralPromiseTheParishAndTheComparisonOfOfficesDisputed
