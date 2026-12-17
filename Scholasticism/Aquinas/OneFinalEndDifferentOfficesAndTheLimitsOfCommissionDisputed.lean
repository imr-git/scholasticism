import Scholasticism.Aquinas.ReligiousCommunitiesAndEnds
import Scholasticism.Aquinas.AlmsRequestsAndTheInterpretationOfAnOutwardSignDisputed

namespace Aquinas.OneFinalEndDifferentOfficesAndTheLimitsOfCommissionDisputed

/-- II-II.188.1, arg. 1. The objection transfers the uniqueness of the highest good to every institution that makes Gregory’s total offering. The earlier result supplies two communities with one final end and different works. The uniqueness of the end is therefore insufficient for uniqueness of the work. -/
theorem gregorys_total_gift_can_be_common_to_two_institutions_with_different_works
    {C A E : Type}
    (work : C → A)
    (endOf : C → E)
    (first second : C)
    (different : work first ≠ work second)
    (same : endOf first = endOf second) :
    ¬ (∀ x y, endOf x = endOf y → work x = work y) := Aquinas.ReligiousCommunitiesAndEnds.one_common_end_of_charity_can_be_pursued_through_distinct_works work endOf first second different same

/-- II-II.188.1, ad 1. The totality in Gregory concerns how much of oneself is given. The mode of the service and the preparation for it provide two further comparisons. Two different works for the same end distinguish these questions. -/
theorem a_wholehearted_gift_of_service_can_receive_different_specifications_from_the_work_and_its_preparation
    {C A E : Type}
    (work : C → A)
    (endOf : C → E)
    (first second : C)
    (different : work first ≠ work second)
    (same : endOf first = endOf second) :
    ¬ (∀ x y, endOf x = endOf y → work x = work y) := gregorys_total_gift_can_be_common_to_two_institutions_with_different_works work endOf first second different same

/-- II-II.188.1, arg. 2. The objection appeals to the three common vows. Aquinas gives different ways to guard continence, including solitary retreat and mutual society. Their reference to a common commitment does not identify the ways of preparing for it. -/
theorem solitude_and_mutual_society_can_be_different_preparations_for_a_shared_commitment
    {A V : Type}
    (aids : A → V → Prop)
    (solitude company : A)
    (commitment : V)
    (first : aids solitude commitment)
    (second : aids company commitment)
    (different : solitude ≠ company) :
    ¬ (∀ a b, aids a commitment → aids b commitment → a = b) := fun all => different (all _ _ first second)

/-- II-II.188.1, ad 2. The reply treats both discipline and proximate end as sources of institutional diversity. Its concrete example separates a common vow from a unique means of observing it. -/
theorem the_common_vow_of_continence_can_be_observed_with_the_help_of_more_than_one_form_of_life
    {A V : Type}
    (aids : A → V → Prop)
    (solitude company : A)
    (commitment : V)
    (first : aids solitude commitment)
    (second : aids company commitment)
    (different : solitude ≠ company) :
    ¬ (∀ a b, aids a commitment → aids b commitment → a = b) := solitude_and_mutual_society_can_be_different_preparations_for_a_shared_commitment aids solitude company commitment first second different

/-- II-II.188.1, arg. 3. Jerome’s comparison of bishops across cities is an argument about the office which perfects. The objection transfers its unity to every recipient of formation. A common source of direction with diverse recipients supplies a counterexample to the transfer. -/
theorem the_same_episcopal_office_across_cities_can_be_exercised_toward_different_forms_of_religious_training
    {C B D : Type}
    (director : C → B)
    (discipline : C → D)
    (first second : C)
    (oneOffice : director first = director second)
    (training : discipline first ≠ discipline second) :
    ¬ (∀ x y, director x = director y → discipline x = discipline y) := fun all => training (all _ _ oneOffice)

/-- II-II.188.1, ad 3. Aquinas distinguishes the bishop as agent of formation from religious communities as recipients. The metaphysical comparison asserts greater unity on the side of the higher agent. The model exhibits one such configuration. -/
theorem unity_on_the_side_of_the_forming_office_does_not_entail_uniformity_of_all_the_recipients
    {C B D : Type}
    (director : C → B)
    (discipline : C → D)
    (first second : C)
    (oneOffice : director first = director second)
    (training : discipline first ≠ discipline second) :
    ¬ (∀ x y, director x = director y → discipline x = discipline y) := the_same_episcopal_office_across_cities_can_be_exercised_toward_different_forms_of_religious_training director discipline first second oneOffice training

/-- II-II.188.1, arg. 4. The objection treats institutional plurality as confusion. The reply concerns redundant foundations directed to the same thing in the same way without benefit or need. Two distinguishable assignments avoid that particular criticism. -/
theorem ordered_differences_in_end_or_method_can_avoid_the_pointless_duplication_addressed_by_the_decretal
    {C W : Type}
    (work : C → W)
    (redundant : C → C → Prop)
    (first second : C)
    (different : work first ≠ work second)
    (duplication : ∀ x y, redundant x y → work x = work y) :
    ¬ redundant first second := fun h => different (duplication _ _ h)

/-- II-II.188.1, ad 4. Aquinas connects oversight of new foundations with preventing useless duplication. The formal result addresses the stated case of confusion. It does not equate distinct works with actual ecclesiastical approval. -/
theorem a_distinction_of_actual_work_excludes_the_specified_form_of_redundant_foundation
    {C W : Type}
    (work : C → W)
    (redundant : C → C → Prop)
    (first second : C)
    (different : work first ≠ work second)
    (duplication : ∀ x y, redundant x y → work x = work y) :
    ¬ redundant first second := ordered_differences_in_end_or_method_can_avoid_the_pointless_duplication_addressed_by_the_decretal work redundant first second different duplication

/-- II-II.188.1, s. c.. Psalm 44 in the Vulgate describes the queen in varied dress. The earlier treatment of the same verse identified teaching and confession as distinguishable ecclesial adornments. Applying that example gives a single subject adorned by distinct gifts. -/
theorem the_variety_of_the_queens_adornment_supplies_the_earlier_psalm_example_of_distinct_gifts_in_one_subject
    {G C : Type}
    (adorns : G → C → Prop)
    (teaching confession : G)
    (queen : C)
    (apostles : adorns teaching queen)
    (martyrs : adorns confession queen)
    (different : teaching ≠ confession) :
    ¬ (∀ a d, adorns a queen → adorns d queen → a = d) := Aquinas.UprightnessTheDividedWorkAndTheThreeStagesOfFreedomDisputed.the_queens_varied_adornment_in_the_psalm_gloss_can_refer_to_distinct_forms_of_goodness_in_one_church adorns teaching confession queen apostles martyrs different

/-- II-II.188.2, arg. 1. Dionysius speaks of a single undivided life of service. Aquinas takes that unity to concern the governing intention. Service to another for God can therefore involve human contact and still have one ultimate end. -/
theorem an_undivided_end_of_divine_service_can_be_preserved_in_a_work_done_for_a_neighbor
    {A : Type}
    (servesNeighbor forGod derivesFromContemplation : A → Prop)
    (visit : A)
    (active : servesNeighbor visit)
    (intention : forGod visit)
    (derivation : ∀ a, servesNeighbor a → forGod a → derivesFromContemplation a) :
    servesNeighbor visit ∧ derivesFromContemplation visit := ⟨active,derivation _ active intention⟩

/-- II-II.188.2, ad 1. The reply derives the active work performed with an eye to God from contemplation of divine things. It distinguishes singularity of intention from physical absence of company. -/
theorem a_neighbors_good_sought_for_gods_sake_can_be_the_outward_work_of_an_intention_formed_by_contemplation
    {A : Type}
    (servesNeighbor forGod derivesFromContemplation : A → Prop)
    (visit : A)
    (active : servesNeighbor visit)
    (intention : forGod visit)
    (derivation : ∀ a, servesNeighbor a → forGod a → derivesFromContemplation a) :
    servesNeighbor visit ∧ derivesFromContemplation visit := an_undivided_end_of_divine_service_can_be_preserved_in_a_work_done_for_a_neighbor servesNeighbor forGod derivesFromContemplation visit active intention derivation

/-- II-II.188.2, arg. 2. The objection extends a canonical comparison between monks and regular canons to everything in their respective rules. Aquinas notes the restricted words in the decretal on postulation and the other decretal’s statement that the canons have a less stringent rule. -/
theorem a_common_prohibition_on_forensic_advocacy_does_not_transfer_every_monastic_observance_to_canons_regular
    {A : Type}
    (monks canons : A → Prop)
    (advocacy peculiar : A)
    (commonRule : monks advocacy ∧ canons advocacy)
    (specialRule : monks peculiar ∧ ¬ canons peculiar) :
    (∃ a, monks a ∧ canons a) ∧ ¬ (∀ a, monks a ↔ canons a) := ⟨⟨_,commonRule⟩,fun all => specialRule.2 ((all _).1 specialRule.1)⟩

/-- II-II.188.2, ad 2. Being alike with respect to one obligation cannot prove coincidence of two whole rules where a second observance differs. The proof uses the explicit limiting case which the reply identifies. -/
theorem the_decretals_limited_comparison_can_hold_even_where_another_observance_binds_only_one_of_the_two_groups
    {A : Type}
    (monks canons : A → Prop)
    (advocacy peculiar : A)
    (commonRule : monks advocacy ∧ canons advocacy)
    (specialRule : monks peculiar ∧ ¬ canons peculiar) :
    (∃ a, monks a ∧ canons a) ∧ ¬ (∀ a, monks a ↔ canons a) := a_common_prohibition_on_forensic_advocacy_does_not_transfer_every_monastic_observance_to_canons_regular monks canons advocacy peculiar commonRule specialRule

/-- II-II.188.2, arg. 3. Gregory speaks of leaving the present world. The objection treats this as absence from temporal affairs. Aquinas places John’s statements about disciples chosen out of the world and still in the world together. A person may be bodily present and free from the attachment under discussion. -/
theorem johns_account_of_disciples_chosen_out_of_the_world_and_present_in_it_distinguishes_presence_from_attachment
    {P : Type}
    (present attached serves : P → Prop)
    (disciple : P)
    (john : present disciple ∧ ¬ attached disciple)
    (james : serves disciple) :
    serves disciple ∧ ¬ (∀ p, present p → attached p) := ⟨james,fun all => john.2 (all _ john.1)⟩

/-- II-II.188.2, ad 3. James 1 joins care of orphans and widows with remaining unspotted by the world. The checked result applies the distinction of presence and affection to a person engaged in service. -/
theorem the_two_sayings_in_john_and_the_two_parts_of_jamess_precept_are_compatible_on_the_distinction_of_presence_and_affection
    {P : Type}
    (present attached serves : P → Prop)
    (disciple : P)
    (john : present disciple ∧ ¬ attached disciple)
    (james : serves disciple) :
    serves disciple ∧ ¬ (∀ p, present p → attached p) := johns_account_of_disciples_chosen_out_of_the_world_and_present_in_it_distinguishes_presence_from_attachment present attached serves disciple john james

/-- II-II.188.2, s. c.. James 1 includes visiting the vulnerable in its description of pure religion. The earlier argument on love of neighbor supplies the institutional inference from this charitable work to an admissible end. -/
theorem the_visit_to_a_widow_in_james_can_supply_a_charitable_end_for_a_community
    {A : Type}
    (aids charitable fitting : A → Prop)
    (visit : A)
    (widow : aids visit)
    (neighborLove : ∀ a, aids a → charitable a)
    (institution : ∀ a, charitable a → fitting a) :
    fitting visit := Aquinas.ReligiousCommunitiesAndEnds.the_love_of_neighbor_can_supply_an_end_for_an_active_religious_community aids charitable fitting visit widow neighborLove institution

/-- II-II.188.3, arg. 1. The objector reads Matthew 5 as excluding resistance in every case, then applies the result to the state of perfection. The formal link uses only the moral inference of the earlier objection under its explicit universal premise. -/
theorem the_universal_reading_of_the_sermon_on_the_mount_repeats_the_earlier_objections_assumption
    {A : Type}
    (resists violates wrong : A → Prop)
    (interpretation : ∀ a, resists a → violates a)
    (precept : ∀ a, violates a → wrong a) :
    ∀ a, resists a → wrong a := Aquinas.PeaceOfficeAndIntentionDisputed.the_objection_joins_the_sermon_on_the_mount_and_romans_under_a_universal_reading_of_nonresistance resists violates wrong interpretation precept

/-- II-II.188.3, ad 1. Aquinas distinguishes personal forgiveness from neglect of a person whose interests have been entrusted to someone else. He explicitly compares giving away one’s own property with giving away another’s. The proof concerns the authority to waive claims. -/
theorem forgiving_an_injury_to_oneself_does_not_dispose_of_an_entitlement_held_for_someone_else
    {C : Type}
    (own entrusted mayWaive : C → Prop)
    (mine neighbors : C)
    (personal : own mine)
    (trust : entrusted neighbors)
    (forgiveness : ∀ c, own c → mayWaive c)
    (stewardship : ∀ c, entrusted c → ¬ mayWaive c) :
    mayWaive mine ∧ ¬ mayWaive neighbors := ⟨forgiveness _ personal,stewardship _ trust⟩

/-- II-II.188.3, arg. 2. The objection compares two public offices and assumes that all legal advocacy is barred. The earlier reading of the same canonical restriction supplies the exception for charitable services under authorized direction. The inference from an unconditional ban consequently loses its premise. -/
theorem the_canonical_restriction_on_secular_advocacy_admits_a_case_of_authorized_assistance_to_the_poor
    {A : Type}
    (forGain charitable authorized moderate permitted : A → Prop)
    (gain service : A)
    (selfInterest : forGain gain)
    (need : charitable service ∧ authorized service ∧ moderate service)
    (exclusion : ∀ a, forGain a → ¬ permitted a)
    (helpRule : ∀ a, charitable a → authorized a → moderate a → permitted a) :
    ¬ permitted gain ∧ permitted service := Aquinas.ADelegatedMinistryBusinessForANeighborAndWorkForSupportDisputed.pauls_prohibition_of_entanglement_for_gain_does_not_exclude_an_action_for_a_neighbors_need forGain charitable authorized moderate permitted gain service selfInterest need exclusion helpRule

/-- II-II.188.3, ad 2. The reply applies the distinction of ends already used in the case of temporal business. The comparison here is confined to authority, the interest served and the motivation of the work. -/
theorem distinguishing_advocacy_for_gain_from_entrusted_charitable_service_limits_the_objectors_comparison
    {A : Type}
    (forGain charitable authorized moderate permitted : A → Prop)
    (gain service : A)
    (selfInterest : forGain gain)
    (need : charitable service ∧ authorized service ∧ moderate service)
    (exclusion : ∀ a, forGain a → ¬ permitted a)
    (helpRule : ∀ a, charitable a → authorized a → moderate a → permitted a) :
    ¬ permitted gain ∧ permitted service := the_canonical_restriction_on_secular_advocacy_admits_a_case_of_authorized_assistance_to_the_poor forGain charitable authorized moderate permitted gain service selfInterest need exclusion helpRule

/-- II-II.188.3, arg. 3. The objection cites a prohibition against returning to secular service after penance. Aquinas construes it under a description specifically distinguished from a service that the historical authority assigned as penance. The checked reading concerns the quantifier in the medieval norm. -/
theorem a_medieval_penitential_prohibition_and_a_prescribed_service_can_have_different_objects
    {A : Type}
    (secular excluded assigned : A → Prop)
    (returnToOffice penance : A)
    (canon : secular returnToOffice)
    (rule : ∀ a, secular a → excluded a)
    (historicalAssignment : assigned penance)
    (compatibility : ∀ a, assigned a → ¬ excluded a) :
    excluded returnToOffice ∧ ¬ (∀ a, excluded a) := ⟨rule _ canon,fun all => compatibility _ historicalAssignment (all _)⟩

/-- II-II.188.3, ad 3. The fact that an official instruction singles out a service under a different description defeats an inference about every possible office. The historical premise records Aquinas’s report of the practice. -/
theorem the_reported_penitential_assignment_limits_the_scope_of_the_prohibition_on_return_to_secular_office
    {A : Type}
    (secular excluded assigned : A → Prop)
    (returnToOffice penance : A)
    (canon : secular returnToOffice)
    (rule : ∀ a, secular a → excluded a)
    (historicalAssignment : assigned penance)
    (compatibility : ∀ a, assigned a → ¬ excluded a) :
    excluded returnToOffice ∧ ¬ (∀ a, excluded a) := a_medieval_penitential_prohibition_and_a_prescribed_service_can_have_different_objects secular excluded assigned returnToOffice penance canon rule historicalAssignment compatibility

/-- II-II.188.3, arg. 4. Isidore’s formulation requires a public edict. The objection infers from the religious person’s private standing that any public commission is impossible. Distinguishing authority of one’s own from authority conferred supplies a counterexample to that inference. -/
theorem a_private_profession_is_no_source_of_the_public_authority_required_in_isidores_description
    {P : Type}
    (ownAuthority commissioned authorized : P → Prop)
    (member : P)
    (privatePerson : ¬ ownAuthority member)
    (mandate : commissioned member)
    (authority : ∀ p, commissioned p → authorized p) :
    authorized member ∧ ¬ ownAuthority member := ⟨authority _ mandate,privatePerson⟩

/-- II-II.188.3, ad 4. Aquinas preserves the need for competent authority as a condition. His argument does not allow a private religious community to supply its own public authorization. -/
theorem a_public_commission_can_supply_authority_which_a_private_person_does_not_possess_by_profession
    {P : Type}
    (ownAuthority commissioned authorized : P → Prop)
    (member : P)
    (privatePerson : ¬ ownAuthority member)
    (mandate : commissioned member)
    (authority : ∀ p, commissioned p → authorized p) :
    authorized member ∧ ¬ ownAuthority member := a_private_profession_is_no_source_of_the_public_authority_required_in_isidores_description ownAuthority commissioned authorized member privatePerson mandate authority

/-- II-II.188.3, s. c.. Augustine’s letter presents David as a person in public service for whom Scripture gives favorable testimony. Aquinas uses this as a counterexample to an absolute exclusion from pleasing God. The limited logical result concerns the scope of that exclusion. -/
theorem augustines_citation_of_david_to_boniface_qualifies_the_proposed_universal_moral_exclusion
    {P : Type}
    (heldOffice commended : P → Prop)
    (david : P)
    (office : heldOffice david)
    (testimony : commended david) :
    ¬ (∀ p, heldOffice p → ¬ commended p) := fun universal => universal _ office testimony

/-- II-II.188.4, arg. 1. The objection quotes monastic texts about discipleship and turns the relationship of the religious person to a superior into a prohibition on teaching anyone else. Aquinas distinguishes the direction received from a superior from the service offered to listeners. -/
theorem the_disciplinary_relation_of_a_pupil_can_coexist_with_teaching_delegated_by_the_superior
    {P : Type}
    (underDirection teaches : P → P → Prop)
    (minister superior pupil : P)
    (commission : underDirection minister superior)
    (lessons : teaches minister pupil) :
    (∃ p, underDirection minister p) ∧ (∃ p, teaches minister p) := ⟨⟨_,commission⟩,⟨_,lessons⟩⟩

/-- II-II.188.4, ad 1. A minister receiving authority for teaching remains under the superior in exercising it. The two relations have different terms. -/
theorem a_minister_can_receive_direction_from_a_prelate_and_give_instruction_to_a_different_person
    {P : Type}
    (underDirection teaches : P → P → Prop)
    (minister superior pupil : P)
    (commission : underDirection minister superior)
    (lessons : teaches minister pupil) :
    (∃ p, underDirection minister p) ∧ (∃ p, teaches minister p) := the_disciplinary_relation_of_a_pupil_can_coexist_with_teaching_delegated_by_the_superior underDirection teaches minister superior pupil commission lessons

/-- II-II.188.4, arg. 2. The objection equates an institution’s proper work with independent authority over the work. Aquinas distinguishes the prelate to whom the charge belongs by office from others whose proper function is to assist the prelate. -/
theorem service_under_a_prelates_authority_can_be_a_communitys_ordinary_work_without_the_community_holding_the_prelates_office
    {P : Type}
    (ordinary assists authorized : P → Prop)
    (prelate minister : P)
    (office : ordinary prelate)
    (helper : assists minister ∧ ¬ ordinary minister)
    (commission : ∀ p, assists p → authorized p) :
    ordinary prelate ∧ authorized minister ∧ ¬ ordinary minister := ⟨office,commission _ helper.1,helper.2⟩

/-- II-II.188.4, ad 2. The comparable roles of competent superior and commissioned helper preserve the particular work of the community and the source of its authority. -/
theorem the_institutional_end_of_assisting_the_prelate_preserves_the_distinction_between_commission_and_ordinary_office
    {P : Type}
    (ordinary assists authorized : P → Prop)
    (prelate minister : P)
    (office : ordinary prelate)
    (helper : assists minister ∧ ¬ ordinary minister)
    (commission : ∀ p, assists p → authorized p) :
    ordinary prelate ∧ authorized minister ∧ ¬ ordinary minister := service_under_a_prelates_authority_can_be_a_communitys_ordinary_work_without_the_community_holding_the_prelates_office ordinary assists authorized prelate minister office helper commission

/-- II-II.188.4, arg. 3. The objection reasons from an open-ended number of entrants to an indefinitely large commission. In a numerical model every natural number is a possible candidate while only the first two are commissioned. The candidate numbered two already separates the sets.. -/
theorem an_unbounded_candidate_pool_does_not_make_a_selection_of_commissioned_ministers_unbounded
:
    (∀ n : Nat, ∃ m, n < m) ∧ ¬ (∀ n : Nat, n < 2) :=
  ⟨fun n => ⟨n+1,Nat.lt_succ_self _⟩,fun all => Nat.lt_irrefl 2 (all 2)⟩

/-- II-II.188.4, ad 3. The reply places particular permissions under the direction of superiors or a limit defined by prelates. From a membership condition and the necessary selection condition the proof excludes the proposed automatic commission. -/
theorem a_limit_set_by_those_entrusted_with_selection_can_exclude_a_candidate_despite_membership
    {P : Type}
    (member selected authorized : P → Prop)
    (candidate : P)
    (profession : member candidate)
    (outside : ¬ selected candidate)
    (limit : ∀ p, authorized p → selected p) :
    member candidate ∧ ¬ authorized candidate := ⟨profession,fun h => outside (limit _ h)⟩

/-- II-II.188.4, arg. 4. The objection multiplies the liability of the faithful by the possible number of preachers. Aquinas distinguishes revenues owed by law to ordinary ministers from support given in charity to others who do not demand payment. The latter relation can be real without a new enforceable claim. -/
theorem a_freely_offered_service_does_not_of_itself_add_an_enforceable_claim_against_each_hearer
    {P : Type}
    (publicCharge owedByLaw owedInCharity : P → Prop)
    (ordinary helper : P)
    (office : publicCharge ordinary)
    (maintenance : ∀ p, publicCharge p → owedByLaw p)
    (gift : owedInCharity helper ∧ ¬ owedByLaw helper) :
    owedByLaw ordinary ∧ owedInCharity helper ∧ ¬ (∀ p, owedInCharity p → owedByLaw p) := ⟨maintenance _ office,gift.1,fun all => gift.2 (all _ gift.1)⟩

/-- II-II.188.4, ad 4. Second Corinthians 8 supplies the qualification about burdens. Aquinas also describes a further case in which the ordinary authority must seek helpers and provide their support if voluntary services are unavailable and the ordinary ministers cannot suffice. -/
theorem the_duty_of_charity_to_a_volunteer_differs_from_a_legal_due_to_the_ordinary_minister
    {P : Type}
    (publicCharge owedByLaw owedInCharity : P → Prop)
    (ordinary helper : P)
    (office : publicCharge ordinary)
    (maintenance : ∀ p, publicCharge p → owedByLaw p)
    (gift : owedInCharity helper ∧ ¬ owedByLaw helper) :
    owedByLaw ordinary ∧ owedInCharity helper ∧ ¬ (∀ p, owedInCharity p → owedByLaw p) := a_freely_offered_service_does_not_of_itself_add_an_enforceable_claim_against_each_hearer publicCharge owedByLaw owedInCharity ordinary helper office maintenance gift

/-- II-II.188.4, arg. 5. The objection interprets the seventy-two as parish priests and excludes further helpers. Aquinas observes that Luke 10 describes sending them ahead into places Christ would visit and supplies no assignment of a fixed parish for each. A helper outside that condition defeats the converse inference. -/
theorem lukes_mission_of_the_seventy_two_does_not_assign_each_helper_a_determinate_parish
    {P : Type}
    (assists fixedParish resemblesDisciples : P → Prop)
    (itinerant : P)
    (mission : assists itinerant)
    (place : ¬ fixedParish itinerant)
    (comparison : ∀ p, assists p → resemblesDisciples p) :
    resemblesDisciples itinerant ∧ ¬ (∀ p, resemblesDisciples p → fixedParish p) := ⟨comparison _ mission,fun all => place (all _ (comparison _ mission))⟩

/-- II-II.188.4, ad 5. The reply includes other ministers assisting bishops within the pattern of the seventy-two. The further practical reason is the difficulty of finding enough suitable permanent ministers for all the communities. -/
theorem assisting_a_bishop_can_resemble_the_mission_in_luke_without_a_permanent_parish_assignment
    {P : Type}
    (assists fixedParish resemblesDisciples : P → Prop)
    (itinerant : P)
    (mission : assists itinerant)
    (place : ¬ fixedParish itinerant)
    (comparison : ∀ p, assists p → resemblesDisciples p) :
    resemblesDisciples itinerant ∧ ¬ (∀ p, resemblesDisciples p → fixedParish p) := lukes_mission_of_the_seventy_two_does_not_assign_each_helper_a_determinate_parish assists fixedParish resemblesDisciples itinerant mission place comparison

/-- II-II.188.4, s. c.. Cassian’s Abbot Nesteros describes several works including teaching, care for the sick, intercession and almsgiving. Aquinas extends the admissibility of a community constituted for a work of neighborly service to teaching under the same relevant description. -/
theorem cassians_nesteros_counts_teaching_and_care_of_the_sick_among_works_that_can_express_piety
    {A : Type}
    (servesNeighbor suited : A → Prop)
    (teaching nursing : A)
    (nesteros : servesNeighbor teaching ∧ servesNeighbor nursing)
    (institutions : ∀ a, servesNeighbor a → suited a) :
    suited nursing ∧ suited teaching := ⟨institutions _ nesteros.2,institutions _ nesteros.1⟩

end Aquinas.OneFinalEndDifferentOfficesAndTheLimitsOfCommissionDisputed
