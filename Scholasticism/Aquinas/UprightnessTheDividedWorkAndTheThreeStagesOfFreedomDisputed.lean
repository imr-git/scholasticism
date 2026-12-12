import Scholasticism.Aquinas.StatesAndOffices
import Scholasticism.Aquinas.TheTwoSistersTheMeasureOfMeritAndTheOrderOfLearningDisputed

namespace Aquinas.UprightnessTheDividedWorkAndTheThreeStagesOfFreedomDisputed

inductive Posture where | walking | standing | sitting | reclining deriving DecidableEq
def uprightPosture : Posture → Bool | .walking | .standing => true | _ => false
def atRest : Posture → Bool | .walking => false | _ => true

/-- II-II.183.1, arg. 1. The objector joins Ezekiel’s command to stand with a gloss on Psalm 32:1 that defines uprightness of heart by conforming the will to God. A further premise identifying moral uprightness with standing would carry this interpretation into the definition of a state. -/
theorem the_psalm_gloss_classifies_obedience_as_uprightness_before_the_objector_transfers_the_name_of_standing
    {P : Type}
    (conforms upright inState : P → Prop)
    (person : P)
    (obedient : conforms person)
    (gloss : ∀ p, conforms p → upright p)
    (transfer : ∀ p, upright p → inState p) :
    upright person ∧ inState person := ⟨gloss _ obedient,transfer _ (gloss _ obedient)⟩

/-- II-II.183.1, ad 1. Aquinas points out that an erect human who moves need not be standing still. The four postures make the two features independent. The human instance of standing in the model is exactly the posture combining uprightness and rest. -/
theorem the_upright_person_who_walks_supplies_a_counterexample_to_uprightness_as_the_whole_account_of_standing
:
    (∀ p, p = Posture.standing ↔ uprightPosture p = true ∧ atRest p = true) ∧
    (∃ p, uprightPosture p = true ∧ p ≠ .standing) := by
  constructor
  · intro p
    cases p <;> simp [uprightPosture,atRest]
  · exact ⟨.walking,rfl,by decide⟩

/-- II-II.183.1, arg. 2. The objection brings together Paul’s call to steadfastness, Gregory’s squared stone and Aristotle’s account of virtuous action. The argument passes from steadiness in an act to the standing condition of the person. That step requires an additional implication. -/
theorem an_immovable_act_of_virtue_yields_a_state_only_if_stability_of_an_operation_determines_the_persons_condition
    {P A : Type}
    (doesAct : P → A → Prop)
    (virtuous steady : A → Prop)
    (established : P → Prop)
    (agent : P)
    (deed : A)
    (virtue : virtuous deed ∧ doesAct agent deed)
    (habit : ∀ a, virtuous a → steady a)
    (passageToState : ∀ p a, doesAct p a → steady a → established p) :
    established agent := passageToState _ _ virtue.2 (habit _ virtue.1)

/-- II-II.183.1, ad 2. The reply uses two postures that meet the immobility condition but fail to be standing. Their difference shows that the failure occurs in more than one positive posture. -/
theorem resting_while_seated_and_resting_while_reclining_supply_two_distinct_counterexamples_to_immobility_alone
:
    ∃ a b, a ≠ b ∧ atRest a = true ∧ atRest b = true ∧
       a ≠ .standing ∧ b ≠ .standing :=
  ⟨.sitting,.reclining,by decide,rfl,rfl,by decide,by decide⟩

/-- II-II.183.1, arg. 3. The objection moves from the elevation suggested by standing to rank and office. Aquinas’s example of losing senatorial dignity supplies changes of rank across a stable personal condition. The two classifications can therefore vary independently in the indicated direction. -/
theorem promotion_in_grade_can_leave_a_persons_standing_obligation_in_place
    {T G S : Type}
    (grade : T → G)
    (standing : T → S)
    (before afterward : T)
    (promotion : grade before ≠ grade afterward)
    (permanent : standing before = standing afterward) :
    ¬ (∀ s t, grade s ≠ grade t → standing s ≠ standing t) := fun h => h _ _ promotion permanent

/-- II-II.183.1, ad 3. Aquinas assigns work to an office, superiority to a grade, and a stable personal condition to a state. The prior proof supplies an agent who performs a service while remaining free. Its use here concerns the relation of a work to its agent. -/
theorem a_free_person_who_performs_a_service_shows_why_work_and_standing_require_different_questions
    {P : Type}
    (serves free bound : P → Prop)
    (helper : P)
    (deed : serves helper)
    (liberty : free helper)
    (distinction : ∀ p, free p → ¬ bound p) :
    ¬ (∀ p, serves p → bound p) := Aquinas.StatesAndOffices.an_act_of_service_does_not_by_itself_fix_the_agents_state serves free bound helper deed liberty distinction

/-- II-II.183.1, s. c.. The cited canon treats both a capital cause and a cause of status as requiring personal appearance. Aquinas adduces the second class for the sense of the term and connects it with freedom and servitude. A requirement common to two kinds of appeal cannot define the second kind alone. -/
theorem the_canonical_rule_concerning_an_appeal_interprets_status_as_the_personal_condition_at_issue
    {C : Type}
    (capital concernsStatus inPerson : C → Prop)
    (trial caseOfLiberty : C)
    (examples : capital trial ∧ ¬ concernsStatus trial)
    (liberty : concernsStatus caseOfLiberty)
    (proceeding : ∀ c, capital c ∨ concernsStatus c → inPerson c) :
    inPerson caseOfLiberty ∧ ¬ (∀ c, inPerson c → concernsStatus c) := ⟨proceeding _ (Or.inr liberty),fun h => examples.2 (h _ (proceeding _ (Or.inl examples.1)))⟩

/-- II-II.183.2, arg. 1. The objector treats any diversity of offices as an obstacle to the unity sought in John 17. The counterexample holds professed faith fixed while distinguishing two offices. An inference from unity to identical assignment requires an additional premise. -/
theorem unity_in_johns_prayer_excludes_division_in_the_common_end_without_identifying_every_office
    {P F O : Type}
    (faith : P → F)
    (office : P → O)
    (first second : P)
    (shared : faith first = faith second)
    (distinct : office first ≠ office second) :
    ¬ (∀ p q, faith p = faith q → office p = office q) := fun all => distinct (all _ _ shared)

/-- II-II.183.2, ad 1. The reply interprets the members and joints in Ephesians 4:16 as bound by faith, charity and mutual assistance. Different assignments supply works exchanged between the members. The example records the same faith, reciprocal service, and distinct offices. -/
theorem two_members_can_share_faith_and_charity_and_serve_each_other_in_distinct_offices
    {P O : Type}
    (office : P → O)
    (serves sharedFaith charity : P → P → Prop)
    (first second : P)
    (works : serves first second ∧ serves second first)
    (faith : sharedFaith first second)
    (love : charity first second)
    (variety : office first ≠ office second) :
    ∃ p q, sharedFaith p q ∧ charity p q ∧ serves p q ∧ serves q p ∧ office p ≠ office q := ⟨first,second,faith,love,works.1,works.2,variety⟩

/-- II-II.183.2, arg. 2. The objector applies the maxim that nature does not use many where one suffices. For tasks that differ in the requisite capacity, the earlier body analogy supplies both tasks at the communal level even though the first member cannot do both. -/
theorem efficiency_does_not_require_a_single_minister_to_be_capable_of_every_necessary_task
    {P A : Type}
    (canDo : P → A → Prop)
    (first second : P)
    (sight hearing : A)
    (eyeCase : canDo first sight)
    (earCase : canDo second hearing)
    (difference : ¬ canDo first hearing) :
    (∃ p, canDo p sight) ∧ (∃ p, canDo p hearing) ∧ ¬ canDo first hearing := Aquinas.StatesAndOffices.the_division_of_tasks_can_supply_a_community_with_work_beyond_any_one_member canDo first second sight hearing eyeCase earCase difference

/-- II-II.183.2, ad 2. First Corinthians 12:17 asks where hearing would be if the entire body were an eye. Interpret the two members as eye and ear and their two tasks as seeing and hearing. A matched member performs its own task. The earlier two-language proof yields coverage of both tasks by the body without a member able to do both. -/
theorem pauls_eye_and_ear_give_the_same_distribution_of_capacities_as_the_earlier_two_speaker_example
:
    (∀ task : Bool, ∃ memberOfBody : Bool, memberOfBody = task) ∧
       ¬ (∃ memberOfBody : Bool, ∀ task : Bool, memberOfBody = task) :=
  Aquinas.TheSpeakerTheHearerAndTheRangeOfACommunityDisputed.every_language_can_be_spoken_in_a_church_whose_members_each_speak_only_their_own_language

/-- II-II.183.2, arg. 3. The objection joins Sirach on creatures loving their like to a political observation about dissension. A pair sharing love and peace while doing different work restricts the proposed implication. The identity of offices is distinct from the resemblance that may sustain friendship. -/
theorem resemblance_can_ground_one_bond_without_making_uniform_office_necessary_for_peace
    {P O : Type}
    (office : P → O)
    (atPeace shareLove : P → P → Prop)
    (first second : P)
    (friendship : shareLove first second)
    (concord : ∀ p q, shareLove p q → atPeace p q)
    (variety : office first ≠ office second) :
    atPeace first second ∧ ¬ (∀ p q, atPeace p q → office p = office q) := ⟨concord _ _ friendship,fun h => variety (h _ _ (concord _ _ friendship))⟩

/-- II-II.183.2, ad 3. Aquinas reads the Spirit’s bond of peace with Paul’s concern that members care for one another. Where the two perform distinct public tasks for the same good, more than one member participates. Their participation need not collapse the roles into a single assignment. -/
theorem shared_care_for_the_body_can_involve_members_with_different_assignments_in_the_same_public_good
    {P A G : Type}
    (office : P → A)
    (commonWork : A → G → Prop)
    (first second : P)
    (good : G)
    (firstWork : commonWork (office first) good)
    (secondWork : commonWork (office second) good)
    (variety : office first ≠ office second) :
    ∃ a d, a ≠ d ∧ commonWork a good ∧ commonWork d good := ⟨office first,office second,variety,firstWork,secondWork⟩

/-- II-II.183.2, s. c.. The gloss on Psalm 44:10 interprets different ornaments through apostolic teaching, martyrs’ confession, virgins’ purity and penitents’ mourning. The formal inference selects the first two gifts, referred to the same queen, to distinguish one recipient of adornment from a single form of adornment. -/
theorem the_queens_varied_adornment_in_the_psalm_gloss_can_refer_to_distinct_forms_of_goodness_in_one_church
    {G C : Type}
    (adorns : G → C → Prop)
    (teaching confession : G)
    (queen : C)
    (apostles : adorns teaching queen)
    (martyrs : adorns confession queen)
    (variety : teaching ≠ confession) :
    ¬ (∀ a d, adorns a queen → adorns d queen → a = d) := fun h => variety (h _ _ apostles martyrs)

/-- II-II.183.3, arg. 1. The objector moves from indefinitely many human acts to the impossibility of classifying offices by acts. In the model a natural number distinguishes the particular performance while a Boolean records its kind. Each fixed kind contains distinct performances at every successive pair of indices. -/
theorem infinitely_many_particular_actions_can_have_only_two_official_kinds
:
    (∀ k : Bool, ∀ n : Nat, (k,n) ≠ (k,n+1) ∧ (k,n).1 = (k,n+1).1) ∧
    (∀ a : Bool × Nat, a.1 = false ∨ a.1 = true) := by
  constructor
  · intro k n
    exact ⟨fun h => Nat.ne_of_lt (Nat.lt_succ_self n) (congrArg Prod.snd h),rfl⟩
  · intro a
    cases a.1 <;> simp

/-- II-II.183.3, ad 1. The reply distinguishes numerical or material variety from the formal species of the activity. The repeated-work model supplies two distinct performances with the same projection to their kind. No claim about the exact number of actual offices is required. -/
theorem classifying_an_act_by_its_formal_kind_identifies_distinct_performances_without_identifying_the_actions
:
    ¬ (∀ a b : Bool × Nat, a.1 = b.1 → a = b) := by
  intro injective
  have pair := infinitely_many_particular_actions_can_have_only_two_official_kinds.1 false 0
  exact pair.1 (injective _ _ pair.2)

/-- II-II.183.3, arg. 2. The objection observes that both lives and offices are distinguished with reference to activities. A private inquiry and a lesson for another can share an intellectual subject while differing by their direction toward a hearer. Choosing a different feature of an act can therefore change the division. -/
theorem two_classifications_using_acts_need_not_distinguish_persons_by_the_same_feature_of_an_act
    {A L O : Type}
    (lifeFeature : A → L)
    (officeFeature : A → O)
    (privateStudy teaching : A)
    (sameSubject : lifeFeature privateStudy = lifeFeature teaching)
    (differentDirection : officeFeature privateStudy ≠ officeFeature teaching) :
    ¬ (∀ a d, lifeFeature a = lifeFeature d → officeFeature a = officeFeature d) := fun h => differentDirection (h _ _ sameSubject)

/-- II-II.183.3, ad 2. Aquinas invokes teaching and judging as works that concern another. The teacher’s consideration of a truth and the communication of it are two relations. Describing the former alone can miss the relation in virtue of which the teacher acts for a hearer. -/
theorem a_teachers_office_includes_a_relation_to_the_pupil_to_whom_the_teacher_communicates
    {A P : Type}
    (considers : A → Prop)
    (communicates : A → P → Prop)
    (lesson reflection : A)
    (pupil : P)
    (instruction : considers lesson ∧ communicates lesson pupil)
    (solitary : considers reflection ∧ ¬ communicates reflection pupil) :
    (∃ a, considers a ∧ communicates a pupil) ∧ ¬ (∀ a, considers a → communicates a pupil) := ⟨⟨lesson,instruction⟩,fun h => solitary.2 (h _ solitary.1)⟩

/-- II-II.183.3, arg. 3. The objector infers a single division because acts occur in accounts of grade, office and state. The earlier example with different ranks within one office disproves the proposed coextension. The objector’s claim would require the two classification criteria to have identical results. -/
theorem sharing_an_office_does_not_force_equality_of_rank_even_if_both_can_be_described_through_actions
    {P O G : Type}
    (office : P → O)
    (grade : P → G)
    (first second : P)
    (same : office first = office second)
    (different : grade first ≠ grade second) :
    ¬ (∀ p q, office p = office q → grade p = grade q) := Aquinas.StatesAndOffices.difference_in_grade_can_persist_within_one_office office grade first second same different

/-- II-II.183.3, ad 3. Aquinas describes the concurrence of office and grade in a higher task and adds that a bishop’s undertaking also constitutes a state of perfection. The formal reading articulates three consequences of one appointment, each with its stated ground. -/
theorem an_episcopal_appointment_can_confer_distinct_relations_of_office_grade_and_stable_obligation_on_one_person
    {P : Type}
    (appointed higher bound office grade stateOfLife : P → Prop)
    (bishop : P)
    (appointment : appointed bishop ∧ higher bishop ∧ bound bishop)
    (work : ∀ p, appointed p → office p)
    (elevation : ∀ p, higher p → grade p)
    (standing : ∀ p, bound p → stateOfLife p) :
    office bishop ∧ grade bishop ∧ stateOfLife bishop := ⟨work _ appointment.1,elevation _ appointment.2.1,standing _ appointment.2.2⟩

/-- II-II.183.3, s. c.. Aquinas cites Isidore’s historical wordplay relating officium to efficere. If offices assign distinctive kinds of work and two assignments differ, they cannot denote the same office. This is a rule of classification conditional on the account of assignment. -/
theorem isidores_reading_of_office_in_terms_of_effecting_locates_the_comparison_in_the_work_assigned
    {O A : Type}
    (workOf : O → A)
    (officeA officeB : O)
    (tasksDiffer : workOf officeA ≠ workOf officeB) :
    officeA ≠ officeB := fun eq => tasksDiffer (congrArg workOf eq)

/-- II-II.183.4, arg. 1. The objection observes that beginners, the proficient and the perfect already classify charity. The earlier argument about charity’s degrees distinguishes a stage from every individual degree of growth. The same three headings can therefore occur in another classification without implying that every degree is a new state. -/
theorem a_threefold_scheme_for_charity_has_room_for_two_individual_degrees_that_also_have_one_stage_of_freedom
    {D S : Type}
    (stage : D → S)
    (first second : D)
    (middle : S)
    (difference : first ≠ second)
    (samePhase : stage first = middle ∧ stage second = middle) :
    ¬ (∀ a d, stage a = stage d → a = d) := Aquinas.StagesAndLossOfCharityDisputed.many_intermediate_degrees_refute_a_threefold_scheme_only_if_each_degree_must_be_a_different_stage stage first second middle difference samePhase

/-- II-II.183.4, ad 1. The reply joins Romans 5:5 on charity given by the Spirit with 2 Corinthians 3:17 on freedom. If a stage of freedom is classified through the stage of charity responsible for it, two distinct stages of charity produce distinct labels of freedom under that identification. -/
theorem the_same_threefold_division_can_apply_to_spiritual_freedom_through_the_charity_by_which_it_is_gained
    {P S : Type}
    (charityStage freedomStage : P → S)
    (first second : P)
    (different : charityStage first ≠ charityStage second)
    (relation : ∀ p, freedomStage p = charityStage p) :
    freedomStage first ≠ freedomStage second := fun eq => different ((relation first).symm.trans (eq.trans (relation second)))

/-- II-II.183.4, arg. 2. The objection asks how stages of study could concern freedom and servitude. A beginning in a pursuit outside the spiritual question supplies a counterexample to an unrestricted answer. The relevant pursuit still needs to be specified. -/
theorem a_beginner_in_an_unrelated_skill_need_have_no_corresponding_change_in_spiritual_state
    {A : Type}
    (beginning concernsFreedom : A → Prop)
    (craft : A)
    (newSkill : beginning craft)
    (unrelated : ¬ concernsFreedom craft) :
    ¬ (∀ a, beginning a → concernsFreedom a) := fun h => unrelated (h _ newSkill)

/-- II-II.183.4, ad 2. The reply expressly restricts the undertaking whose beginning, middle and end mark a state. A person may begin an art and yet fail to meet the condition for a beginning of the spiritual study in question. -/
theorem restricting_the_three_stages_to_the_pursuit_of_spiritual_freedom_excludes_a_merely_technical_beginning
    {A : Type}
    (beginning frees spiritualBeginning : A → Prop)
    (skill : A)
    (craft : beginning skill ∧ ¬ frees skill)
    (account : ∀ a, spiritualBeginning a ↔ beginning a ∧ frees a) :
    beginning skill ∧ ¬ spiritualBeginning skill := ⟨craft.1,fun h => craft.2 ((account _).mp h).2⟩

/-- II-II.183.4, arg. 3. The objection uses differences of more and less to treat every stage solely as a grade. Identifying two classificatory relations globally is stronger than finding a case bearing both. A second case where one relation varies and the other remains fixed suffices to disprove the identification. -/
theorem a_correlation_between_grade_and_state_in_one_case_does_not_merge_their_two_classifications
    {P S G : Type}
    (condition : P → S)
    (rank : P → G)
    (first second : P)
    (together : condition first = condition second)
    (separate : rank first ≠ rank second) :
    ¬ (∀ p q, condition p = condition q ↔ rank p = rank q) := fun h => separate ((h _ _).mp together)

/-- II-II.183.4, ad 3. Aquinas draws a comparison from the civil categories of freedom and servitude in his sources. If the two people differ both in standing and in grade, the same pair witnesses both distinctions. The claim records their concurrence in a historical example. -/
theorem a_difference_of_personal_condition_and_a_difference_of_grade_can_be_present_in_the_same_pair
    {P S G : Type}
    (stateOfLife : P → S)
    (grade : P → G)
    (first second : P)
    (standing : stateOfLife first ≠ stateOfLife second)
    (civilGrade : grade first ≠ grade second) :
    ∃ p q, stateOfLife p ≠ stateOfLife q ∧ grade p ≠ grade q := ⟨first,second,standing,civilGrade⟩

/-- II-II.183.4, s. c.. Gregory distinguishes beginnings, progress and perfection among the converted. Taking the two successive transitions at their word gives a middle stage related to both endpoints. The earlier formal argument about Augustine’s stages of charity isolates this same ordering, without identifying the authors’ examples. -/
theorem gregorys_middle_between_the_beginning_and_the_completion_has_the_same_order_structure_as_the_stages_of_charity
    {S : Type}
    (advances : S → S → Prop)
    (beginning growing completeStage : S)
    (first : advances beginning growing)
    (second : advances growing completeStage) :
    ∃ s, advances beginning s ∧ advances s completeStage := Aquinas.StagesAndLossOfCharityDisputed.augustines_image_of_birth_nourishment_and_strength_assigns_one_stage_between_origin_and_perfection advances beginning growing completeStage first second

end Aquinas.UprightnessTheDividedWorkAndTheThreeStagesOfFreedomDisputed
