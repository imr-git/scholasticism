import Scholasticism.Aquinas.TheHeadAndTheDifferentRecipientsOfItsInfluence

namespace Aquinas.OneHabitOfGraceAndSeveralSensesOfHeadship

/-- III.8.5, arg. 1. Romans 5 sets Christ and Adam in parallel. Transferring the distinction of personal and inherited fault into the gifts of Christ requires the analogy to preserve the intermediary nature. -/
theorem the_objection_from_adam_requires_the_same_mode_of_transmission_for_the_gift_as_for_the_inherited_fault
    {F G : Type}
    (act inherited : F)
    (corresponding : F → G)
    (adam : act ≠ inherited)
    (structuralParallel : ∀ x y, corresponding x = corresponding y → x = y) :
    corresponding act ≠ corresponding inherited := fun eq => adam (structuralParallel _ _ eq)

/-- III.8.5, ad 1. In Adam the person damages the nature which in descendants affects the person. Christ communicates grace by his personal action. Thus use of the Adamic route is no universal condition of communication. -/
theorem transmission_through_a_corrupted_nature_and_communication_by_personal_action_have_different_intermediaries
    {A : Type}
    (adamFault christGift : A)
    (transmitted mediatedByNature personalAction : A → Prop)
    (adam : transmitted adamFault ∧ mediatedByNature adamFault)
    (christ : personalAction christGift)
    (efficacy : ∀ a, personalAction a → transmitted a)
    (direct : ¬ mediatedByNature christGift) :
    (transmitted adamFault ∧ mediatedByNature adamFault) ∧ transmitted christGift ∧ ¬ (∀ a, transmitted a → mediatedByNature a) := ⟨adam,efficacy _ christ,fun all => direct (all _ (efficacy _ christ))⟩

/-- III.8.5, arg. 2. Personal sanctification and sanctifying another differ in their terms. The objection adds that each must proceed from a numerically different habit. -/
theorem distinguishing_two_acts_entails_two_habits_only_when_distinct_acts_require_distinct_habits
    {A H : Type}
    (sanctifiesSelf sanctifiesOther : A)
    (habitOf : A → H)
    (distinctActs : sanctifiesSelf ≠ sanctifiesOther)
    (divides : ∀ a b, a ≠ b → habitOf a ≠ habitOf b) :
    habitOf sanctifiesSelf ≠ habitOf sanctifiesOther := divides _ _ distinctActs

/-- III.8.5, ad 2. Aquinas distinguishes acts related as explanatory cause and consequence from independent acts which specify different habits. His earlier result constructs one eminent principle for both roles. -/
theorem the_same_habit_can_ground_the_perfection_of_its_bearer_and_through_that_perfection_a_communication_to_another
    {G P : Type}
    (grace : G)
    (member : P)
    (perfects eminent : G → Prop)
    (gives : G → P → Prop)
    (own : perfects grace)
    (degree : eminent grace)
    (communicates : ∀ g, perfects g → eminent g → ∀ p, gives g p) :
    ∃ g, g = grace ∧ perfects g ∧ gives g member := by
  obtain ⟨g,eq,personal,spread⟩ := Aquinas.HeadAndMembers.one_habit_with_personal_and_communicative_effects grace perfects eminent gives own degree communicates
  exact ⟨g,eq,personal,spread member⟩

/-- III.8.5, arg. 3. The objection lists union, individual grace and headship. The distinction of union from individual grace settles only one pair; it does not settle the remaining pair without an additional independence rule. -/
theorem three_descriptions_need_pairwise_distinct_referents_for_the_number_of_descriptions_to_settle_the_number_of_gifts
    {G : Type}
    (union personal : G)
    (firstPair : personal ≠ union) :
    ∃ head, personal ≠ union ∧ head = personal := ⟨personal,firstPair,rfl⟩

/-- III.8.5, s. c.. If a member receives from the very gift which perfects Christ, this gift already exercises the function by which he is the member’s head. This suffices to establish one common ground. -/
theorem the_grace_of_the_head_is_identified_with_the_personal_fullness_from_which_john_says_others_receive
    {G P : Type}
    (grace : G)
    (member : P)
    (perfects : G → Prop)
    (receivedFrom groundsHeadship : P → G → Prop)
    (fullness : perfects grace)
    (john : receivedFrom member grace)
    (office : ∀ p g, receivedFrom p g → groundsHeadship p g) :
    ∃ g, perfects g ∧ groundsHeadship member g := ⟨grace,fullness,office _ _ john⟩

/-- III.8.6, arg. 1. The objection combines First Samuel’s description of Saul with unity of the Church across the covenants. Transferring the office as well as the community supplies the contested step. -/
theorem sauls_title_as_head_in_israel_transfers_to_unqualified_ecclesial_headship_only_with_a_rule_about_the_office
    {C : Type}
    (israel church : C)
    (governs isEcclesialHead : C → Prop)
    (samuel : governs israel)
    (continuity : israel = church)
    (transfer : ∀ c, governs c → isEcclesialHead c) :
    isEcclesialHead church := continuity ▸ transfer _ samuel

/-- III.8.6, arg. 2. The objection uses the beneficial word which gives grace to hearers in Ephesians 4. The stronger conclusion requires treating speech which edifies as the interior source of grace. -/
theorem the_edifying_word_of_ephesians_counts_as_causal_headship_only_with_an_unqualified_transfer_from_giving_grace
    {P : Type}
    (speaker : P)
    (edifies givesGrace sourceWithin : P → Prop)
    (goodWord : edifies speaker)
    (ephesians : ∀ p, edifies p → givesGrace p)
    (extension : ∀ p, givesGrace p → sourceWithin p) :
    sourceWithin speaker := extension _ (ephesians _ goodWord)

/-- III.8.6, arg. 3. First Peter and Revelation distinguish the chief shepherd and the foundations of the city. Sharing the two titles establishes the third only through a further analogy. -/
theorem shared_names_of_shepherd_and_foundation_transfer_to_head_only_if_the_same_rule_governs_all_three_titles
    {T : Type}
    (shepherd foundation head : T)
    (shared : T → Prop)
    (peter : shared shepherd)
    (apocalypse : shared foundation)
    (analogy : shared shepherd → shared foundation → shared head) :
    shared head := analogy peter apocalypse

/-- III.8.6, ad 3. Augustine calls Peter, Paul and good bishops shepherds belonging to the one shepherd. Universal access through the door is reserved to Christ. A shared title therefore supplies no general rule about all titles. -/
theorem a_member_can_share_pastoral_office_while_the_name_of_the_sole_door_belongs_to_christ
    {P : Type}
    (christ minister : P)
    (pastor door : P → Prop)
    (principal : pastor christ ∧ door christ)
    (delegated : pastor minister)
    (onlyDoor : ∀ p, door p → p = christ)
    (person : minister ≠ christ) :
    (pastor christ ∧ door christ) ∧ (pastor minister ∧ ¬ door minister) ∧ ¬ (∀ p, pastor p → door p) := by
  have h : ¬ door minister := fun d => person (onlyDoor _ d)
  exact ⟨principal,⟨delegated,h⟩,fun all => h (all _ delegated)⟩

/-- III.8.6, s. c.. In Colossians 2 the relevant head is the one nourishing the united body. Aquinas restricts this interior source to Christ; the inference leaves subordinate exterior governance open. -/
theorem the_head_from_whom_the_whole_body_grows_is_unique_if_the_interior_source_of_growth_is_unique
    {P : Type}
    (christ : P)
    (nourishesWhole headInwardly : P → Prop)
    (colossians : ∀ p, headInwardly p → nourishesWhole p)
    (singular : ∀ p, nourishesWhole p → p = christ)
    (christGives : headInwardly christ) :
    headInwardly christ ∧ (∀ p, headInwardly p → p = christ) := ⟨christGives,fun p h => singular p (colossians p h)⟩

/-- III.8.7, arg. 1. The fault proceeds from the sinner’s own will. Excluding the title head requires that every relevant head directly produce the interior fault. -/
theorem the_objection_against_calling_the_devil_head_requires_headship_to_cause_the_evil_of_the_will_inwardly
    (directs inducesInwardly head : Prop)
    (voluntary : ¬ inducesInwardly)
    (criterion : head → directs)
    (extendsCriterion : directs → inducesInwardly) :
    ¬ head := fun h => voluntary (extendsCriterion (criterion h))

/-- III.8.7, ad 1. Aquinas allows an extrinsic suggestion leading someone toward evil while withholding interior authorship of the consent. The distinction denies that every suggested act has its fault inwardly caused by the suggester. -/
theorem external_suggestion_and_the_interiors_own_consent_can_enter_one_fault_without_identifying_their_causes
    {A : Type}
    (act : A)
    (suggested consents inwardlyCaused : A → Prop)
    (proposal : suggested act)
    (ownWill : consents act)
    (free : ∀ a, consents a → ¬ inwardlyCaused a) :
    (suggested act ∧ ¬ inwardlyCaused act) ∧ ¬ (∀ a, suggested a → inwardlyCaused a) := ⟨⟨proposal,free _ ownWill⟩,fun all => free _ ownWill (all _ proposal)⟩

/-- III.8.7, arg. 2. The cited ecclesiastical text distinguishes a thought which arises from free choice from a particular instigation by the devil. The objection correctly excludes a universal claim of instigation. -/
theorem a_single_unsuggested_fault_refutes_the_thesis_that_every_sin_requires_a_particular_external_suggestion
    {A : Type}
    (fault : A)
    (isWrong suggested : A → Prop)
    (ownMotion : isWrong fault)
    (unprompted : ¬ suggested fault) :
    ¬ (∀ a, isWrong a → suggested a) := fun all => unprompted (all _ ownMotion)

/-- III.8.7, arg. 3. Dionysius’s diverse defects are used to oppose unity of the wicked. The inference into lack of a common head requires ruling out every other respect in which the acts can agree. -/
theorem opposed_particular_aims_destroy_unity_only_if_the_body_requires_a_single_particular_converted_good
    {A G : Type}
    (first second : A)
    (aimsAt : A → G)
    (united : Prop)
    (opposed : aimsAt first ≠ aimsAt second)
    (uniformity : united → aimsAt first = aimsAt second) :
    ¬ united := fun u => opposed (uniformity u)

/-- III.8.7, s. c.. The gloss reads Job 18:17 as spoken of each wicked person with a further reference to the figure of their head. Identifying the head with the devil is the gloss’s interpretation. -/
theorem the_gloss_on_jobs_wicked_person_transfers_a_statement_from_individual_members_to_the_head
    {P : Type}
    (person head devil : P)
    (saidOf referredTo : P → Prop)
    (job : saidOf person)
    (gloss : saidOf person → referredTo head)
    (identity : head = devil) :
    saidOf person ∧ referredTo devil := ⟨job,identity ▸ gloss job⟩

/-- III.8.8, arg. 1. The objection compares the previously attributed headship of the devil with the proposed headship of Antichrist under one relation. The question is whether the respect really is the same. -/
theorem two_distinct_heads_in_one_respect_are_excluded_by_the_uniqueness_premise
    {P : Type}
    (devil antichrist : P)
    (head : P → Prop)
    (earlier : head devil)
    (unique : ∀ p q, head p → head q → p = q)
    (persons : devil ≠ antichrist) :
    ¬ head antichrist := fun h => persons (unique _ _ earlier h)

/-- III.8.8, arg. 2. The objection infers from Antichrist’s membership in the devil’s body to his exclusion as a head. It requires the same relation in the two claims. -/
theorem membership_in_one_body_excludes_every_kind_of_headship_only_under_an_unrestricted_incompatibility
    {P : Type}
    (antichrist : P)
    (member head : P → Prop)
    (subordinate : member antichrist)
    (exclusion : ∀ p, head p → ¬ member p) :
    ¬ head antichrist := fun h => exclusion _ h subordinate

/-- III.8.8, ad 2. Aquinas recalls the earlier case of a subordinate head. Two successive head relations give a counterexample to the exclusion of headship by membership under another. -/
theorem the_corresponding_head_can_stand_under_one_head_and_over_others_without_becoming_a_rival_first_principle
    {P : Type}
    (higher lower follower : P)
    (headOf : P → P → Prop)
    (subjection : headOf higher lower)
    (secondary : headOf lower follower) :
    (∃ x y z, headOf x y ∧ headOf y z) ∧ ¬ (∀ x y z, headOf x y → ¬ headOf y z) := ⟨⟨higher,lower,follower,subjection,secondary⟩,fun all => all _ _ _ subjection secondary⟩

/-- III.8.8, arg. 3. The objection gives an earlier wrongdoer as a counterexample when the title is understood as causal influence on each individual. -/
theorem a_later_persons_lack_of_influence_on_earlier_sinners_excludes_universal_causal_headship
    {P : Type}
    (earlier antichrist : P)
    (wicked : P → Prop)
    (influenced : P → P → Prop)
    (past : wicked earlier)
    (order : ¬ influenced antichrist earlier) :
    ¬ (∀ p, wicked p → influenced antichrist p) := fun all => order (all _ past)

/-- III.8.8, s. c.. The gloss on Job 21 shifts the subject of the passage as it identifies Antichrist. Reference to the head can occur within a larger description of the body. -/
theorem the_job_gloss_moves_from_the_wicked_body_to_the_figure_of_its_head_without_identifying_each_member_with_the_head
    {P : Type}
    (member antichrist : P)
    (earlierLines laterLines : P → Prop)
    (body : earlierLines member)
    (shift : laterLines antichrist)
    (distinction : ¬ laterLines member) :
    (earlierLines member ∧ laterLines antichrist) ∧ member ≠ antichrist := ⟨⟨body,shift⟩,fun e => distinction (e ▸ shift)⟩

/-- III.8.8, ad 1. The gloss assigns the presence in question to an effect of malice. Aquinas excludes both personal assumption and the inward indwelling proper to the Trinity. -/
theorem calling_antichrist_the_fulfillment_of_an_evil_pattern_does_not_give_the_devil_a_personal_union_with_him
    {P : Type}
    (devil antichrist : P)
    (imprint indwells personallyAssumes : P → P → Prop)
    (divine : P → Prop)
    (effect : imprint devil antichrist)
    (creature : ¬ divine devil)
    (inhabitation : ∀ p q, indwells p q → divine p)
    (noUnion : ¬ personallyAssumes devil antichrist) :
    imprint devil antichrist ∧ ¬ indwells devil antichrist ∧ ¬ personallyAssumes devil antichrist := ⟨effect,fun h => creature (inhabitation _ _ h),noUnion⟩

end Aquinas.OneHabitOfGraceAndSeveralSensesOfHeadship
