import Scholasticism.Aquinas.NaturalEndowmentAndTheCompletionOfAnOrderByGrace

namespace Aquinas.Prima

/-- ST I. 108.5, arg. 1 Angel and heavenly power. -/
theorem a_common_description_only_bars_a_proper_title_if_the_description_and_the_title_have_identical_extension
    (Spirit : Type)
    (lower higher : Spirit)
    (messenger hasPower namedAngel : Spirit → Prop)
    (shared : ∀ x, messenger x ∧ hasPower x)
    (ranks : namedAngel lower ∧ ¬ namedAngel higher)
    : (messenger lower ∧ messenger higher) ∧ (hasPower higher ∧ ¬ namedAngel higher) ∧ ¬ (∀ x, messenger x → namedAngel x) := by
  exact ⟨⟨(shared _).1,(shared _).1⟩,⟨(shared _).2,ranks.2⟩,fun h => ranks.2 (h _ (shared _).1)⟩

/-- ST I. 108.5, arg. 2 The Lord of Psalm 99. -/
theorem the_psalms_confession_that_the_lord_is_god_excludes_a_created_lord_only_on_an_unqualified_use_of_the_name
    (Being : Type)
    (god minister : Being)
    (supreme rulesByGift : Being → Prop)
    (worship : supreme god)
    (uniqueness : ∀ x, supreme x → x = god)
    (office : rulesByGift minister)
    (distinction : minister ≠ god)
    : (supreme god ∧ ¬ supreme minister) ∧ ¬ (∀ x, rulesByGift x → supreme x) := by
  have n : ¬ supreme minister := fun h => distinction (uniqueness _ h)
  exact ⟨⟨worship,n⟩,fun law => n (law _ office)⟩

/-- ST I. 108.5, arg. 3 Three names in governance. -/
theorem sharing_the_function_of_government_does_not_identify_the_command_with_arranging_or_leading_its_execution
    (Act : Type)
    (directive disposition leading : Act)
    (governing : Act → Prop)
    (operations : governing directive ∧ governing disposition ∧ governing leading)
    (different : directive ≠ leading)
    : (governing disposition ∧ directive ≠ leading) ∧ ¬ (∀ a b, governing a → governing b → a = b) := by
  exact ⟨⟨operations.2.1,different⟩,fun rule => different (rule _ _ operations.1 operations.2.2)⟩

/-- ST I. 108.5, arg. 4 The scope of a prince’s charge. -/
theorem ruling_some_messengers_does_not_entail_ruling_every_company_engaged_in_an_execution
    (Order : Type)
    (arch principality angel further : Order)
    (governs : Order → Order → Prop)
    (shared : governs arch angel ∧ governs principality angel)
    (boundary : governs principality further ∧ ¬ governs arch further)
    : arch ≠ principality ∧ ¬ (∀ a b c, governs a c → governs b c → a = b) := by
  have d : arch ≠ principality := fun e => boundary.2 (e ▸ boundary.1)
  exact ⟨d,fun h => d (h _ _ _ shared.1 shared.2)⟩

/-- ST I. 108.5, arg. 5 Knowledge, love and their characteristic degree. -/
theorem the_shared_knowledge_of_seraph_and_cherub_is_compatible_with_a_special_name_for_one_of_them
    (Order Gift : Type)
    (cherub seraph : Order)
    (knowledge love : Gift)
    (has namedFor : Order → Gift → Prop)
    (title : namedFor cherub knowledge)
    (learning : has seraph knowledge)
    (different : seraph ≠ cherub)
    (charity : has cherub love ∧ has seraph love)
    : (has seraph knowledge ∧ has seraph love) ∧ namedFor cherub knowledge ∧ ¬ (∀ a, has a knowledge → a = cherub) := by
  have h := Lombard.a_gift_that_names_one_order_can_belong_to_another_order cherub seraph knowledge has namedFor title learning different
  exact ⟨⟨learning,charity.2⟩,h⟩

/-- ST I. 108.5, arg. 6 From a common indwelling to a named throne. -/
theorem calling_every_knower_and_lover_a_seat_of_god_would_not_make_each_of_them_a_member_of_the_named_order_of_thrones
    (Order : Type)
    (throne cherub : Order)
    (knows loves seat namedThrone : Order → Prop)
    (gifts : knows throne ∧ loves throne ∧ knows cherub ∧ loves cherub)
    (dwelling : ∀ x, knows x → loves x → seat x)
    (names : namedThrone throne ∧ ¬ namedThrone cherub)
    : (seat throne ∧ seat cherub) ∧ ¬ (∀ x, seat x → namedThrone x) := by
  have c := dwelling _ gifts.2.2.1 gifts.2.2.2
  exact ⟨⟨dwelling _ gifts.1 gifts.2.1,c⟩,fun law => names.2 (law _ c)⟩

/-- ST I. 108.5, s. c. From the first vision to the name cherubim. -/
theorem ezekiels_identification_at_the_chebar_supplies_the_name_of_the_living_creatures_seen_in_the_first_vision
    (Vision Creature : Type)
    (first later : Vision)
    (seen : Vision → Creature)
    (living recognizedCherub : Creature → Prop)
    (description : living (seen first))
    (recognition : recognizedCherub (seen later))
    (identityAtChebar : seen later = seen first)
    : (living (seen first) ∧ recognizedCherub (seen first)) ∧ (∃ x, living x ∧ recognizedCherub x) := by
  have c : recognizedCherub (seen first) := identityAtChebar ▸ recognition
  exact ⟨⟨description,c⟩,⟨seen first,description,c⟩⟩

/-- ST I. 108.5, s. c. What the biblical list establishes. -/
theorem the_scriptural_occurrence_of_an_angelic_name_does_not_itself_fix_the_position_of_the_named_order
    (Order : Type)
    (principality virtue : Order)
    (named : Order → Prop)
    (first second : Order → Nat)
    (attested : named principality ∧ named virtue)
    (firstList : first principality < first virtue)
    (secondList : second virtue < second principality)
    : (named principality ∧ named virtue) ∧ ¬ (∀ x y, named x → named y → first x < first y → second x < second y) := by
  exact ⟨attested,fun h => Nat.lt_asymm (h _ _ attested.1 attested.2 firstList) secondList⟩

/-- ST I. 108.5, co. Property, excess and participation. -/
theorem the_classification_of_a_human_by_rationality_can_preserve_sensation_and_a_participated_intelligence_without_using_either_as_the_proper_difference
    (Kind Perfection : Type)
    (human : Kind)
    (sense reason simple : Perfection)
    (possesses proportionate names : Kind → Perfection → Prop)
    (endowments : possesses human sense ∧ possesses human reason ∧ possesses human simple)
    (proper : proportionate human reason ∧ ¬ proportionate human sense ∧ ¬ proportionate human simple)
    (naming : ∀ k p, names k p ↔ proportionate k p)
    : (names human reason ∧ ¬ names human sense ∧ ¬ names human simple) ∧ ¬ (∀ p, possesses human p → names human p) := by
  have ns : ¬ names human sense := fun h => proper.2.1 ((naming _ _).mp h)
  exact ⟨⟨(naming _ _).mpr proper.1,ns,fun h => proper.2.2 ((naming _ _).mp h)⟩,fun law => ns (law _ endowments.1)⟩

/-- ST I. 108.5, co. Opposite directions of attribution. -/
theorem a_higher_orders_excess_with_respect_to_a_lower_perfection_explains_why_shared_possession_preserves_the_lower_orders_proper_title
    (Order Gift : Type)
    (higher lower : Order)
    (light : Gift)
    (has names exceeds : Order → Gift → Prop)
    (shared : has higher light ∧ has lower light)
    (over : exceeds higher light)
    (exclusion : ∀ x p, exceeds x p → ¬ names x p)
    (fitting : names lower light)
    : (has higher light ∧ ¬ names higher light) ∧ (has lower light ∧ names lower light) ∧ higher ≠ lower := by
  have h := a_shared_perfection_need_not_supply_each_orders_proper_name Order Gift higher lower light has names exceeds shared over exclusion
  exact ⟨h,⟨shared.2,fitting⟩,fun e => h.2 (e ▸ fitting)⟩

/-- ST I. 108.5, co. Reading Gregory by the ministries. -/
theorem gregorys_external_assignments_distinguish_greater_announcements_miracles_and_restraining_opposition_even_when_every_order_serves_god
    (Order Work : Type)
    (virtue power : Order)
    (miracle restraint : Work)
    (service : Order → Work)
    (servesGod : Order → Prop)
    (works : service virtue = miracle ∧ service power = restraint)
    (distinct : miracle ≠ restraint)
    (common : ∀ o, servesGod o)
    : (servesGod virtue ∧ servesGod power) ∧ virtue ≠ power ∧ ¬ (∀ a b, servesGod a → servesGod b → service a = service b) := by
  have d : service virtue ≠ service power := fun e => distinct (works.1.symm.trans (e.trans works.2))
  exact ⟨⟨common _,common _⟩,fun e => d (congrArg service e),fun f => d (f _ _ (common _) (common _))⟩

/-- ST I. 108.5, ad 1 A simple manifestation or an immediate message. -/
theorem immediate_message_to_humans_and_a_simple_common_manifestation_supply_two_different_accounts_of_the_lowest_orders_name
    (Order : Type)
    (low high : Order)
    (manifests extra directlyToUs : Order → Prop)
    (common : manifests low ∧ manifests high)
    (distinction : ¬ extra low ∧ extra high)
    (commission : directlyToUs low ∧ ¬ directlyToUs high)
    : (manifests low ∧ ¬ extra low ∧ directlyToUs low) ∧ (manifests high ∧ ¬ directlyToUs high) ∧ ¬ (∀ o, manifests o → directlyToUs o) := by
  exact ⟨⟨common.1,distinction.1,commission.1⟩,⟨common.2,commission.2⟩,fun h => commission.2 (h _ common.2)⟩

/-- ST I. 108.5, ad 1 Two senses of power. -/
theorem possessing_a_power_of_operation_is_weaker_than_the_constancy_in_receiving_and_acting_that_names_the_order_of_virtues
    (Order : Type)
    (virtue other : Order)
    (power firmToReceive firmToAct title : Order → Prop)
    (abilities : power virtue ∧ power other)
    (excess : firmToReceive virtue ∧ firmToAct virtue)
    (limit : ¬ firmToAct other)
    (proper : ∀ o, title o ↔ firmToReceive o ∧ firmToAct o)
    : (title virtue ∧ ¬ title other) ∧ ¬ (∀ o, power o → title o) := by
  have n : ¬ title other := fun h => limit ((proper _).mp h).2
  exact ⟨⟨(proper _).mpr excess,n⟩,fun h => n (h _ abilities.2)⟩

/-- ST I. 108.5, ad 2 Lordship by participation. -/
theorem a_dominion_can_receive_authority_from_its_source_while_retaining_the_freedom_from_servility_signified_by_its_name
    (Being : Type)
    (god dominion : Being)
    (origin free steadfast seeks rules : Being → Prop)
    (receivesFrom : Being → Being → Prop)
    (source : origin god)
    (originUnique : ∀ x, origin x → x = god)
    (gift : receivesFrom dominion god)
    (distinction : dominion ≠ god)
    (likeness : free dominion ∧ steadfast dominion ∧ seeks dominion)
    (useOfGift : ∀ x, receivesFrom x god → steadfast x → rules x)
    : (origin god ∧ rules dominion ∧ ¬ origin dominion) ∧ (free dominion ∧ seeks dominion) ∧ ¬ (∀ x, rules x → origin x) := by
  have r := useOfGift _ gift likeness.2.1
  have n : ¬ origin dominion := fun h => distinction (originUnique _ h)
  exact ⟨⟨source,r,n⟩,⟨likeness.1,likeness.2.2⟩,fun f => n (f _ r)⟩

/-- ST I. 108.5, ad 3 A command carried into effect. -/
theorem issuing_a_directive_arranging_its_execution_and_leading_those_who_carry_it_out_identify_three_distinct_offices
    (Order Work : Type)
    (dominion power prince : Order)
    (command arrange lead : Work)
    (duty : Order → Work)
    (assignment : duty dominion = command ∧ duty power = arrange ∧ duty prince = lead)
    (works : command ≠ arrange ∧ command ≠ lead ∧ arrange ≠ lead)
    : dominion ≠ power ∧ dominion ≠ prince ∧ power ≠ prince := by
  exact ⟨fun e => works.1 (assignment.1.symm.trans ((congrArg duty e).trans assignment.2.1)),fun e => works.2.1 (assignment.1.symm.trans ((congrArg duty e).trans assignment.2.2)),fun e => works.2.2 (assignment.2.1.symm.trans ((congrArg duty e).trans assignment.2.2))⟩

/-- ST I. 108.5, ad 4 The middle term in a comparison. -/
theorem an_archangel_can_lead_one_order_and_receive_direction_from_another_without_being_the_highest_of_the_three
    (Order : Type)
    (angel arch prince : Order)
    (degree : Order → Nat)
    (leads : Order → Order → Prop)
    (levels : degree angel < degree arch ∧ degree arch < degree prince)
    (leadership : ∀ a b, degree b < degree a → leads a b)
    : (leads arch angel ∧ leads prince arch) ∧ degree angel < degree prince ∧ ¬ (∀ a, degree a ≤ degree arch) := by
  exact ⟨⟨leadership _ _ levels.1,leadership _ _ levels.2⟩,Nat.lt_trans levels.1 levels.2,fun h => Nat.not_le_of_lt levels.2 (h prince)⟩

/-- ST I. 108.5, ad 5 Three properties of fire. -/
theorem the_three_images_of_fire_distinguish_direction_effect_on_a_recipient_and_the_communication_of_light
    (Angel : Type)
    (seraph pupil : Angel)
    (upward hot bright : Angel → Prop)
    (directed lit : Angel → Prop)
    (kindles purges illuminates : Angel → Angel → Prop)
    (image : upward seraph ∧ hot seraph ∧ bright seraph)
    (motion : ∀ a, upward a → directed a)
    (action : ∀ a, hot a → kindles a pupil ∧ purges a pupil)
    (clarity : ∀ a, bright a → lit a ∧ illuminates a pupil)
    : (directed seraph ∧ lit seraph) ∧ (kindles seraph pupil ∧ purges seraph pupil ∧ illuminates seraph pupil) := by
  have h := action _ image.2.1
  have l := clarity _ image.2.2
  exact ⟨⟨motion _ image.1,l.1⟩,h.1,h.2,l.2⟩

/-- ST I. 108.5, ad 5 Four aspects of the cherubic name. -/
theorem the_fullness_expressed_by_cherubim_includes_received_illumination_contemplation_of_order_and_the_communication_of_knowledge
    (Angel : Type)
    (cherub recipient : Angel)
    (sees receives contemplates full : Angel → Prop)
    (teaches : Angel → Angel → Prop)
    (sight : sees cherub)
    (light : receives cherub)
    (visionOfOrder : ∀ a, sees a → receives a → contemplates a)
    (abundance : ∀ a, receives a → contemplates a → full a)
    (outpouring : ∀ a, full a → teaches a recipient)
    : (sees cherub ∧ receives cherub ∧ contemplates cherub) ∧ (full cherub ∧ teaches cherub recipient) := by
  have c := visionOfOrder _ sight light
  have f := abundance _ light c
  exact ⟨⟨sight,light,c⟩,f,outpouring _ f⟩

/-- ST I. 108.5, ad 6 Inclusion of perfections in the first hierarchy. -/
theorem a_higher_excellence_that_includes_the_lower_one_need_not_be_included_in_the_lower_excellence
    (Order : Type)
    (throne cherub seraph : Order)
    (access fullness ardor : Order → Prop)
    (station : access throne ∧ ¬ fullness throne ∧ ¬ ardor throne)
    (higher : fullness cherub ∧ ardor seraph)
    (inclusion : ∀ a, fullness a ∨ ardor a → access a)
    : (access cherub ∧ access seraph) ∧ ¬ (∀ a, access a → fullness a ∨ ardor a) := by
  refine ⟨⟨inclusion _ (Or.inl higher.1),inclusion _ (Or.inr higher.2)⟩,?_⟩
  intro h
  exact (h _ station.1).elim station.2.1 station.2.2

/-- ST I. 108.5, ad 6 Four properties of a seat. -/
theorem the_seats_analogy_reverses_the_direction_of_support_while_preserving_receptivity_height_and_readiness
    (Being : Type)
    (seat sitter angel god : Being)
    (supports receives : Being → Being → Prop)
    (ready raised : Being → Prop)
    (furniture : supports seat sitter ∧ receives seat sitter)
    (spiritual : supports god angel ∧ receives angel god)
    (attributes : raised angel ∧ ready angel)
    (independent : ¬ supports angel god)
    : (supports seat sitter ∧ receives seat sitter) ∧ (raised angel ∧ ready angel ∧ receives angel god) ∧ (supports god angel ∧ ¬ supports angel god) ∧ ¬ (∀ a b, receives a b → supports a b) := by
  exact ⟨furniture,⟨attributes.1,attributes.2,spiritual.2⟩,⟨spiritual.1,independent⟩,fun f => independent (f _ _ spiritual.2)⟩

end Aquinas.Prima
