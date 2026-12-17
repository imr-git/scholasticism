import Scholasticism.Lombard.CreationAndImpeccabilityArguments
namespace Lombard

/-- III.13.1. Likeness of the saints’ gifts to the gift of the head does not entail numerical identity. SCTA pl-l3d13c1-d1e117, pl-l3d13c1-d1e126. -/
theorem the_members_can_receive_similar_grace_without_possessing_the_heads_identical_gift {Gift : Type}
    (head members : Gift)
    (like : Gift → Gift → Prop)
    (measured : Gift → Prop)
    (participation : like members head)
    (limited : measured members)
    (full : ¬ measured head) :
    like members head ∧ members ≠ head := by
  exact ⟨participation, fun same => full (same ▸ limited)⟩

/-- III.13.1. Ambrose’s immutability argument and the distinct bearer relation. SCTA pl-l3d13c1-d1e191, pl-l3d13c1-d1e206, pl-l3d13c1-d1e224. -/
theorem the_subject_of_a_changing_manifestation_is_not_thereby_changing_in_divine_wisdom {Wisdom Person : Type}
    (divine human : Wisdom)
    (christ : Person)
    (wiseBy : Person → Wisdom → Prop)
    (mayChange : Wisdom → Prop)
    (both : wiseBy christ divine ∧ wiseBy christ human)
    (immutability : ¬ mayChange divine)
    (creaturely : mayChange human) :
    divine ≠ human ∧ (∃ p, wiseBy p divine ∧ wiseBy p human) := by
  exact ⟨fun eq => immutability (eq ▸ creaturely), ⟨christ, both⟩⟩

/-- III.14.1. The distinction between extension and mode invalidates the objection from unequal wisdom. SCTA pl-l3d14c1-d1e117, pl-l3d14c1-d1e120, pl-l3d14c1-d1e123, pl-l3d14c1-d1e127, pl-l3d14c1-d1e148. -/
theorem coextensive_knowledge_does_not_require_equal_clarity_of_knowing {Knower Object : Type}
    (god soul : Knower)
    (object : Object)
    (knows : Knower → Object → Prop)
    (clarity : Knower → Object → Nat)
    (scope : ∀ x, knows soul x ↔ knows god x)
    (superior : clarity soul object < clarity god object) :
    (∀ x, knows soul x ↔ knows god x) ∧ ¬ (∀ x, clarity soul x = clarity god x) := by
  refine ⟨scope, ?_⟩
  intro same
  have unequal := Nat.ne_of_lt superior
  exact unequal (same object)

/-- III.14.1. The explicit argument from the person’s knowledge to the soul’s. SCTA pl-l3d14c1-d1e139, pl-l3d14c1-d1e151, pl-l3d14c1-d1e163, pl-l3d14c1-d1e170. -/
theorem the_scope_of_christs_knowledge_transfers_to_his_soul_under_the_stated_principle {Person Soul Object : Type}
    (christ : Person)
    (soulOf : Person → Soul)
    (knows : Person → Object → Prop)
    (grasps : Soul → Object → Prop)
    (personally : ∀ x, knows christ x)
    (principle : ∀ p x, knows p x → grasps (soulOf p) x) :
    ∀ x, grasps (soulOf christ) x := by
  intro x
  exact principle christ x (personally x)

/-- III.14.2. A temporal human description of the bearer does not establish that the power originated in time. SCTA pl-l3d14c2-d1e120, pl-l3d14c2-d1e132, pl-l3d14c2-d1e136. -/
theorem the_temporal_human_description_does_not_date_the_persons_divine_power {Time : Type}
    (early late : Time)
    (power human : Time → Prop)
    (eternal : ∀ t, power t)
    (before : ¬ human early)
    (union : human late) :
    (power late ∧ human late) ∧ (power early ∧ ¬ human early) := by
  exact ⟨⟨eternal late, union⟩, eternal early, before⟩

/-- III.14. Lombard answers the objection that to know all would include self-creation. SCTA pl-l3d14c1-d1e145, pl-l3d14c1-d1e148, pl-l3d14c2-d1e117. -/
theorem knowing_what_the_creator_does_does_not_confer_the_power_to_do_it {Work : Type}
    (creation : Work)
    (godKnows soulKnows soulCan : Work → Prop)
    (science : ∀ w, godKnows w → soulKnows w)
    (creationKnown : godKnows creation)
    (creature : ¬ soulCan creation) :
    soulKnows creation ∧ ¬ (∀ w, soulKnows w → soulCan w) := by
  have knows := science creation creationKnown
  exact ⟨knows, fun skill => creature (skill creation knows)⟩

/-- III.13 c.1 §8, Magister Sententiarum textus originalis, parallel to Quaracchi II p. 607 n. a. Personal reference to the Son does not multiply the essential wisdom common to the Trinity. -/
theorem the_begotten_wisdom_reading_can_designate_the_son_while_the_three_persons_share_one_essential_wisdom {Person Nature Expression : Type}
    (father son spirit : Person)
    (begottenWisdom word : Expression)
    (refers : Expression → Person)
    (nature : Person → Nature)
    (wise : Nature → Prop)
    (begotten : Person → Prop)
    (title : refers begottenWisdom = son)
    (wordName : refers word = son)
    (birth : begotten son)
    (common : nature son = nature father)
    (allThree : nature spirit = nature son)
    (wisdom : wise (nature son))
    (paternity : ¬ begotten father) :
    (refers begottenWisdom = son ∧ begotten (refers begottenWisdom)) ∧ (wise (nature father) ∧ wise (nature spirit)) ∧ (nature father = nature son ∧ nature son = nature spirit) ∧ ¬ (∀ p, wise (nature p) → begotten p) := by
  have reading := born_wisdom_can_denominate_the_begotten_person_while_wisdom_itself_is_essential father son begottenWisdom word refers nature wise begotten title wordName birth common wisdom paternity
  have third : wise (nature spirit) := allThree.symm ▸ wisdom
  exact ⟨⟨reading.1.trans wordName, reading.2.1⟩, ⟨reading.2.2.1, third⟩, ⟨common.symm, allThree.symm⟩, reading.2.2.2⟩

/-- III.13 c.1 §8, Magister Sententiarum lectio secunda, parallel to the Quaracchi II p. 607 apparatus. The Father is termed unbegotten personally while one wisdom remains common. -/
theorem the_unbegotten_wisdom_reading_distinguishes_the_fathers_personal_designation_from_the_wisdom_common_to_all_three {Person Wisdom : Type}
    (father son spirit : Person)
    (commonWisdom : Wisdom)
    (essentialWisdom : Person → Wisdom)
    (unbegotten : Person → Prop)
    (fatherName : unbegotten father)
    (sonFromFather : ¬ unbegotten son)
    (first : essentialWisdom father = commonWisdom)
    (second : essentialWisdom son = commonWisdom)
    (third : essentialWisdom spirit = commonWisdom) :
    (essentialWisdom father = essentialWisdom son ∧ essentialWisdom son = essentialWisdom spirit) ∧ father ≠ son ∧ ¬ (∀ a b, essentialWisdom a = essentialWisdom b → unbegotten a → unbegotten b) := by
  have one := first.trans second.symm
  have distinct : father ≠ son := fun same => sonFromFather (same ▸ fatherName)
  exact ⟨⟨one, second.trans third.symm⟩, distinct, fun transfer => sonFromFather (transfer father son one fatherName)⟩

/-- III.13. Ambrose identifies the growing sense by eliminating the alternative nature. SCTA pl-l3d13c1-d1e191, pl-l3d13c1-d1e206. -/
theorem the_inference_from_growth_to_a_human_intellect_requires_excluding_the_divine_intellect_from_change {Intellect : Type}
    (growing human divine : Intellect)
    (changes isAssumed : Intellect → Prop)
    (alternatives : growing = human ∨ growing = divine)
    (growth : changes growing)
    (immutability : ¬ changes divine)
    (inChrist : isAssumed growing) :
    growing = human ∧ isAssumed human ∧ growing ≠ divine := by
  have excluded : growing ≠ divine := fun equal => immutability (equal ▸ growth)
  have humanity := alternatives.resolve_right excluded
  exact ⟨humanity, humanity ▸ inChrist, excluded⟩

/-- III.14. Lombard records a two-stage disjunction from Ambrose’s future tense to a proposed new acquisition by the soul. SCTA pl-l3d14c2-d1e120. -/
theorem the_objection_locates_new_omnipotence_in_the_soul_only_under_its_unqualified_reading_of_reception {Subject : Type}
    (person nature soul flesh : Subject)
    (newlyReceives alwaysHas : Subject → Prop)
    (firstFork : newlyReceives person ∨ newlyReceives nature)
    (continuity : alwaysHas person)
    (novelty : ∀ s, newlyReceives s → ¬ alwaysHas s)
    (secondFork : newlyReceives nature → newlyReceives soul ∨ newlyReceives flesh)
    (bodilyLimit : ¬ newlyReceives flesh) :
    (¬ newlyReceives person ∧ newlyReceives nature) ∧ newlyReceives soul := by
  have personExcluded : ¬ newlyReceives person := fun h => novelty person h continuity
  have natural := firstFork.resolve_left personExcluded
  exact ⟨⟨personExcluded, natural⟩, (secondFork natural).resolve_right bodilyLimit⟩

/-- III.14. Lombard takes the future reception of power personally while restricting the temporal description to the person as human. SCTA pl-l3d14c2-d1e132. -/
theorem a_newly_true_human_description_of_the_omnipotent_person_does_not_require_new_possession_of_omnipotence {Time : Type}
    (early late : Time)
    (power human : Time → Prop)
    (eternal : ∀ t, power t)
    (before : ¬ human early)
    (union : human late) :
    ((¬ (human early ∧ power early)) ∧ (human late ∧ power late)) ∧ ¬ (¬ power early ∧ power late) := by
  have stages := the_temporal_human_description_does_not_date_the_persons_divine_power early late power human eternal before union
  exact ⟨⟨fun h => stages.2.2 h.1, stages.1.2, stages.1.1⟩, fun acquisition => acquisition.1 stages.2.1⟩

/-- III.13. Jeremiah’s man encompassed in the womb is interpreted of completeness in flesh, soul, wisdom and grace. Human bodily development remains temporal. SCTA pl-l3d13c1-d1e117, pl-l3d13c1-d1e126, pl-l3d13c1-d1e148. -/
theorem the_man_encompassed_in_the_womb_can_be_complete_in_humanity_and_wisdom_before_adult_bodily_development {Time : Type}
    (beginning later : Time)
    (united visible rationalSoul flesh fullWisdom fullGrace bodilyMaturity : Time → Prop)
    (before : Time → Time → Prop)
    (first : united beginning)
    (small : ¬ visible beginning)
    (developed : visible later)
    (sequence : before beginning later)
    (humanity : rationalSoul beginning ∧ flesh beginning)
    (gift : fullWisdom beginning ∧ fullGrace beginning)
    (bodily : ∀ t, bodilyMaturity t → visible t) :
    (rationalSoul beginning ∧ flesh beginning ∧ fullWisdom beginning ∧ fullGrace beginning) ∧ (¬ bodilyMaturity beginning ∧ before beginning later ∧ visible later) ∧ ¬ (∀ t, united t → visible t) := by
  have stages := later_visibility_of_members_does_not_postpone_their_assumption beginning later united visible before first small developed sequence
  exact ⟨⟨humanity.1, humanity.2, gift⟩, ⟨fun mature => small (bodily beginning mature), stages.1⟩, stages.2⟩

/-- III.13. Bede distinguishes increase in age, public manifestation and what the hearers gain. The increasing disclosure can move hearers to praise while the wisdom shown belonged to Christ from conception. SCTA pl-l3d13c1-d1e154, pl-l3d13c1-d1e163, pl-l3d13c1-d1e166. -/
theorem the_later_disclosure_of_wisdom_can_enrich_the_hearers_and_move_them_to_praise_without_first_enriching_the_teacher {Gift Time : Type}
    (wisdom : Gift)
    (early later : Time)
    (presentAtConception shownLater firstAcquiredLater : Gift → Prop)
    (disclosedToHearers gainByHearing movedToPraise : Time → Prop)
    (fullness : presentAtConception wisdom)
    (appearance : shownLater wisdom)
    (newness : ∀ g, firstAcquiredLater g → ¬ presentAtConception g)
    (reserve : ¬ disclosedToHearers early)
    (publicly : disclosedToHearers later)
    (fruit : ∀ t, disclosedToHearers t → gainByHearing t)
    (worship : ∀ t, gainByHearing t → movedToPraise t) :
    (shownLater wisdom ∧ ¬ firstAcquiredLater wisdom) ∧ (¬ disclosedToHearers early ∧ disclosedToHearers later) ∧ (gainByHearing later ∧ movedToPraise later) := by
  have teacher := later_manifestation_need_not_be_new_acquisition wisdom presentAtConception shownLater firstAcquiredLater fullness appearance newness
  have hearers := fruit later publicly
  exact ⟨teacher, ⟨reserve, publicly⟩, hearers, worship later hearers⟩

/-- III.13. Isaiah’s reference to a child calling his parents supplies an appearance to be interpreted. Lombard applies his earlier affirmation of fullness to recognition, while preserving the publicly visible conduct of infancy. SCTA pl-l3d13c1-d1e187, pl-l3d13c1-d1e206, pl-l3d13c1-d1e230, pl-l3d13c1-d1e239. -/
theorem the_infants_failure_to_call_his_parents_does_not_settle_whether_he_recognizes_them {Person : Type}
    (father mother : Person)
    (includedInInfantKnowledge recognizes calls : Person → Prop)
    (paternal : includedInInfantKnowledge father)
    (maternal : includedInInfantKnowledge mother)
    (fullness : ∀ p, includedInInfantKnowledge p → recognizes p)
    (beforeSpeech : ¬ calls father ∧ ¬ calls mother) :
    (recognizes father ∧ ¬ calls father) ∧ (recognizes mother ∧ ¬ calls mother) ∧ ¬ (∀ p, ¬ calls p → ¬ recognizes p) := by
  have f := fullness father paternal
  have m := fullness mother maternal
  exact ⟨⟨f, beforeSpeech.1⟩, ⟨m, beforeSpeech.2⟩, fun alleged => alleged father beforeSpeech.1 f⟩

/-- III.13. Ambrose infers an assumed human intelligence from growth under the human description. Distinct faculties or sources of knowledge in one Christ do not entail two knowing persons. SCTA pl-l3d13c1-d1e187, pl-l3d13c1-d1e191, pl-l3d13c1-d1e206, pl-l3d13c1-d1e224. -/
theorem the_attribution_of_a_human_intellect_in_ambroses_argument_does_not_multiply_the_person_who_knows {Intellect Person : Type}
    (growing human divine : Intellect)
    (christ : Person)
    (changes assumed : Intellect → Prop)
    (knower : Intellect → Person)
    (alternatives : growing = human ∨ growing = divine)
    (difference : changes growing)
    (immutability : ¬ changes divine)
    (inChrist : assumed growing)
    (humanBearer : knower human = christ)
    (divineBearer : knower divine = christ) :
    (assumed human ∧ human ≠ divine) ∧ knower human = knower divine ∧ ¬ (∀ i j, i ≠ j → knower i ≠ knower j) := by
  have faculty := the_inference_from_growth_to_a_human_intellect_requires_excluding_the_divine_intellect_from_change growing human divine changes assumed alternatives difference immutability inChrist
  have distinct : human ≠ divine := fun h => faculty.2.2 (faculty.1.trans h)
  have same := humanBearer.trans divineBearer.symm
  exact ⟨⟨faculty.2.1, distinct⟩, same, fun count => count human divine distinct same⟩

end Lombard
