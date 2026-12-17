import Scholasticism.Aquinas.MoralGifts
import Scholasticism.Aquinas.ExteriorSourcesOfVolition

namespace Aquinas.TheTeacherTheSevenChildrenAndTheSourceOfWisdom

/-- I-II.68.1. Origin and function can coincide. A single instance of overlap and a single exception to the proposed identity carry different information. -/
theorem the_origin_of_an_infused_virtue_and_the_listing_of_fear_answer_different_questions
    {H : Type} (given goodAction namedGift listedVirtue : H → Prop) (infused fear : H)
    (infusion : given infused) (virtue : goodAction infused)
    (listed : namedGift fear) (outside : ¬ listedVirtue fear) :
    (∃ h, given h ∧ goodAction h) ∧ ¬ (∀ h, namedGift h ↔ listedVirtue h) :=
  ⟨⟨infused, infusion, virtue⟩, fun same => outside ((same fear).mp listed)⟩

/-- I-II.68.1. The same vice is opposed to right reason and to divine instinct. Identity of rules does not follow from sharing that opponent. -/
theorem a_shared_opponent_can_violate_two_rules_by_distinct_respects
    {A : Type} (vice : A) :
    ∃ (forbids : Bool → A → Prop) (rational inspired : Bool),
      rational ≠ inspired ∧ forbids rational vice ∧ forbids inspired vice :=
  ⟨fun _ x => x = vice, false, true, Bool.noConfusion, rfl, rfl⟩

/-- I-II.68.1. One intellectual virtue and one appetitive gift refute both directions of the proposed division by faculty. -/
theorem the_two_crossed_examples_defeat_a_partition_by_intellect_and_appetite
    {H : Type} (virtue gift inReason inAppetite : H → Prop) (faith piety : H)
    (f : virtue faith ∧ inReason faith) (p : gift piety ∧ inAppetite piety)
    (separate : ∀ h, inReason h → ¬ inAppetite h) :
    ¬ (∀ h, virtue h → inAppetite h) ∧ ¬ (∀ h, gift h → inReason h) :=
  ⟨fun all => separate faith f.2 (all faith f.1), fun all => separate piety (all piety p.1) p.2⟩

/-- I-II.68.1. Charity is a virtue which resists temptation and conformed Christ's disciples to him. Neither activity supplies an exclusive mark of the gifts. -/
theorem charity_blocks_both_exclusive_tests_by_resistance_and_by_likeness_to_christ
    {H : Type} (virtue resists conforms : H → Prop) (charity : H)
    (love : virtue charity) (steadfast : resists charity) (imitates : conforms charity) :
    ¬ (∀ h, virtue h → ¬ resists h) ∧ ¬ (∀ h, virtue h → ¬ conforms h) :=
  ⟨fun rule => rule charity love steadfast, fun rule => rule charity love imitates⟩

/-- I-II.68.1. Rational judgment and divine inspiration distinguish the relevant habits under Aquinas's premise that each is specified by its directing principle. -/
theorem wisdom_can_share_a_name_while_its_determining_principles_differ
    {H P N : Type} (mover : H → P) (name : H → N) (gift virtue : H) (spirit reason : P)
    (inspiration : mover gift = spirit) (judgment : mover virtue = reason)
    (distinct : spirit ≠ reason) (sameName : name gift = name virtue) :
    gift ≠ virtue ∧ ¬ (∀ x y, name x = name y → x = y) := by
  have diff := MoralGifts.distinct_movers_explain_the_distinction_of_gifts
    mover gift virtue spirit reason inspiration judgment distinct
  exact ⟨diff, fun rule => diff (rule gift virtue sameName)⟩

/-- I-II.68.1. The learner example requires degrees of preparedness. An agent meeting the lower threshold may fall short of a higher one despite being a learner under either teacher. -/
theorem the_teachers_more_demanding_lesson_excludes_an_insufficient_degree_of_readiness
    (lower higher : Nat) (ascent : lower < higher) :
    ∃ preparation : Nat, lower ≤ preparation ∧ ¬ higher ≤ preparation :=
  ⟨lower, Nat.le_refl _, Nat.not_le_of_lt ascent⟩

/-- I-II.68.1. A countermodel isolates a premise in the inference from two movers to two habits. One disposition may fit both under a general relation of suitability. -/
theorem suitability_to_two_movers_can_coincide_without_a_unique_specifying_principle :
    ∃ (fits : Unit → Bool → Prop) (h : Unit),
      fits h false ∧ fits h true ∧ (false : Bool) ≠ true :=
  ⟨fun _ _ => True, (), trivial, trivial, Bool.noConfusion⟩

/-- I-II.68.1. The lists have unequal lengths under Gregory's interpretation. These cardinalities alone do not supply the interpretation or establish disjointness of their contents. -/
theorem the_three_symbolic_lists_are_distinct_on_the_given_readings
    {A : Type} (gifts theological cardinal : List A)
    (seven : gifts.length = 7) (three : theological.length = 3) (four : cardinal.length = 4) :
    gifts ≠ theological ∧ gifts ≠ cardinal := by
  constructor
  · intro same
    have impossible := seven.symm.trans ((congrArg List.length same).trans three)
    exact (by decide : (7 : Nat) ≠ 3) impossible
  · intro same
    have impossible := seven.symm.trans ((congrArg List.length same).trans four)
    exact (by decide : (7 : Nat) ≠ 4) impossible

/-- I-II.68.1 co. An act performed through a person's reason may have an
exterior first cause. Being given by God therefore does not identify a
disposition exclusively as one governed directly by inspiration. -/
theorem a_rationally_directed_act_can_share_the_exterior_origin_appealed_to_for_gifts
    {A : Type} (act : A) (prior : A → A → Prop) (selfMoved fromWithout rational : A → Prop)
    (first : ∀ a, ¬ prior a act) (mediation : ∀ a, selfMoved a → ∃ b, prior b a)
    (alternatives : selfMoved act ∨ fromWithout act) (interior : rational act) :
    (∃ a, rational a ∧ fromWithout a) ∧ ¬ (∀ a, rational a → ¬ fromWithout a) := by
  obtain ⟨origin, reason, compatible⟩ :=
    ExteriorSourcesOfVolition.an_intrinsic_proximate_source_can_act_under_an_exterior_first_mover
      act prior selfMoved fromWithout rational first mediation alternatives interior
  exact ⟨⟨act, reason, origin⟩, compatible⟩

/-- I-II.68.1 arg. 3 and ad 3. The common account of a good disposition
received from another has to be further determined to distinguish the rule
of reason from promptness to follow divine movement. -/
theorem two_restricted_definitions_can_both_satisfy_the_common_account
    {H : Type} (good given ruled responsive : H → Prop) (v g : H)
    (virtue : good v ∧ given v ∧ ruled v) (gift : good g ∧ given g ∧ responsive g)
    (different : ¬ ruled g) :
    ((good v ∧ given v) ∧ (good g ∧ given g)) ∧
      (v ≠ g ∧ ¬ (∀ h, good h ∧ given h → ruled h)) :=
  ⟨⟨⟨virtue.1, virtue.2.1⟩, gift.1, gift.2.1⟩,
    fun eq => different (eq ▸ virtue.2.2), fun all => different (all g ⟨gift.1, gift.2.1⟩)⟩

end Aquinas.TheTeacherTheSevenChildrenAndTheSourceOfWisdom
