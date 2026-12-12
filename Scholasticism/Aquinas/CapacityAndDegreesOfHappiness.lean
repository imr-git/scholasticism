import Scholasticism.Aquinas.MoralAcquisition
import Scholasticism.Aquinas.ReflectiveKnowledge
import Scholasticism.Aquinas.AngelicKnowledge
import Scholasticism.Aquinas.Vision

namespace Aquinas.CapacityAndDegreesOfHappiness

/-- I-II.5.1 arg. 1 and ad 1. Sense cannot reach a universal. The same
    truth can be reached immediately by an angel and after inquiry by a human. -/
theorem one_universal_can_be_reached_by_inquiry_and_by_immediate_insight
    {T : Type} (truth : T) (universal sensed follows seenInPrinciple needsInquiry : T → Prop)
    (humanAt : Nat → T → Prop) (u : universal truth) (limit : ∀ t, universal t → ¬ sensed t)
    (deducible : follows truth) (angel : ∀ t, follows t → seenInPrinciple t)
    (immediate : ∀ t, seenInPrinciple t → ¬ needsInquiry t)
    (initial : ¬ humanAt 0 truth) (reached : ∃ n, humanAt n truth) :
    ¬ sensed truth ∧ seenInPrinciple truth ∧ ¬ needsInquiry truth ∧
      ∃ n, 0 < n ∧ humanAt n truth := by
  have direct := Aquinas.Prima.principles_contain_conclusions_without_acquisition_by_discourse
    T follows seenInPrinciple needsInquiry angel immediate truth deducible
  obtain ⟨n, h⟩ := reached
  exact ⟨limit _ u, angel _ deducible, direct, n,
    Nat.pos_of_ne_zero (fun e => initial (e ▸ h)), h⟩

/-- I-II.5.1 arg. 2 and ad 2. A present condition on intellection cannot
    be generalized across the change of state considered in I.89.1. -/
theorem a_separated_knower_refutes_a_permanent_requirement_for_bodily_images {S : Type}
    (s : S) (separated receives understands usesOrgan usesImage : S → Prop)
    (state : separated s) (communication : ∀ x, separated x → receives x)
    (intellect : ∀ x, receives x → understands x) (apart : ∀ x, separated x → ¬ usesOrgan x)
    (bodily : ∀ x, usesImage x → usesOrgan x) :
    understands s ∧ ¬ usesImage s ∧ ¬ (∀ x, understands x → usesImage x) := by
  obtain ⟨knows, without⟩ := Aquinas.Prima.separation_allows_understanding_without_the_bodily_image
    S s separated receives understands usesOrgan state communication intellect apart
  have noImage := fun h => without (bodily s h)
  exact ⟨knows, noImage, fun rule => noImage (rule s knows)⟩

/-- I-II.5.1 arg. 3 and ad 3. The rank of a knower and the rank of
    the object of an intellectual operation are independent comparisons. -/
theorem an_intellect_can_reach_above_an_angel_without_acquiring_angelic_rank
    {E : Type} (human angel god : E) (rank : E → Nat) (knows attains : E → E → Prop)
    (fulfilled : E → Prop) (below : rank human < rank angel) (above : rank angel < rank god)
    (knowledge : knows human god) (perfected : ∀ x, attains x god → fulfilled x) :
    (∃ g, knows human g ∧ rank angel < rank g) ∧ ¬ (rank angel < rank human) ∧
      (attains human god → fulfilled human) :=
  ⟨⟨god, knowledge, above⟩, Nat.lt_asymm below, perfected human⟩

/-- I-II.5.1 s.c. Psalm 93:12 supplies a human subject if someone
    receives the Lord's instruction. The two claims are displayed separately. -/
theorem the_psalmist_supplies_a_human_witness_under_the_instruction_premise {P : Type}
    (human taught blessed capable : P → Prop) (disciple : ∃ x, human x ∧ taught x)
    (psalm : ∀ x, human x → taught x → blessed x) (actual : ∀ x, blessed x → capable x) :
    (∃ x, human x ∧ blessed x ∧ capable x) ∧ ¬ (∀ x, human x → ¬ capable x) := by
  obtain ⟨x, h, t⟩ := disciple
  have b := psalm x h t
  exact ⟨⟨x, h, b, actual x b⟩, fun no => no x h (actual x b)⟩

/-- I-II.5.1 co. Both arguments yield possibility. In the second one
    vision is realized in an accessible state; this supplies a witness. -/
theorem intellectual_appetite_and_possible_vision_give_two_arguments_for_attainability
    {P G W : Type} (p : P) (g : G) (grasps desires capacity : P → G → Prop)
    (openTo sees happy : P → W → Prop)
    (thought : grasps p g) (love : desires p g)
    (reach : ∀ x a, grasps x a → desires x a → capacity x a)
    (fulfilment : ∀ x, capacity x g → ∃ w, openTo x w ∧ happy x w)
    (vision : ∃ w, openTo p w ∧ sees p w) (endOfVision : ∀ x w, sees x w → happy x w) :
    (∃ w, openTo p w ∧ happy p w) ∧ ∃ w, openTo p w ∧ sees p w ∧ happy p w := by
  have first := Aquinas.MoralAcquisition.capacity_for_happiness grasps desires capacity
    (fun x => ∃ w, openTo x w ∧ happy x w) p g thought love reach fulfilment
  obtain ⟨w, possible, sight⟩ := vision
  exact ⟨first, w, possible, sight, endOfVision p w sight⟩

/-- I-II.5.2 arg. 1, s.c., ad 1. The coin and the dwellings refer
    respectively to a common reward and to degrees of participation. -/
theorem an_equal_wage_and_distinct_dwellings_can_describe_the_same_two_recipients
    {P G D : Type} (a b : P) (wage : P → G) (dwelling : P → D) (merit degree : P → Nat)
    (coin : G) (given : ∀ x, wage x = coin) (signified : D → Nat)
    (readings : signified (dwelling a) < signified (dwelling b))
    (augustine : ∀ x, merit x = signified (dwelling x))
    (reward : ∀ x y, merit x < merit y → degree x < degree y) :
    wage a = wage b ∧ dwelling a ≠ dwelling b ∧ degree a < degree b := by
  have grades : merit a < merit b := by rw [augustine a, augustine b]; exact readings
  exact ⟨(given a).trans (given b).symm,
    fun h => (Nat.ne_of_lt readings) (congrArg signified h), reward a b grades⟩

/-- I-II.5.2 arg. 2, co., ad 2. Improving the recipient's enjoyment
    does not order the object above itself. -/
theorem better_disposition_can_raise_fruition_while_the_supreme_object_remains_equal {P G : Type}
    (a b : P) (god : G) (object : P → G) (better enjoysMore happier : P → P → Prop)
    (above : G → G → Prop) (single : ∀ x, object x = god)
    (disposition : better a b) (gift : ∀ x y, better x y → enjoysMore x y)
    (measure : ∀ x y, enjoysMore x y → happier x y) (supreme : ∀ g, ¬ above g god) :
    object a = object b ∧ happier a b ∧ ¬ above (object a) (object b) := by
  obtain ⟨same, more⟩ := Aquinas.MoralAcquisition.one_object_unequal_fruition
    object better enjoysMore happier god a b single disposition gift measure
  exact ⟨same, more, single b ▸ supreme (object a)⟩

/-- I-II.5.2 arg. 3 and ad 3. In a two-person model every desired
    good is possessed, although enjoyment of the sole good differs. -/
theorem satiety_of_each_desire_does_not_force_equality_of_participation :
    ∃ (wants hasGood : Bool → Unit → Prop) (degree : Bool → Nat),
      (∀ p, wants p ()) ∧ (∀ p g, wants p g → hasGood p g) ∧ degree false < degree true := by
  exact ⟨fun _ _ => True, fun _ _ => True, fun p => if p then 2 else 1,
    fun _ => trivial, fun _ _ _ => trivial, by decide⟩

/-- I-II.5.2 ad 3. Augustine's judgment in Confessions V.4.7 fixes
    the source of blessedness as knowledge of God. Additional knowledge
    alone supplies no increment when the participation in God is held fixed. -/
theorem adding_knowledge_of_created_things_at_fixed_fruition_preserves_the_degree {P : Type}
    (a b : P) (divineFruition otherKnowledge degree : P → Nat)
    (same : divineFruition a = divineFruition b) (extra : otherKnowledge a < otherKnowledge b)
    (criterion : ∀ x y, divineFruition x = divineFruition y → degree x = degree y) :
    degree a = degree b ∧ ¬ (∀ x y, otherKnowledge x < otherKnowledge y → degree x < degree y) := by
  have equal := criterion a b same
  exact ⟨equal, fun all => (Nat.ne_of_lt (all a b extra)) equal⟩

/-- I-II.5.1 co., second route. Apply I.12.1 to the human observer
    and carry the very same possible act of vision into the conclusion. -/
theorem the_first_parts_argument_for_vision_supplies_a_possible_human_fulfilment
    {P W : Type} (human wonders desiresCause : P → Prop) (possible sees fulfilled : P → W → Prop)
    (observer : ∃ p, human p ∧ wonders p) (inquiry : ∀ p, wonders p → desiresCause p)
    (attainable : ∀ p, human p → desiresCause p → ∃ w, possible p w ∧ sees p w)
    (visionIsEnd : ∀ p w, sees p w → fulfilled p w) :
    ∃ p w, human p ∧ possible p w ∧ sees p w ∧ fulfilled p w := by
  obtain ⟨p, h, w, openState, sight⟩ := Aquinas.Prima.desire_to_know_the_first_cause P
    human wonders desiresCause (fun p => ∃ w, possible p w ∧ sees p w) observer inquiry attainable
  exact ⟨p, w, h, openState, sight, visionIsEnd p w sight⟩

end Aquinas.CapacityAndDegreesOfHappiness
