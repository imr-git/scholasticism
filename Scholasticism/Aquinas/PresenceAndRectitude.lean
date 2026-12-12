import Scholasticism.Aquinas.DelightAndItsObject
import Scholasticism.Aquinas.TheObjectOfVision

namespace Aquinas.PresenceAndRectitude

/-- I-II.4.3 arg. 1 and ad 1. The First Part excludes exhaustive
    comprehension. Holding something present has a different criterion. -/
theorem holding_the_divine_good_present_can_coexist_with_a_finite_light_of_vision {P : Type}
    (p : P) (created exhaustive unlimited present holds : P → Prop)
    (finiteLight : ∀ x, created x → ¬ unlimited x) (adequacy : ∀ x, exhaustive x → unlimited x)
    (creature : created p) (attained : present p) (possession : ∀ x, present x → holds x) :
    holds p ∧ ¬ exhaustive p ∧ ¬ (∀ x, holds x → exhaustive x) := by
  have bounded := Aquinas.Prima.vision_falls_short_of_comprehension P created exhaustive unlimited
    finiteLight adequacy p creature
  have held := possession _ attained
  exact ⟨held, bounded, fun universal => bounded (universal _ held)⟩

/-- I-II.4.3 arg. 2, arg. 3 and ad 3. Two powers with distinct
    operations can suffice even when one operative subject also stands
    in a relation of possession to the object it sees. -/
theorem two_operations_leave_room_for_a_relation_to_the_good_already_present :
    ∃ (hasPower : Bool → Prop) (actOf : Bool → Bool) (attains : Bool → Unit → Prop),
      (∀ x, hasPower x) ∧ actOf true ≠ actOf false ∧
      (∀ a, a = actOf true ∨ a = actOf false) ∧ attains (actOf true) () := by
  refine ⟨fun _ => True, id, fun a _ => a = true, ?_, by decide, ?_, rfl⟩
  · intro _; trivial
  · intro a; cases a <;> simp

/-- I-II.4.3 s.c. The two Pauline passages contribute different
    identifications to the race image. The crown is the terminus. -/
theorem the_prize_of_the_completed_spiritual_race_supplies_the_relevant_sense_of_grasping
    {P G : Type} (p : P) (crown : G) (finishes happy : P → Prop) (reserved paid grasps : P → G → Prop)
    (paul : finishes p) (crowned : ∀ x, finishes x → reserved x crown)
    (terminus : ∀ x, paid x crown → happy x)
    (raceAim : ∀ x, paid x crown → grasps x crown) :
    reserved p crown ∧ (paid p crown → happy p ∧ grasps p crown) :=
  ⟨crowned _ paul, fun prize => ⟨terminus _ prize, raceAim _ prize⟩⟩

/-- I-II.4.3 co. Of the three relations to the beloved end in this
    division, possession and impossibility each exclude its pursuit.
    An absent, attainable but not immediately available end remains. -/
theorem pursuit_of_the_loved_last_end_selects_the_relation_of_hope {S : Type}
    (s : S) (present impossible hopeful seeks : S → Prop)
    (division : ∀ t, present t ∨ impossible t ∨ hopeful t)
    (possessed : ∀ t, present t → ¬ seeks t)
    (unattainable : ∀ t, impossible t → ¬ seeks t) (pursuit : seeks s) :
    hopeful s ∧ ¬ present s ∧ ¬ impossible s := by
  have absent := fun h => possessed _ h pursuit
  have possible := fun h => unattainable _ h pursuit
  exact ⟨(division s).resolve_left absent |>.resolve_left possible, absent, possible⟩

/-- I-II.4.3 co. The same person may pass from hope for an absent good
    to possession. The three terms of beatitude belong to the later state. -/
theorem the_three_aspects_of_beatitude_complete_distinct_relations_to_the_end {S : Type}
    (before after : S) (hopes happy knowledge present loved vision holds rejoices : S → Prop)
    (expectation : hopes before) (absence : ∀ t, hopes t → ¬ present t) (blessed : happy after)
    (completion : ∀ t, happy t → knowledge t ∧ present t ∧ loved t)
    (sight : ∀ t, knowledge t → vision t) (grasp : ∀ t, present t → holds t)
    (rest : ∀ t, present t → loved t → rejoices t) :
    before ≠ after ∧ ¬ hopes after ∧ vision after ∧ holds after ∧ rejoices after := by
  have here := (completion _ blessed).2.1
  have distinct : before ≠ after := fun e => absence before expectation (e ▸ here)
  exact ⟨distinct, fun hope => absence _ hope here,
    Aquinas.MoralConditions.vision_comprehension_fruition happy knowledge present loved vision holds rejoices
      after completion sight grasp rest blessed⟩

/-- I-II.4.3 ad 2. One will loves the object while it is absent and
    rejoices in it as present. Its power is the same across both cases. -/
theorem a_single_appetite_can_love_and_hope_then_possess_and_rejoice_in_the_same_good {S G : Type}
    (start finish : S) (g : G) (loves hopes sees present joys : S → G → Prop)
    (initial : loves start g ∧ hopes start g) (later : loves finish g ∧ sees finish g)
    (absence : ∀ t a, hopes t a → ¬ present t a) (sight : ∀ t a, sees t a → present t a)
    (repose : ∀ t a, loves t a → present t a → joys t a) (object : ∀ t a, joys t a → present t a) :
    loves start g ∧ ¬ joys start g ∧ present finish g ∧ joys finish g := by
  obtain ⟨held, joy, without⟩ := Aquinas.DelightAndItsObject.charity_rejoices_in_the_same_beloved_good_that_vision_makes_present
    finish g loves sees present joys later.1 later.2 sight repose object
  exact ⟨initial.1, without _ _ (absence _ _ initial.2), held, joy⟩

/-- I-II.4.4 arg. 1 and ad 1. Augustine's retraction gives a real
    counterexample to the broad claim about knowing any truth. Its
    object can differ from the object which is goodness by essence. -/
theorem knowledge_of_an_ordinary_truth_by_an_impure_knower_does_not_supply_a_vision_of_goodness
    {P G : Type} (p : P) (truth god : G) (knows : P → G → Prop) (upright : P → Prop)
    (ordinary : knows p truth) (impure : ¬ upright p) (special : ∀ x, knows x god → upright x) :
    truth ≠ god ∧ ¬ knows p god ∧ ¬ (∀ x y, knows x y → upright x) := by
  have unseen := fun h => impure (special _ h)
  exact ⟨fun e => unseen (e ▸ ordinary), unseen, fun all => impure (all _ _ ordinary)⟩

/-- I-II.4.4 arg. 2 and ad 2. Initial understanding, a right volition,
    and final vision are three distinct places in one strict order. -/
theorem every_volition_can_have_prior_understanding_while_a_volition_precedes_final_vision :
    ∃ (intellectual voluntary : Nat → Prop),
      intellectual 0 ∧ voluntary 1 ∧ intellectual 2 ∧
      (∀ a, voluntary a → ∃ i, intellectual i ∧ i < a) ∧
      ¬ (∀ i w, intellectual i → voluntary w → i < w) := by
  refine ⟨fun n => n = 0 ∨ n = 2, fun n => n = 1, Or.inl rfl, rfl, Or.inr rfl, ?_, ?_⟩
  · intro a h; change a = 1 at h; subst a; exact ⟨0, Or.inl rfl, by decide⟩
  · intro all
    have h : 2 < 1 := all 2 1 (Or.inr rfl) rfl
    exact (by decide : ¬ 2 < 1) h

/-- I-II.4.4 arg. 3 and ad 3. The arrival in port discharges the need
    for transport. A persisting due order falsifies the proposed
    universal rule about every feature directed to the end. -/
theorem arrival_can_discharge_an_instrument_of_motion_while_due_order_persists {M : Type}
    (vessel order : M) (toEnd neededAtEnd : M → Prop)
    (means : toEnd vessel) (discharged : ¬ neededAtEnd vessel)
    (ordered : toEnd order) (permanent : neededAtEnd order) :
    vessel ≠ order ∧ (∃ m, toEnd m ∧ ¬ neededAtEnd m) ∧ ¬ (∀ m, toEnd m → ¬ neededAtEnd m) :=
  ⟨fun e => discharged (e ▸ permanent), ⟨vessel, means, discharged⟩, fun all => all _ ordered permanent⟩

/-- I-II.4.4 s.c. Matthew's promise runs from purity to vision;
    Hebrews supplies a necessity of holiness for vision. The bridge
    from holiness to rectitude is an explicit interpretive premise. -/
theorem the_promise_to_the_pure_and_the_requirement_of_holiness_have_distinct_directions
    {P : Type} (pure holy sees upright : P → Prop)
    (matthew : ∀ x, pure x → sees x) (hebrews : ∀ x, ¬ holy x → ¬ sees x)
    (interpretation : ∀ x, holy x → upright x) :
    (∀ x, pure x → sees x ∧ upright x) ∧ (∀ x, sees x → upright x) := by
  have necessary : ∀ x, sees x → upright x := by
    intro x vision
    apply interpretation x
    exact Classical.byContradiction (fun absent => hebrews x absent vision)
  exact ⟨fun x h => ⟨matthew _ h, necessary _ (matthew _ h)⟩, necessary⟩

/-- I-II.4.4 co. The initial disposition and the will's settled order
    after attainment follow from different premises. -/
theorem rectitude_preparing_for_attainment_and_rectitude_in_vision_require_two_arguments {S G : Type}
    (earlier later : S) (attains : S → S → Prop) (disposed happy sees upright : S → Prop)
    (loves ordered : S → G → Prop) (arrival : attains earlier later)
    (matterAndForm : ∀ s t, attains s t → disposed s) (disposition : ∀ s, disposed s → upright s)
    (blessed : happy later) (vision : ∀ s, happy s → sees s)
    (goodness : ∀ s g, sees s → loves s g → ordered s g)
    (rectitude : ∀ s, (∀ g, loves s g → ordered s g) → upright s) :
    upright earlier ∧ upright later ∧ (∀ g, loves later g → ordered later g) :=
  ⟨disposition _ (matterAndForm _ _ arrival),
    Aquinas.MoralConditions.vision_orders_the_will happy sees upright loves ordered later vision goodness rectitude blessed,
    fun g love => goodness _ g (vision _ blessed) love⟩

/-- I-II.4.3 arg. 3 and ad 3. The truth seen and the good enjoyed
    can be one thing. Its presence accounts for holding it. -/
theorem holding_what_is_seen_needs_no_object_besides_the_good_seen_and_enjoyed {P G : Type}
    (p : P) (g : G) (sees enjoys present holds : P → G → Prop)
    (sight : sees p g) (delight : enjoys p g) (given : ∀ x y, sees x y → present x y)
    (possession : ∀ x y, present x y → holds x y) :
    ∃ y, sees p y ∧ enjoys p y ∧ holds p y :=
  ⟨g, sight, delight, possession _ _ (given _ _ sight)⟩

/-- I-II.4.4 s.c. A promise given to the pure does not on its own
    assert the converse. This is a model of the isolated implication. -/
theorem a_promise_of_vision_to_the_pure_by_itself_leaves_its_converse_open :
    ∃ (pure sees : Bool → Prop), (∀ x, pure x → sees x) ∧ pure true ∧ sees false ∧ ¬ pure false := by
  exact ⟨fun x => x = true, fun _ => True, fun _ _ => True.intro, rfl, True.intro, by decide⟩

end Aquinas.PresenceAndRectitude
