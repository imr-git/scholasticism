import Scholasticism.Aquinas.ParticipationAndAttainment

namespace Aquinas.BoethiusOnSharingHappinessAndAugustineOnEnjoyment

/-- I–II.3.1 arg. 1–2. In Consolation III prose 10.18–20 the step from diversity to lack needs a respect in which at least one of the two goods falls short. -/
theorem two_complete_goods_are_one_if_distinct_goods_differ_in_a_perfection
    {G K : Type} (one other : G) (has : G → K → Prop)
    (first : ∀ k, has one k) (second : ∀ k, has other k)
    (difference : one ≠ other →
      ∃ k, (has one k ∧ ¬ has other k) ∨ (has other k ∧ ¬ has one k)) :
    one = other := by
  apply Classical.byContradiction
  intro different
  obtain ⟨k, gap | gap⟩ := difference different
  · exact gap.2 (second k)
  · exact gap.2 (first k)

/-- I–II.3.1 arg. 2. Without the difference-in-perfection principle, a model with two subjects realizing every perfection refutes uniqueness from the coverage of perfections alone. -/
theorem distinct_subjects_can_agree_in_every_registered_good_making_perfection
    : ∃ (has : Bool → Unit → Prop) (x y : Bool),
      x ≠ y ∧ (∀ k, has x k) ∧ (∀ k, has y k) :=
  ⟨fun _ _ => True, true, false, by decide, fun _ => trivial, fun _ => trivial⟩

/-- I–II.3.1 ad 1. Boethius names as a geometrical corollary one divine nature and many possible participations. Build a model of the distinct received gifts and the unique underived source. -/
theorem a_single_underived_good_admits_distinct_recipients_of_its_beatitude
    : ∃ (essential created : Nat → Prop) (shares : Nat → Nat → Prop),
      (∀ g, essential g ↔ g = 0) ∧
      (∀ n, shares (n+1) 0 ∧ created (n+1) ∧ ¬ essential (n+1)) ∧
      (∀ n m, n ≠ m → n+1 ≠ m+1) := by
  let essential : Nat → Prop := fun x => x = 0
  let created : Nat → Prop := fun x => x ≠ 0
  let shares : Nat → Nat → Prop := fun x y => x ≠ 0 ∧ y = 0
  refine ⟨essential, created, shares, fun _ => Iff.rfl, ?_, ?_⟩
  · intro n
    have received : shares (n+1) 0 := ⟨Nat.succ_ne_zero _, rfl⟩
    obtain ⟨made, derived, _⟩ :=
      Aquinas.ParticipationAndAttainment.essential_beatitude_and_its_received_participation_have_distinct_bearers
        0 (n+1) essential created shares rfl received (fun _ _ h => h.1)
        (fun _ h made => made h)
    exact ⟨received, made, derived⟩
  · intro n m different equal
    exact different (Nat.succ.inj equal)

/-- I–II.3.1 s.c. Augustine I.3 distinguishes enjoying what makes us blessed from using things that help us reach it. Enabling an attainment does not suffice for being the object enjoyed. -/
theorem a_good_that_helps_toward_happiness_need_not_itself_be_an_object_of_final_enjoyment
    {G : Type} (aid endGood : G) (toEnjoy helps makesBlessed : G → Prop)
    (enjoy : toEnjoy endGood) (source : ∀ g, toEnjoy g → makesBlessed g)
    (onWay : helps aid) (useAlone : ¬ toEnjoy aid) :
    makesBlessed endGood ∧ aid ≠ endGood ∧ ¬ (∀ g, helps g → toEnjoy g) :=
  ⟨source _ enjoy, fun eq => useAlone (eq ▸ enjoy), fun broad => useAlone (broad _ onWay)⟩

end Aquinas.BoethiusOnSharingHappinessAndAugustineOnEnjoyment
