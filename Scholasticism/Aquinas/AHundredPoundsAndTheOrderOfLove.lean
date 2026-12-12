import Scholasticism.Aquinas.MoralVirtue
import Scholasticism.Aquinas.MoralMerit
import Scholasticism.Lombard.EndsOfLoveArguments

namespace Aquinas.AHundredPoundsAndTheOrderOfLove

/-- A natural active power is fixed through its own principle. For rational powers,
the range of opposed exercises excludes this first way of being determined. -/
theorem opposed_exercises_exclude_natural_fixity_from_the_perfection_of_a_rational_power
    {H P A : Type} (virtue habitual : H → Prop) (rational fixed : P → Prop)
    (perfects : H → P → Prop) (possible : P → A → Prop) (v : H) (hv : virtue v)
    (faculty : ∀ x, virtue x → ∃ p, rational p ∧ perfects x p)
    (alternatives : ∀ p, rational p → ∃ a b, possible p a ∧ possible p b ∧ a ≠ b)
    (unique : ∀ p, fixed p → ∀ a b, possible p a → possible p b → a = b)
    (ways : ∀ x p, perfects x p → fixed p ∨ habitual x) : habitual v := by
  apply MoralVirtue.human_virtue_perfects_rational_power_by_habit virtue perfects rational habitual v hv faculty
  intro x p hr hp
  obtain ⟨a,b,ha,hb,distinct⟩ := alternatives p hr
  exact (ways x p hp).elim (fun fix => (distinct (unique p fix a b ha hb)).elim) id

/-- The greatest lift is unique. Being able to carry a lesser weight cannot
characterize the maximum, even given downward closure of the feasible loads. -/
theorem a_hundred_pounds_identifies_the_extreme_where_sixty_fits_two_different_capacities :
    (∀ n : Nat, (n ≤ 100 ∧ (∀ k, k ≤ 100 → k ≤ n)) ↔ n = 100) ∧
    ((60 : Nat) ≤ 60 ∧ (60 : Nat) ≤ 100 ∧ ¬ (100 : Nat) ≤ 60) := by
  constructor
  · intro n
    constructor
    · intro h
      exact Nat.le_antisymm h.1 (h.2 100 (Nat.le_refl _))
    · rintro rfl
      exact ⟨Nat.le_refl _,fun _ h => h⟩
  · decide

/-- One object of faith and a continuing disposition are compatible with
different acts of assent and a time at which no such act occurs. -/
theorem two_acts_of_assent_can_concern_one_article_with_the_habit_retained_between_them :
    let hasFaith := fun _ : Nat => True
    let assents := fun t : Nat => t = 0 ∨ t = 2
    let content := fun _ : Nat => true
    (assents 0 ∧ assents 2 ∧ (0 : Nat) ≠ 2 ∧ content 0 = content 2) ∧
    (hasFaith 1 ∧ ¬ assents 1) ∧ ¬ (∀ t, hasFaith t → assents t) := by
  exact ⟨⟨Or.inl rfl,Or.inr rfl,by decide,rfl⟩,⟨trivial,by decide⟩,
    fun h => (by decide : ¬ ((1 : Nat) = 0 ∨ 1 = 2)) (h 1 trivial)⟩

/-- A single good use fits both a stable rule and a course with an opposed
second choice. Identifying a proper act does not by itself identify its cause. -/
theorem a_single_good_use_cannot_determine_whether_the_pattern_of_choice_is_stable :
    let settled := fun _ : Bool => true
    let occasional := fun occasion : Bool => occasion
    settled true = occasional true ∧ (∀ t, settled t = true) ∧
    (∃ t, occasional t = false) ∧ settled ≠ occasional := by
  exact ⟨rfl,fun _ => rfl,⟨false,rfl⟩,fun eq => (by decide : true ≠ false) (congrFun eq false)⟩

/-- Under Aquinas's theological premises, a commanded act earns merit on its
occasion. Retaining its principle while asleep does not supply a new act. -/
theorem the_habit_can_persist_in_sleep_while_the_meritorious_deed_has_its_own_occasion
    {A T : Type} (habit : T → Prop) (performed : T → A → Prop)
    (commanded directed merit : A → Prop) (awake asleep : T) (deed : A)
    (retains : habit asleep) (rest : ∀ x, ¬ performed asleep x)
    (work : performed awake deed) (love : commanded deed)
    (endOfLove : ∀ x, commanded x → directed x)
    (grace : ∀ x, commanded x → directed x → merit x) :
    (∃ x, performed awake x ∧ merit x) ∧ habit asleep ∧
    ¬ (∃ x, performed asleep x ∧ merit x) ∧ awake ≠ asleep := by
  have earns := MoralMerit.charity_orders_acts_of_other_virtues_to_the_merited_end
    commanded directed merit deed love endOfLove grace
  exact ⟨⟨deed,work,earns⟩,retains,fun ⟨x,h,_⟩ => rest x h,fun eq => rest deed (eq ▸ work)⟩

/-- Lombard supplies a case of virtue ordering enjoyment. The good through which
the pilgrim acts can itself be loved while failing to be the final object. -/
theorem what_orders_the_pilgrims_love_need_not_fill_the_place_of_the_end_enjoyed
    {P G : Type} (p : P) (v endGood : G) (loved enjoyed : G → Prop)
    (referred : G → G → Prop) (through : P → G → G → Prop)
    (act : through p v endGood) (worth : loved v) (order : referred v endGood)
    (distinct : endGood ≠ v) (terminal : ∀ x y, enjoyed x → referred x y → y = x)
    (attains : enjoyed endGood) :
    ∃ g, through p g endGood ∧ loved g ∧ ¬ enjoyed g ∧ g ≠ endGood := by
  obtain ⟨⟨g,hg,lg,ng⟩,_⟩ := Lombard.the_virtue_through_which_one_enjoys_the_end_need_not_itself_be_the_terminal_object
    p v endGood loved enjoyed referred through act worth order distinct terminal
  exact ⟨g,hg,lg,ng,fun eq => ng (eq ▸ attains)⟩

/-- The single natural effect and rational alternatives can be interpreted
together. A common name for their perfection cannot transfer fixity between them. -/
theorem one_natural_power_fixed_to_one_effect_can_coexist_with_a_rational_power_open_to_two :
    let eligible := fun rational effect : Bool => rational = true ∨ effect = false
    (∀ a b, eligible false a → eligible false b → a = b) ∧
    (eligible true true ∧ eligible true false ∧ (true : Bool) ≠ false) := by
  dsimp
  exact ⟨fun _ _ ha hb => (ha.resolve_left (by decide)).trans (hb.resolve_left (by decide)).symm,
    ⟨Or.inl rfl,Or.inl rfl,by decide⟩⟩

end Aquinas.AHundredPoundsAndTheOrderOfLove
