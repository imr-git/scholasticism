import Scholasticism.Aquinas.MoralVirtuesInGlory

namespace Aquinas.TheSameLoveAndTheCauseOfItsPerfection

/-- I-II.67.6 arg. 1, co., ad 1. Removal of an accidental imperfection
can preserve the same bearer. A growing person and a more intense
whiteness illustrate change with a constant subject of attribution. -/
theorem removal_of_an_imperfect_condition_need_not_replace_its_individual_bearer
    {B : Type} (bearer : B) (early late : Nat) (grows : early < late) :
    let history : Bool → B × Nat := fun perfected => if perfected then (bearer,late) else (bearer,early)
    (history false).1 = (history true).1 ∧ (history false).2 < (history true).2 ∧
      history false ≠ history true := by
  exact ⟨rfl, grows, fun same => Nat.ne_of_lt grows (congrArg Prod.snd same)⟩

/-- I-II.67.6 s.c. and co. Love admits both possession and its lack.
A state-independent description of love can concern one object throughout
the four possible combinations of visibility and possession. This model
exhibits compatibility, independently of the scriptural claim of continuity. -/
theorem love_as_such_need_not_require_absence_or_invisibility
    {O : Type} (beloved : O) :
    ∃ love : (Bool × Bool) → O → Prop,
      (∀ state, love state beloved) ∧
      ¬ (∀ state, love state beloved → state.1 = false) ∧
      ¬ (∀ state, love state beloved → state.2 = false) := by
  refine ⟨fun _ g => g = beloved, fun _ => rfl, ?_, ?_⟩
  · intro absent
    exact Bool.noConfusion (absent (true,false) rfl)
  · intro unseen
    exact Bool.noConfusion (unseen (false,true) rfl)

/-- I-II.67.6 co. The stated law of consummation is needed to infer
actual persistence from compatibility. Under that law the very same
charity belongs to the two states. -/
theorem the_love_that_survives_is_the_one_already_present_on_the_way
    {H : Type} (way glory essentialLack lovesPresent : H → Prop) (h : H)
    (now : way h) (canLove : lovesPresent h)
    (compatible : ∀ a, lovesPresent a → ¬ essentialLack a)
    (consummates : ∀ a, way a → ¬ essentialLack a → glory a) :
    (∃ a, a = h ∧ way a ∧ glory a) ∧ ¬ essentialLack h := by
  have both := MoralVirtuesInGlory.charity_can_be_the_same_love_under_two_conditions
    way glory essentialLack lovesPresent h now canLove compatible consummates
  exact ⟨⟨h, rfl, both⟩, compatible h canLove⟩

/-- I-II.67.6 arg. 2 and ad 2. Distinct cognitions can present one
object. If love terminates in the presented thing, a change of cognitive
mode is insufficient to show a change in whom one loves. -/
theorem knowledge_on_the_way_and_vision_can_present_the_same_beloved
    {M G : Type} (way glory : M) (apprehends loves : M → G) (god : G)
    (modes : way ≠ glory) (first : apprehends way = god) (second : apprehends glory = god)
    (terminus : ∀ m, loves m = apprehends m) :
    (way ≠ glory ∧ loves way = loves glory) ∧ ¬ (∀ x y, loves x = loves y → x = y) := by
  have same : loves way = loves glory := (terminus way).trans (first.trans (second.symm.trans (terminus glory).symm))
  exact ⟨⟨modes, same⟩, fun all => modes (all way glory same)⟩

/-- I-II.67.6 arg. 3 and ad 3. The first coordinate records the causal
condition of vision and the second the degree attainable within a state.
The lexicographic comparison illustrates why growth under one causal
condition need never equal the degree belonging to another. -/
theorem growth_under_one_cause_need_not_reach_the_perfection_due_to_vision :
    ∃ (grade : Bool → Nat → Nat × Nat) (lower : Nat × Nat → Nat × Nat → Prop),
      (∀ n, lower (grade false n) (grade false (n+1))) ∧
      (∀ n, lower (grade false n) (grade true 0) ∧ grade false n ≠ grade true 0) := by
  refine ⟨fun vision n => (if vision then 1 else 0, n),
    fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2), ?_, ?_⟩
  · intro n
    exact Or.inr ⟨rfl, Nat.lt_succ_self n⟩
  · intro n
    exact ⟨Or.inl (by decide : (0 : Nat) < 1), fun h => (by decide : (0 : Nat) ≠ 1) (congrArg Prod.fst h)⟩

/-- I-II.67.6 ad 2, ad 3. A more perfect apprehension of God can cause a more perfect love of the same God. The order in the cause accounts for the order in the effect while the term of the act remains identical. -/
theorem more_perfect_knowledge_can_strengthen_love_even_while_its_terminus_is_identical
    {M G : Type} (way glory : M) (object : M → G) (knowledge love : M → Nat)
    (same : object way = object glory) (vision : knowledge way < knowledge glory)
    (causal : ∀ a b, object a = object b → knowledge a < knowledge b → love a < love b) :
    (object way = object glory ∧ love way < love glory) ∧
      ¬ (∀ a b, object a = object b → love a = love b) := by
  have stronger := causal way glory same vision
  exact ⟨⟨same,stronger⟩,fun uniform => Nat.ne_of_lt stronger (uniform way glory same)⟩

end Aquinas.TheSameLoveAndTheCauseOfItsPerfection
