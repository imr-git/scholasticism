import Scholasticism.Aquinas.MoralTheologicalVirtues
import Scholasticism.Aquinas.TheGoodAndThePersonWhoHelps

namespace Aquinas.TheRootThePromiseAndTheOrderOfTheActs

/-- If the habits are given at one time, an order in the generation of
their acts cannot be read off an earlier time of infusion. -/
theorem simultaneous_infusion_and_reverse_priority_in_perfection_are_compatible_with_the_order_of_acts
    {V T : Type} (begins outranks : V → V → Prop) (infusion : V → T) (faith hope charity : V)
    (apprehension : begins faith hope) (reliance : begins hope charity)
    (transitive : ∀ x y z, begins x y → begins y z → begins x z)
    (form : outranks charity faith ∧ outranks charity hope)
    (oneGift : infusion faith = infusion hope ∧ infusion hope = infusion charity) :
    (begins faith charity ∧ outranks charity faith ∧ outranks charity hope) ∧
    infusion faith = infusion charity ∧ ¬ (∀ x y, begins x y → infusion x ≠ infusion y) :=
  ⟨MoralTheologicalVirtues.generation_and_perfection_have_different_orders
    begins outranks faith hope charity apprehension reliance transitive form,
    oneGift.1.trans oneGift.2,fun all => all faith hope apprehension oneGift.1⟩

/-- The root is a priority of forming or perfecting another act.
Its causal description supplies no converse temporal precedence. -/
theorem charity_can_give_form_to_a_later_perfection_without_being_the_first_act_in_generation
    {V : Type} (formedBy : V → V → Prop) (time : V → Nat) (faith hope charity : V)
    (root : formedBy faith charity ∧ formedBy hope charity)
    (start : time faith < time hope) (growth : time hope < time charity) :
    (formedBy faith charity ∧ formedBy hope charity ∧ time faith < time charity) ∧
    ¬ (∀ v r, formedBy v r → time r < time v) :=
  ⟨⟨root.1,root.2,Nat.lt_trans start growth⟩,
    fun all => Nat.lt_asymm (all faith charity root.1) (Nat.lt_trans start growth)⟩

/-- Augustine describes hope founded on merits already held. An earlier
hope can look toward merits still hoped for. -/
theorem a_person_can_hope_for_future_merits_before_possessing_the_merits_presupposed_by_formed_hope
    {P : Type} (hasMerit expectsMerit hasCharity hopes : P → Prop) (early mature : P)
    (prospect : expectsMerit early ∧ ¬ hasMerit early ∧ ¬ hasCharity early)
    (anticipation : ∀ p, expectsMerit p → hopes p)
    (later : hasMerit mature ∧ hasCharity mature) (formed : ∀ p, hasMerit p → hasCharity p → hopes p) :
    (hopes early ∧ hopes mature ∧ ¬ hasMerit early) ∧ ¬ (∀ p, hopes p → hasCharity p) :=
  ⟨⟨anticipation _ prospect.1,formed _ later.1 later.2,prospect.2.1⟩,
    fun all => prospect.2.2 (all early (anticipation _ prospect.1))⟩

/-- In the third reply love concerns both the good and the helper. Love
for the helper that follows initial hope can strengthen that hope later. -/
theorem love_for_the_expected_helper_can_strengthen_a_hope_that_already_presupposes_love_of_the_good
    {P G : Type} (hopesFor lovesGood : P → G → Prop) (relies lovesHelper : P → P → Prop)
    (expectsAid : P → P → G → Prop) (p helper : P) (g : G) (initial later : Nat)
    (hope : hopesFor p g) (aid : expectsAid p helper g) (attraction : ∀ x y, hopesFor x y → lovesGood x y)
    (trust : ∀ x z y, hopesFor x y → expectsAid x z y → relies x z)
    (regard : ∀ x z, relies x z → lovesHelper x z)
    (increase : lovesHelper p helper → initial < later) :
    (lovesGood p g ∧ lovesHelper p helper) ∧ initial < later ∧ ¬ later ≤ initial := by
  have pair := TheGoodAndThePersonWhoHelps.loving_the_hoped_for_good_and_coming_to_love_the_helper_are_compatible
    hopesFor lovesGood relies lovesHelper expectsAid p helper g hope aid attraction trust regard
  have stronger := increase pair.1.2
  exact ⟨pair.1,stronger,Nat.not_le_of_lt stronger⟩

end Aquinas.TheRootThePromiseAndTheOrderOfTheActs
