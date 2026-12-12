import Scholasticism.Aquinas.MoralHope
import Scholasticism.Aquinas.MoralPassionOrder

namespace Aquinas.TheGoodAndThePersonWhoHelps

/-- The prior love has the hoped-for good as object. The later love
has the person from whom help is expected as object. -/
theorem loving_the_hoped_for_good_and_coming_to_love_the_helper_are_compatible
    {P G : Type} (hopesFor lovesGood : P → G → Prop) (relies lovesHelper : P → P → Prop)
    (expectsAid : P → P → G → Prop) (p helper : P) (g : G)
    (expecting : hopesFor p g) (aid : expectsAid p helper g)
    (attraction : ∀ x y, hopesFor x y → lovesGood x y)
    (help : ∀ x z y, hopesFor x y → expectsAid x z y → relies x z)
    (affection : ∀ x z, relies x z → lovesHelper x z) :
    (lovesGood p g ∧ lovesHelper p helper) ∧ (relies p helper ∧ hopesFor p g) := by
  have pair := MoralHope.loved_good_and_trusted_helper hopesFor lovesGood relies lovesHelper
    expectsAid p helper g expecting aid attraction help affection
  exact ⟨pair,⟨help p helper g expecting aid,expecting⟩⟩

/-- Desire and delight presuppose a good already loved. That order can
stand even when hoping for assistance precedes a new love for a person. -/
theorem the_prior_love_in_the_objections_leaves_room_for_a_later_love :
    (MoralPassionOrder.stage .love < MoralPassionOrder.stage .desire ∧
     MoralPassionOrder.stage .desire < MoralPassionOrder.stage .joy) ∧
    ∃ loveOfGood hopeForAid loveOfHelper : Nat, loveOfGood < hopeForAid ∧
      hopeForAid < loveOfHelper ∧ ¬ loveOfHelper < hopeForAid := by
  exact ⟨MoralPassionOrder.love_desire_enjoyment,0,1,2,by decide,by decide,by decide⟩

/-- The recipient's love and the helper's love run in opposite
directions. What can ground reliance is the belief that love is returned. -/
theorem loving_two_people_need_not_give_equal_grounds_of_reliance_on_them
    {P : Type} (seeker trusted silent : P) (loves takesAsReturning relies : P → P → Prop)
    (both : loves seeker trusted ∧ loves seeker silent) (sign : takesAsReturning seeker trusted)
    (basis : ∀ h, takesAsReturning seeker h → relies seeker h)
    (withheld : ¬ relies seeker silent) :
    (loves seeker trusted ∧ relies seeker trusted) ∧ (loves seeker silent ∧ ¬ relies seeker silent) ∧
    ¬ (∀ h, loves seeker h → relies seeker h) ∧ trusted ≠ silent := by
  have trust := basis trusted sign
  exact ⟨⟨both.1,trust⟩,⟨both.2,withheld⟩,fun all => withheld (all silent both.2),fun eq => withheld (eq ▸ trust)⟩

/-- Matthew gives two relations of generation. The transfer to the
order of virtues requires the gloss's assignments and its moral reading. -/
theorem the_interlinear_reading_transfers_two_links_of_the_genealogy_under_an_express_interpretation
    {P V : Type} (abraham isaac jacob : P) (faith hope charity : V)
    (father : P → P → Prop) (denotes : P → V) (prepares : V → V → Prop)
    (first : father abraham isaac) (second : father isaac jacob)
    (gloss : denotes abraham = faith ∧ denotes isaac = hope ∧ denotes jacob = charity)
    (reading : ∀ p q, father p q → prepares (denotes p) (denotes q)) :
    prepares faith hope ∧ prepares hope charity := by
  have a := reading _ _ first
  have b := reading _ _ second
  rw [gloss.1,gloss.2.1] at a
  rw [gloss.2.1,gloss.2.2] at b
  exact ⟨a,b⟩

/-- Even preservation of the two genealogical edges does not assert
that the relation of immediate preparation is transitive. -/
theorem the_two_steps_of_a_genealogy_do_not_identify_parenthood_with_every_ancestral_relation :
    ∃ immediate : Nat → Nat → Prop, immediate 0 1 ∧ immediate 1 2 ∧ ¬ immediate 0 2 := by
  exact ⟨fun a b => b = a+1,rfl,rfl,by decide⟩

end Aquinas.TheGoodAndThePersonWhoHelps
