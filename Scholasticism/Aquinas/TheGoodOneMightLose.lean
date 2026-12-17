import Scholasticism.Aquinas.MoralFearObjects
import Scholasticism.Aquinas.MoralHope
import Scholasticism.Aquinas.ObjectsAndDirectionsOfFearDisputed

namespace Aquinas.TheGoodOneMightLose

/-- Aquinas reasons from the movement's direction to its proper object.
The qualification "directly and of itself" matters when a movement
physically approaches a danger or withdraws from a good. -/
theorem approaching_an_evil_or_withdrawing_from_a_good_can_leave_the_proper_object_rule_intact
    {O : Type} (danger prize : O) (pursuesAsGood avoidsAsEvil approaches withdraws good evil : O → Prop)
    (aspect : (∀ x, pursuesAsGood x → good x) ∧ (∀ x, avoidsAsEvil x → evil x))
    (daring : approaches danger ∧ ¬ good danger) (despair : withdraws prize ∧ ¬ evil prize) :
    (approaches danger ∧ ¬ pursuesAsGood danger) ∧ (withdraws prize ∧ ¬ avoidsAsEvil prize) ∧
      ¬ (∀ x, withdraws x → avoidsAsEvil x) := by
  have indirect := fun h : avoidsAsEvil prize => despair.2 (aspect.2 prize h)
  exact ⟨⟨daring.1, fun h => daring.2 (aspect.1 danger h)⟩, ⟨despair.1,indirect⟩,
    fun all => indirect (all prize despair.1)⟩

/-- Augustine's alternatives concern the loss of something possessed and
the failure to attain something hoped for. Both can concern a loved good. -/
theorem fear_for_the_two_goods_in_augustines_question_does_not_require_present_possession_of_both
    {P G E : Type} (p : P) (held sought : G) (loss failure : E)
    (fears : P → E → Prop) (loves possesses hopes endangered : P → G → Prop) (deprives : E → G → Prop)
    (owned : possesses p held) (prospect : hopes p sought ∧ ¬ possesses p sought)
    (dear : loves p held ∧ loves p sought) (threats : fears p loss ∧ fears p failure)
    (removes : deprives loss held) (frustrates : deprives failure sought)
    (exposure : ∀ x e g, fears x e → deprives e g → endangered x g) :
    (possesses p held ∧ endangered p held) ∧ (hopes p sought ∧ endangered p sought) ∧ held ≠ sought ∧
      ¬ (∀ g, endangered p g → possesses p g) := by
  have first := MoralFearObjects.fear_of_losing_a_loved_good fears loves deprives endangered p loss held threats.1 dear.1 removes exposure
  have second := MoralFearObjects.fear_of_losing_a_loved_good fears loves deprives endangered p failure sought threats.2 dear.2 frustrates exposure
  exact ⟨⟨owned,first.2⟩, ⟨prospect.1,second.2⟩, fun eq => prospect.2 (eq ▸ owned),
    fun all => prospect.2 (all sought second.2)⟩

/-- The one who knows another's secret can disclose it or remain silent.
The second object of fear need not already have inflicted the harm. -/
theorem dependence_on_a_person_who_can_disclose_a_fault_does_not_entail_actual_disclosure
    {P : Type} (informed silent : P) (knows canTell tells fearedSource : P → Prop)
    (knowledge : knows informed ∧ knows silent) (revealed : tells informed) (kept : ¬ tells silent)
    (capacity : ∀ x, knows x → canTell x) (exposed : ∀ x, canTell x → fearedSource x) :
    (fearedSource informed ∧ tells informed) ∧ (fearedSource silent ∧ ¬ tells silent) ∧
      ¬ (∀ x, fearedSource x → tells x) := by
  have risk := exposed silent (capacity silent knowledge.2)
  exact ⟨⟨exposed informed (capacity informed knowledge.1),revealed⟩,⟨risk,kept⟩, fun all => kept (all silent risk)⟩

/-- The Psalm commands fear of a person. The further premise about
the power to punish explains how that person enters fear. It leaves
God's goodness and the evil aspect of the feared penalty distinct. -/
theorem the_psalms_command_to_fear_god_is_compatible_with_the_exclusion_of_evil_from_god
    {O : Type} (god penalty : O) (commanded fearedAsEvil evil canImpose objectAsSource : O → Prop)
    (psalm : commanded god) (goodness : ¬ evil god) (pain : fearedAsEvil penalty)
    (aspect : ∀ x, fearedAsEvil x → evil x) (power : canImpose god)
    (throughPower : ∀ x, canImpose x → objectAsSource x) :
    (commanded god ∧ objectAsSource god ∧ ¬ fearedAsEvil god) ∧ evil penalty ∧ god ≠ penalty := by
  have holy := ObjectsAndDirectionsOfFearDisputed.the_future_evil_aspect_of_fear_excludes_identifying_its_evil_with_god fearedAsEvil evil god aspect goodness
  exact ⟨⟨psalm,throughPower god power,holy⟩,aspect penalty pain,fun eq => holy (eq.symm ▸ pain)⟩

/-- Aquinas compares the good hoped for and the helper with the evil
feared and the one able to cause it. The analogy specifies relations.
The feared source need not have produced an evil as yet. -/
theorem the_helper_and_the_source_of_danger_are_distinguished_from_what_one_hopes_or_fears
    {P G E : Type} (p helper source : P) (g : G) (harm : E)
    (hopesFor lovesGood : P → G → Prop) (relies lovesHelper fearsSource : P → P → Prop)
    (expectsAid : P → P → G → Prop) (fears : P → E → Prop) (canCause hasCaused : P → E → Prop)
    (hope : hopesFor p g) (help : expectsAid p helper g)
    (attraction : ∀ x y, hopesFor x y → lovesGood x y)
    (reliance : ∀ x z y, hopesFor x y → expectsAid x z y → relies x z)
    (affection : ∀ x z, relies x z → lovesHelper x z) (danger : fears p harm)
    (capacity : canCause source harm ∧ ¬ hasCaused source harm)
    (alarmed : ∀ x z e, fears x e → canCause z e → fearsSource x z) :
    (lovesGood p g ∧ lovesHelper p helper) ∧ (fears p harm ∧ fearsSource p source) ∧
      ¬ (∀ z, fearsSource p z → hasCaused z harm) := by
  have two := MoralHope.loved_good_and_trusted_helper hopesFor lovesGood relies lovesHelper expectsAid p helper g hope help attraction reliance affection
  have sourceFeared := alarmed p source harm danger capacity.1
  exact ⟨two, ⟨danger,sourceFeared⟩, fun all => capacity.2 (all source sourceFeared)⟩

end Aquinas.TheGoodOneMightLose
