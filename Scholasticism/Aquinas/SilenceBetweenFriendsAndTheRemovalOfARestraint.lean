import Scholasticism.Aquinas.MoralHabitLoss
import Scholasticism.Aquinas.CharityAndGrowth

namespace Aquinas.SilenceBetweenFriendsAndTheRemovalOfARestraint

/-- Fix the lapse of exercise. Only an opposing influence left unchecked
makes that circumstance operative in this example. -/
theorem the_same_silence_can_leave_one_friendship_intact_and_another_exposed :
    let erodes := fun s : Bool × Bool => s.1 = true ∧ s.2 = true
    ¬ erodes (true,false) ∧ erodes (true,true) ∧ ¬ erodes (false,true) := by decide

/-- The act ordinarily moderates a passion. When moderation ceases the
continuing pressure, rather than the mere absence, supplies the active cause. -/
theorem ceasing_to_moderate_a_present_passion_can_let_it_weaken_virtue
    {S : Type} (idle pressure moderated disordered weakened : S → Prop) (s : S)
    (omission : idle s) (occasion : pressure s)
    (unrestrained : ∀ x, idle x → ¬ moderated x)
    (overruns : ∀ x, pressure x → ¬ moderated x → disordered x)
    (erosion : ∀ x, disordered x → weakened x) :
    pressure s ∧ ¬ moderated s ∧ weakened s :=
  ⟨occasion,unrestrained s omission,MoralHabitLoss.disuse_removes_a_restraint idle moderated
    disordered pressure weakened s omission occasion unrestrained overruns erosion⟩

/-- An extraneous image need not oppose a judgment. Intellectual practice
can screen misleading images without screening every image. -/
theorem the_presence_of_strange_images_need_not_displace_a_true_judgment :
    let alien := fun s : Bool × Bool => s.1 = true
    let misleading := fun s : Bool × Bool => s.1 = true ∧ s.2 = true
    (∀ s, misleading s → alien s) ∧ (∃ s, alien s ∧ ¬ misleading s) ∧ (∃ s, misleading s) :=
  ⟨fun _ h => h.1,⟨(true,false),rfl,by decide⟩,⟨(true,true),rfl,rfl⟩⟩

/-- The direct and indirect effects are distinguished by two independent
coordinates. Ceasing to heat an external object can coexist with unchanged
heat here, whereas an advancing cold brings a decline in the present heat. -/
theorem not_heating_another_body_does_not_by_itself_determine_whether_this_one_cools
    (n : Nat) : ∃ stable cooled : Bool × Nat,
      stable.1 = false ∧ cooled.1 = false ∧ stable.2 = n+1 ∧ cooled.2 < n+1 :=
  ⟨(false,n+1),(false,n),rfl,rfl,rfl,Nat.lt_succ_self _⟩

/-- Time can distinguish states of a sensitive power even when the
intellectual bearer modelled by the first projection is fixed. -/
theorem temporal_variation_in_available_images_does_not_require_a_change_in_the_intellectual_bearer
    {B : Type} (bearer : B) :
    ∃ history : Bool → B × Bool, (∀ t, (history t).1 = bearer) ∧
      (history false).2 ≠ (history true).2 :=
  ⟨fun t => (bearer,t),fun _ => rfl,(by decide : false ≠ true)⟩

/-- II-II.24.10 limits the acquired-habit inference. Infusion is a premise
about charity's cause. A separate conservation premise is needed to draw
the conclusion about mere, sinless cessation. -/
theorem loss_from_sinless_nonuse_requires_a_condition_missing_in_infused_charity
    {H : Type} (natural acquired divine lossFromSinlessNonuse : H → Prop) (charity : H)
    (friendship : divine charity) (exceeds : ∀ h, divine h → ¬ natural h)
    (proportion : ∀ h, acquired h → natural h)
    (dependency : ∀ h, lossFromSinlessNonuse h → acquired h) :
    ¬ acquired charity ∧ ¬ lossFromSinlessNonuse charity := by
  have gift := CharityAndGrowth.a_supernatural_effect_exceeds_unaided_natural_causation
    natural acquired divine charity friendship exceeds proportion
  exact ⟨gift, fun decline => gift (dependency charity decline)⟩

end Aquinas.SilenceBetweenFriendsAndTheRemovalOfARestraint
