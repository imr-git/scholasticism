import Scholasticism.Aquinas.MoralFearEffects

namespace Aquinas.TheUnequalSignsOfFear

/-- An illustrative redistribution. Equal and opposite changes in two
regions allow contrary observations without a change in the total.
The illustration does not impute a conservation law to the article. -/
theorem increasing_heat_within_and_decreasing_heat_without_are_compatible
    (outer inner amount : Nat) (nonzero : 0 < amount) (available : amount ≤ outer) :
    inner < inner + amount ∧ outer - amount < outer ∧
    (inner + amount) + (outer - amount) = inner + outer := by omega

/-- The explanation given in the article locates the loss of heat in
the members held steady; an increase elsewhere can accompany it. -/
theorem warmth_in_one_region_leaves_open_the_explanation_of_tremor_in_another
    {P : Type} (p : P) (fear outwardLoss weak shakes innerWarm thirsty : P → Prop)
    (fright : fear p) (withdrawal : ∀ x, fear x → outwardLoss x)
    (instrument : ∀ x, outwardLoss x → weak x) (sign : ∀ x, weak x → shakes x)
    (inner : innerWarm p) (drying : ∀ x, innerWarm x → thirsty x) :
    (shakes p ∧ thirsty p) ∧ ¬ (∀ x, thirsty x → ¬ shakes x) := by
  have shaking := MoralFearEffects.trembling_in_aquinas_physiology fear outwardLoss weak shakes
    p fright withdrawal instrument sign
  have thirst := drying p inner
  exact ⟨⟨shaking,thirst⟩,fun all => all p thirst shaking⟩

/-- Aquinas gives two routes to a discharge. Observing the effect is
insufficient to establish its production by heat in every instance. -/
theorem alternative_causes_of_a_bodily_sign_preclude_an_inference_to_one_route_from_the_sign_alone
    {P : Type} (a b : P) (heat tightening sign : P → Prop)
    (first : heat a) (second : tightening b ∧ ¬ heat b)
    (route₁ : ∀ x, heat x → sign x) (route₂ : ∀ x, tightening x → sign x) :
    (sign a ∧ sign b) ∧ ¬ (∀ x, sign x → heat x) := by
  have observed := route₂ b second.1
  exact ⟨⟨route₁ a first,observed⟩,fun all => second.2 (all b observed)⟩

/-- Cicero gives the triad for terror. A different manifestation of fear
can fall outside the triad without canceling the named instance. -/
theorem a_cluster_of_signs_ascribed_to_terror_need_not_mark_every_fear :
    ∃ fear terror shakes pale chatters : Bool → Prop,
      (∀ x, terror x → fear x ∧ shakes x ∧ pale x ∧ chatters x) ∧
      (∃ x, terror x) ∧ (∃ x, fear x ∧ ¬ (shakes x ∧ pale x ∧ chatters x)) := by
  exact ⟨fun _ => True,fun b => b = true,fun b => b = true,fun b => b = true,fun b => b = true,
    fun _ h => ⟨trivial,h,h,h⟩,⟨true,rfl⟩,⟨false,trivial,fun h => Bool.noConfusion h.1⟩⟩

/-- The third objection requires an extra uniformity premise. Two members
can have reduced heat while degree of mobility helps their shaking differ. -/
theorem a_common_condition_in_two_members_does_not_make_their_tremor_equal
    {M : Type} (a b : M) (cool : M → Prop) (mobility shaking : M → Nat)
    (shared : cool a ∧ cool b) (more : mobility a < mobility b)
    (comparison : ∀ x y, cool x → cool y → mobility x < mobility y → shaking x < shaking y) :
    (cool a ∧ cool b ∧ shaking a < shaking b) ∧ ¬ (∀ x y, cool x → cool y → shaking x = shaking y) := by
  have different := comparison a b shared.1 shared.2 more
  exact ⟨⟨shared.1,shared.2,different⟩,fun all => (Nat.ne_of_lt different) (all a b shared.1 shared.2)⟩

/-- Isaiah's command to strengthen weak knees allows the trembling case.
The wider term alone cannot identify trembling in every person addressed. -/
theorem an_exhortation_addressed_to_weak_knees_can_include_a_trembling_case_without_identifying_the_two_descriptions
    {P : Type} (moving still_ : P) (weak trembles called : P → Prop)
    (witness : trembles moving) (other : weak still_ ∧ ¬ trembles still_)
    (frailty : ∀ x, trembles x → weak x) (command : ∀ x, weak x → called x) :
    (called moving ∧ trembles moving) ∧ (called still_ ∧ ¬ trembles still_) ∧
    ¬ (∀ x, called x → trembles x) := by
  have also := command still_ other.1
  exact ⟨⟨command moving (frailty moving witness),witness⟩,⟨also,other.2⟩,
    fun all => other.2 (all still_ also)⟩

end Aquinas.TheUnequalSignsOfFear
