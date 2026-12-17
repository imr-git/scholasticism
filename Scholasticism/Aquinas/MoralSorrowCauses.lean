import Scholasticism.Aquinas.MoralSorrow

namespace Aquinas.MoralSorrowCauses

/-- I-II.36.1. A present injury can be a direct object of grief precisely through depriving the subject of a fitting good. -/
theorem present_evil_as_object_lost_good_as_its_basis
    {P G : Type}
    (grievesAt : P → G → Prop)
    (deprives : G → G → Prop)
    (suitable : P → G → Prop)
    (p : P)
    (evil : G)
    (sorrow : grievesAt p evil)
    (privation : ∀ x e, grievesAt x e → ∃ g, suitable x g ∧ deprives e g) :
    ∃ g, grievesAt p evil ∧ suitable p g ∧ deprives evil g := by
  obtain ⟨g, fit, lost⟩ := privation p evil sorrow
  exact ⟨g, sorrow, fit, lost⟩

/-- I-II.36.2. An obstruction to attaining a desired good opposes the current movement of appetite. -/
theorem thwarted_desire_can_cause_sorrow
    {P G E : Type}
    (desires : P → G → Prop)
    (prevents : E → G → Prop)
    (contrary grievesAt : P → E → Prop)
    (p : P)
    (g : G)
    (e : E)
    (want : desires p g)
    (delay : prevents e g)
    (motion : ∀ x y z, desires x y → prevents z y → contrary x z)
    (felt : ∀ x z, contrary x z → grievesAt x z) :
    grievesAt p e := felt p e (motion p g e want delay)

/-- I-II.36.3. Where unity belongs to a thing’s perfection, its destruction deprives the thing of a good it desires. -/
theorem loss_of_unity_as_cause_of_sorrow
    {G : Type}
    (unifies perfects desired : G → Prop)
    (lossPainful : G → Prop)
    (unity : G)
    (parts : unifies unity)
    (wholeness : ∀ x, unifies x → perfects x)
    (appetite : ∀ x, perfects x → desired x)
    (loss : ∀ x, desired x → lossPainful x) :
    lossPainful unity := loss unity (appetite unity (wholeness unity parts))

/-- I-II.36.4. An imposed condition grieves through its continuing opposition to appetite, which disappears when preference changes. -/
theorem superior_power_causes_grief_under_resistance
    {P E : Type}
    (forced resists consents oppressionGrief : P → E → Prop)
    (p : P)
    (e : E)
    (opposition : ∀ x y, oppressionGrief x y → forced x y ∧ resists x y)
    (change : consents p e)
    (compatible : ∀ x y, consents x y → ¬ resists x y) :
    ¬ oppressionGrief p e := fun h => compatible p e change (opposition p e h).2

end Aquinas.MoralSorrowCauses
