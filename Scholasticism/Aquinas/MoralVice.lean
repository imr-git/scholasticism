import Scholasticism.Aquinas.MoralFruits

namespace Aquinas.MoralVice

/-- I-II.71.1. Virtue disposes a thing as befits its nature, while vice denotes the absence of just this due disposition. -/
theorem vice_opposes_the_constitution_of_virtue
    {H : Type}
    (virtue dueDisposition vice : H → Prop)
    (h : H)
    (fault : vice h)
    (privation : ∀ x, vice x → ¬ dueDisposition x)
    (perfection : ∀ x, virtue x → dueDisposition x) :
    ¬ virtue h := fun v => privation h fault (perfection h v)

/-- I-II.71.2. Since the rational soul specifies human nature, disorder opposed to reason is contrary to human nature as such. -/
theorem vice_is_contrary_to_specifically_human_nature
    {H : Type}
    (againstReason accordingToHumanNature vice : H → Prop)
    (h : H)
    (fault : vice h)
    (disorder : ∀ x, vice x → againstReason x)
    (form : ∀ x, accordingToHumanNature x → ¬ againstReason x) :
    ¬ accordingToHumanNature h := fun n => form h n (disorder h fault)

/-- I-II.71.3. The bad act is prior as a measure of badness to the habit denominated from its inclination toward that act. -/
theorem the_act_gives_the_habit_its_moral_character
    {D : Type}
    (inclines denominator priorInBadness : D → D → Prop)
    (vice evilAct : D)
    (direction : inclines vice evilAct)
    (specification : ∀ h a, inclines h a → denominator a h)
    (priority : ∀ a h, denominator a h → priorInBadness a h) :
    priorInBadness evilAct vice := priority evilAct vice (specification vice evilAct direction)

/-- I-II.71.4. The loss of charity in mortal sin excludes the infused moral virtues whose proper use depends on charity. -/
theorem mortal_sin_excludes_virtue_depending_on_charity
    {A : Type}
    (mortal charity infusedMoral : A → Prop)
    (a : A)
    (fault : mortal a)
    (aversion : ∀ x, mortal x → ¬ charity x)
    (connection : ∀ x, infusedMoral x → charity x) :
    ¬ infusedMoral a := fun h => aversion a fault (connection a h)

/-- Nonperformance represented without a positive action as its constituent. -/
def omission {A : Type} (owed voluntary : Prop) (performed : Option A) : Prop :=
  owed ∧ voluntary ∧ performed = none

/-- I-II.71.5. Voluntary omission of a due act need have no positive act
as a constituent, even if an earlier act helped cause the omission. -/
theorem omission_without_a_positive_constituent {A : Type} (owed voluntary : Prop)
    (duty : owed) (control : voluntary) :
    omission owed voluntary (none : Option A) ∧ ¬ ∃ a : A, some a = none := by
  exact ⟨⟨duty, control, rfl⟩, fun ⟨_, h⟩ => by cases h⟩

/-- I-II.71.6. Augustine identifies what is done or willed as matter and the contrariety to the eternal rule as formal disorder. -/
theorem formal_and_material_conditions_of_sin
    {A : Type}
    (human contraryToLaw disordered sin : A → Prop)
    (a : A)
    (material : human a)
    (eternalRule : contraryToLaw a)
    (measure : ∀ x, contraryToLaw x → disordered x)
    (account : ∀ x, human x → disordered x → sin x) :
    sin a := account a material (measure a eternalRule)

end Aquinas.MoralVice
