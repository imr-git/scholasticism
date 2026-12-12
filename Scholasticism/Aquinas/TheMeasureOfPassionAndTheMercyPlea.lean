import Scholasticism.Aquinas.MoralVirtuePassion
import Scholasticism.Aquinas.CharityAndMercy

namespace Aquinas.TheMeasureOfPassionAndTheMercyPlea

/-- The habit may endure through an interval at which its movement ceases.
Calling a merciful movement an act of virtue does not identify it with its source. -/
theorem an_episode_can_be_an_act_of_the_disposition_without_being_that_disposition
    {D : Type} (passion episode abiding virtue : D → Prop) (produces : D → D → Prop) (mercy grief : D)
    (motion : passion grief) (movement : ∀ d, passion d → episode d)
    (principle : ∀ d, virtue d → abiding d) (different : ∀ d, episode d → ¬ abiding d)
    (habit : virtue mercy) (exercise : produces mercy grief) :
    (produces mercy grief ∧ ¬ virtue grief) ∧ mercy ≠ grief := by
  have distinct := MoralVirtuePassion.passion_as_movement_differs_from_the_habit
    passion episode abiding virtue grief motion movement principle different
  exact ⟨⟨exercise,distinct⟩,fun eq => distinct (eq ▸ habit)⟩

/-- Passions considered as movements can take opposite relations to right
reason. Even a specifically good motion and a good directing disposition
can differ in the term from which their respective order proceeds. -/
theorem sharing_goodness_does_not_reverse_the_order_from_reason_to_appetite
    {D P : Type} (passion good : D → Prop) (origin target : D → P) (reason appetite : P)
    (ordered disordered direction : D) (powers : reason ≠ appetite)
    (cases : passion ordered ∧ good ordered ∧ passion disordered ∧ ¬ good disordered)
    (movement : origin ordered = appetite ∧ target ordered = reason)
    (directionOfHabit : good direction ∧ origin direction = reason ∧ target direction = appetite) :
    ¬ (∀ d, passion d → good d) ∧ (good ordered ∧ good direction ∧ ordered ≠ direction) ∧
    target direction = origin ordered := by
  have apart : ordered ≠ direction := fun eq => powers
    (directionOfHabit.2.1.symm.trans ((congrArg origin eq).symm.trans movement.1))
  exact ⟨fun h => cases.2.2.2 (h disordered cases.2.2.1),⟨cases.2.1,directionOfHabit.1,apart⟩,
    directionOfHabit.2.2.trans movement.1.symm⟩

/-- The mean is predicated of what the virtue produces. The measure and
the measured affect therefore need not be items of the same kind. -/
theorem the_disposition_can_establish_a_mean_without_itself_becoming_an_intermediate_passion
    {D : Type} (measured passion : D → Prop) (forms : D → D → Prop) (virtue affect : D)
    (rule : forms virtue affect) (mean : measured affect ∧ passion affect)
    (source : ¬ passion virtue) :
    (∃ x, forms virtue x ∧ measured x ∧ passion x) ∧ virtue ≠ affect ∧
    ¬ (∀ h x, forms h x → measured x → passion x → passion h) := by
  exact ⟨⟨affect,rule,mean⟩,fun eq => source (eq ▸ mean.2),fun h => source (h virtue affect rule mean.1 mean.2)⟩

/-- The same genus claim cannot pass without qualification from an action
called vicious to the enduring vice, nor from an angry episode to its evaluation. -/
theorem an_episode_may_count_as_a_vicious_act_without_being_the_vice_of_its_agent
    {D : Type} (anger violates viciousAct viceHabit : D → Prop) (rash measured : D)
    (two : anger rash ∧ anger measured) (rashness : violates rash)
    (ordered : ¬ violates measured) (criterion : ∀ d, anger d → (viciousAct d ↔ violates d))
    (episodes : ∀ d, anger d → ¬ viceHabit d) :
    (viciousAct rash ∧ ¬ viceHabit rash) ∧ (anger measured ∧ ¬ viciousAct measured) ∧
    ¬ (∀ d, viciousAct d → viceHabit d) := by
  have act := (criterion rash two.1).2 rashness
  exact ⟨⟨act,episodes rash two.1⟩,⟨two.2,fun h => ordered ((criterion measured two.2).1 h)⟩,
    fun h => episodes rash two.1 (h rash act)⟩

/-- Augustine's two examples receive a common qualification: assistance or
pardon must preserve justice. Merely feeling grief is insufficient for the
virtuous act characterized under this description. -/
theorem assistance_and_pardon_share_a_condition_which_a_bare_feeling_of_pity_cannot_guarantee
    {A : Type} (assists pardons justice governed virtuous grieves : A → Prop) (alms forgiveness partiality : A)
    (help : assists alms ∧ justice alms) (pardon : pardons forgiveness ∧ justice forgiveness)
    (rules : ∀ a, (assists a ∨ pardons a) → justice a → governed a)
    (virtue : ∀ a, governed a → virtuous a) (affect : grieves partiality ∧ ¬ justice partiality)
    (due : ∀ a, virtuous a → justice a) :
    (virtuous alms ∧ virtuous forgiveness) ∧ (grieves partiality ∧ ¬ virtuous partiality) ∧
    ¬ (∀ a, grieves a → virtuous a) := by
  have first := CharityAndMercy.merciful_relief_can_be_governed_by_reason_and_preserve_justice
    assists justice governed virtuous alms help.1 help.2 (fun a h => rules a (Or.inl h)) virtue
  have second := virtue forgiveness (rules forgiveness (Or.inr pardon.1) pardon.2)
  have lacks := fun h => affect.2 (due partiality h)
  exact ⟨⟨first,second⟩,⟨affect.1,lacks⟩,fun h => lacks (h partiality affect.1)⟩

end Aquinas.TheMeasureOfPassionAndTheMercyPlea
