import Scholasticism.Aquinas.MoralMovers

namespace Aquinas.MoralNecessity

/-- I-II.10.1. Goods belonging to the intellect and to human subsistence fall within natural willing. -/
theorem natural_inclination_to_truth_and_life
    {G : Type}
    (fitsIntellect fitsSubstance fitsNature naturallyWilled : G → Prop)
    (truth life : G)
    (knowing : fitsIntellect truth)
    (existing : fitsSubstance life)
    (faculty : ∀ x, fitsIntellect x → fitsNature x)
    (being : ∀ x, fitsSubstance x → fitsNature x)
    (inclination : ∀ x, fitsNature x → naturallyWilled x) :
    naturallyWilled truth ∧ naturallyWilled life := ⟨inclination truth (faculty truth knowing), inclination life (being life existing)⟩

/-- I-II.10.2. The person can avert attention even from an object that necessarily specifies an act when actually willed. -/
theorem an_object_does_not_necessitate_exercise
    {State G : Type}
    (considers wills : State → G → Prop)
    (g : G)
    (aversion : ∃ s, ¬ considers s g)
    (exercise : ∀ s x, wills s x → considers s x) :
    ∃ s, ¬ wills s g := by
  obtain ⟨s, absent⟩ := aversion
  exact ⟨s, fun w => absent (exercise s g w)⟩

/-- I-II.10.3. If reason is wholly bound there is no act of will, and if reason remains free the passion permits resistance. -/
theorem passion_does_not_necessitate_an_act_of_will
    {State : Type}
    (bound free voluntary canResist : State → Prop)
    (s : State)
    (division : bound s ∨ free s)
    (eclipse : ∀ x, bound x → ¬ voluntary x)
    (discretion : ∀ x, free x → canResist x)
    (act : voluntary s) :
    canResist s := discretion s (division.resolve_left (fun h => eclipse s h act))

/-- I-II.10.4. Providence preserves the mode of the voluntary cause when its object is open to alternatives. -/
theorem providence_preserves_contingent_agency
    {Cause Act : Type}
    (openCause : Cause → Prop)
    (governs produces : Cause → Act → Prop)
    (contingent necessary : Act → Prop)
    (will : Cause)
    (deed : Act)
    (options : openCause will)
    (moved : governs will deed)
    (exercise : produces will deed)
    (providence : ∀ c a, openCause c → governs c a → produces c a → contingent a)
    (modes : ∀ a, contingent a → ¬ necessary a) :
    contingent deed ∧ ¬ necessary deed := by
  have h := providence will deed options moved exercise
  exact ⟨h, modes deed h⟩

end Aquinas.MoralNecessity
