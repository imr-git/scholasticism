import Scholasticism.Aquinas.MoralVirtue

namespace Aquinas.MoralVirtueSubjects

/-- I-II.56.1. As the perfection of a power, virtue has as its subject a power of the soul. -/
theorem virtue_inheres_in_the_power_it_perfects
    {H P : Type}
    (virtue : H → Prop)
    (power : P → Prop)
    (perfects inheres : H → P → Prop)
    (v : H)
    (human : virtue v)
    (perfections : ∀ h, virtue h → ∃ p, power p ∧ perfects h p)
    (subject : ∀ h p, perfects h p → inheres h p) :
    ∃ p, power p ∧ inheres v p := by
  obtain ⟨p, faculty, perfection⟩ := perfections v human
  exact ⟨p, faculty, subject v p perfection⟩

/-- I-II.56.2. A virtue’s extension to an ordered subordinate power does not give it two coequal principal subjects. -/
theorem one_principal_subject_multiple_effects
    {H P : Type}
    (primarySubject : H → P)
    (reaches : H → P → Prop)
    (v : H)
    (main subordinate : P)
    (principal : primarySubject v = main)
    (diffusion : reaches v subordinate)
    (separate : main ≠ subordinate) :
    reaches v subordinate ∧ primarySubject v ≠ subordinate := ⟨diffusion, fun h => separate (principal.symm.trans h)⟩

/-- I-II.56.3. A grammarian capable of correct speech may deliberately speak incorrectly. -/
theorem skill_grants_ability_without_guaranteeing_good_use
    {P : Type}
    (trained canSpeakWell speaksWell : P → Prop)
    (grammarian : P)
    (knowledge : trained grammarian)
    (ability : ∀ p, trained p → canSpeakWell p)
    (misuse : ¬ speaksWell grammarian) :
    canSpeakWell grammarian ∧ ¬ (∀ p, canSpeakWell p → speaksWell p) := ⟨ability grammarian knowledge, fun rule => misuse (rule grammarian (ability grammarian knowledge))⟩

/-- I-II.56.4. A deed performed by a moved power requires due disposition in the mover and in the power moved. -/
theorem sensitive_power_must_share_in_rational_order
    {A P : Type}
    (perfect : A → Prop)
    (directs serves : P → A → Prop)
    (disposed : P → Prop)
    (a : A)
    (reason appetite : P)
    (deed : perfect a)
    (guidance : directs reason a)
    (instrument : serves appetite a)
    (agent : ∀ x p, perfect x → directs p x → disposed p)
    (tool : ∀ x p, perfect x → serves p x → disposed p) :
    disposed reason ∧ disposed appetite := ⟨agent a reason deed guidance, tool a appetite deed instrument⟩

/-- I-II.56.5. Practice may establish an orderly sequence of memories without making memory the principal subject of rational virtue. -/
theorem trained_memory_is_annexed_to_intellectual_habit
    {H : Type}
    (memoryPractice habitualOrdered subordinate principalVirtue : H → Prop)
    (h : H)
    (practice : memoryPractice h)
    (custom : ∀ x, memoryPractice x → habitualOrdered x)
    (relation : ∀ x, memoryPractice x → subordinate x)
    (primary : ∀ x, principalVirtue x → ¬ subordinate x) :
    habitualOrdered h ∧ ¬ principalVirtue h := ⟨custom h practice, fun v => primary h v (relation h practice)⟩

/-- I-II.56.6. A will confronted with a good beyond its native proportion requires a disposition fitting it to that good. -/
theorem will_needs_virtue_for_goods_beyond_its_proportion
    {P G : Type}
    (native requiresVirtue : P → G → Prop)
    (divineGood : G)
    (p : P)
    (transcendence : ¬ native p divineGood)
    (sufficiency : ∀ x g, ¬ requiresVirtue x g → native x g) :
    requiresVirtue p divineGood := Classical.byContradiction (fun h => transcendence (sufficiency p divineGood h))

end Aquinas.MoralVirtueSubjects
