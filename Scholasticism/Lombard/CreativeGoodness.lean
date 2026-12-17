import Scholasticism.Lombard.IntentionAndPower
namespace Lombard

/-- II.1.1–3. A separate matter or exemplar falls under the stated universality of creation. -/
theorem genesis_excludes_a_second_uncreated_principle {Being : Type}
    (creator : Being)
    (made uncreated : Being → Prop)
    (origin : ∀ x, x ≠ creator → made x)
    (meaning : ∀ x, uncreated x → ¬ made x) :
    ∀ x, uncreated x → x = creator := by
  intro x h
  apply Classical.byContradiction
  intro distinct
  exact meaning x h (origin x distinct)

/-- II.1.4, 6. Understanding leads to love and enjoyment; divine perfection excludes a new gain to the creator. -/
theorem worship_benefits_the_creature_without_perfecting_god {Creature Perfection : Type}
    (human : Creature)
    (understands loves enjoys : Creature → Prop)
    (hasAlready gains : Perfection → Prop)
    (rational : understands human)
    (love : ∀ c, understands c → loves c)
    (fruition : ∀ c, loves c → enjoys c)
    (fullness : ∀ p, hasAlready p)
    (gain : ∀ p, gains p → ¬ hasAlready p) :
    enjoys human ∧ ¬ (∃ p, gains p) := by
  exact ⟨fruition human (love human rational), fun ⟨p, acquired⟩ => gain p acquired (fullness p)⟩

/-- II.1.4–6. The primary end of rational life is independent of the subsidiary end of restoration. -/
theorem repair_of_angelic_loss_is_not_the_only_end {History : Type}
    (unfallen : History)
    (angelsFell humanEndWilled humansCreated : History → Prop)
    (noFall : ¬ angelsFell unfallen)
    (primaryEnd : humanEndWilled unfallen)
    (effectiveWill : ∀ h, humanEndWilled h → humansCreated h) :
    ¬ (∀ h, humansCreated h → angelsFell h) := by
  exact fun requiresFall => noFall (requiresFall unfallen (effectiveWill unfallen primaryEnd))

end Lombard
