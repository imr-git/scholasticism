import Scholasticism.Aquinas.MoralVirtueMean

namespace Aquinas.MoralVirtueConnection

/-- I-II.65.1. Prudence is required for perfect choice and requires right ends throughout its practical domain. -/
theorem perfect_moral_virtues_are_connected_through_prudence
    {A V : Type}
    (hasPerfect rightEnd : A → V → Prop)
    (prudent : A → Prop)
    (agent : A)
    (v : V)
    (present : hasPerfect agent v)
    (choice : ∀ x u, hasPerfect x u → prudent x)
    (principles : ∀ x, prudent x → ∀ u, rightEnd x u)
    (formation : ∀ x u, prudent x → rightEnd x u → hasPerfect x u) :
    ∀ u, hasPerfect agent u := by
  have p := choice agent v present
  exact fun u => formation agent u p (principles agent p u)

/-- I-II.65.2. Infused moral virtue requires prudence ordered to the ultimate end whose rectitude is given by charity. -/
theorem the_completely_virtuous_end_requires_charity
    {A : Type}
    (infusedMoral infusedPrudence rightUltimate charity : A → Prop)
    (a : A)
    (virtue : infusedMoral a)
    (choice : ∀ x, infusedMoral x → infusedPrudence x)
    (principles : ∀ x, infusedPrudence x → rightUltimate x)
    (love : ∀ x, rightUltimate x → charity x) :
    charity a := love a (principles a (choice a virtue))

/-- I-II.65.3. Divine provision grants dispositions for each kind of operation required by the orientation of charity. -/
theorem charity_is_accompanied_by_operative_habits
    {A W H : Type}
    (charity : A → Prop)
    (ordered : A → W → Prop)
    (equipped : A → W → H → Prop)
    (a : A)
    (gift : charity a)
    (scopeOfLove : ∀ x, charity x → ∀ w, ordered x w)
    (provision : ∀ x w, ordered x w → ∃ h, equipped x w h) :
    ∀ w, ∃ h, equipped a w h := fun w => provision a w (scopeOfLove a gift w)

/-- I-II.65.4. Assent can be present without the right voluntary use required by fully formed faith. -/
theorem unformed_faith_lacks_the_perfection_of_virtue
    {A : Type}
    (assents charity rightlyWills formed : A → Prop)
    (a : A)
    (belief : assents a)
    (unformed : ¬ charity a)
    (form : ∀ x, formed x → rightlyWills x)
    (will : ∀ x, rightlyWills x → charity x) :
    assents a ∧ ¬ formed a := ⟨belief, fun f => unformed (will a (form a f))⟩

/-- I-II.65.5. Friendship entails accepting and expecting participation in divine fellowship in the condition of the wayfarer. -/
theorem friendship_with_god_presupposes_faith_and_hope_in_this_life
    {A : Type}
    (charity fellowship believes hopes : A → Prop)
    (wayfarer : A)
    (love : charity wayfarer)
    (friendship : ∀ x, charity x → fellowship x)
    (acknowledged : ∀ x, fellowship x → believes x)
    (expected : ∀ x, fellowship x → hopes x) :
    believes wayfarer ∧ hopes wayfarer := ⟨acknowledged wayfarer (friendship wayfarer love), expected wayfarer (friendship wayfarer love)⟩

end Aquinas.MoralVirtueConnection
