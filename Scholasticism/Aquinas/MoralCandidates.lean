import Scholasticism.Aquinas.MoralLastEnd

namespace Aquinas.MoralCandidates

/-- A strictly instrumental good points beyond itself. Here the relation
describes subordination as an end, not every possible use of the good. -/
def Final {G : Type} (subordinate : G → G → Prop) (g : G) : Prop :=
  ∀ h, ¬ subordinate g h

/-- The range of a complete good extends to all objects of rational appetite. -/
def Adequate {G : Type} (desired : G → Prop) (supplies : G → G → Prop) (g : G) : Prop :=
  ∀ x, desired x → supplies g x

theorem unmet_desire_excludes {G : Type} {desired : G → Prop} {supplies : G → G → Prop}
    {g x} (want : desired x) (lacks : ¬ supplies g x) : ¬ Adequate desired supplies g :=
  fun h => lacks (h x want)

/-- I-II.2.1. Natural wealth sustains life. Money is exchangeable for
natural wealth and is sought on that account. -/
theorem wealth_instrumental {G : Type} (subordinate : G → G → Prop)
    (natural artificial : G → Prop) (life : G)
    (support : ∀ g, natural g → subordinate g life)
    (exchange : ∀ g, artificial g → ∃ n, natural n ∧ subordinate g n)
    {g} (wealth : natural g ∨ artificial g) : ¬ Final subordinate g := by
  intro last
  cases wealth with
  | inl n => exact last life (support g n)
  | inr money =>
    obtain ⟨n, _, hg⟩ := exchange g money
    exact last n hg

/-- I-II.2.2. An honor attests an excellence prior to the sign. -/
theorem honor_presupposes_excellence {G : Type} (attests prior : G → G → Prop)
    (honor excellence : G) (sign : attests honor excellence)
    (witness : ∀ s e, attests s e → prior e s) (strict : ∀ g, ¬ prior g g) :
    honor ≠ excellence := fun eq => strict excellence (eq ▸ witness honor excellence sign)

/-- I-II.2.3. Human praise can be false. A counterexample excludes the
identification of being praised with actually possessing perfect good. -/
theorem fame_can_misidentify {P : Type} (praised happy : P → Prop)
    (mistake : ∃ p, praised p ∧ ¬ happy p) :
    ¬ (∀ p, praised p ↔ happy p) := by
  obtain ⟨p, fame, lacks⟩ := mistake
  exact fun same => lacks ((same p).mp fame)

/-- I-II.2.4. The same capacity admits bad use. Perfect human good
cannot of itself issue in evil. -/
theorem power_admits_misuse {G Act : Type} (issues : G → Act → Prop) (evil : Act → Prop)
    (power perfectGood : G) (misuse : ∃ a, issues power a ∧ evil a)
    (perfect : ∀ a, issues perfectGood a → ¬ evil a) : power ≠ perfectGood := by
  obtain ⟨a, issued, harm⟩ := misuse
  exact fun eq => perfect a (eq ▸ issued) harm

/-- I-II.2.5. A bodily good supports some operation of the soul as its
instrument. In that respect it is further ordered. -/
theorem bodily_goods_instrumental {G : Type} (subordinate : G → G → Prop)
    (bodily operation : G → Prop)
    (instruments : ∀ b, bodily b → ∃ o, operation o ∧ subordinate b o)
    {b} (body : bodily b) : ¬ Final subordinate b := by
  obtain ⟨o, _, ho⟩ := instruments b body
  exact fun last => last o ho

/-- I-II.2.6. Even delight in the perfect good follows possession of it
as a proper accident. This argument concerns the essence of happiness. -/
theorem delight_follows_possession {G : Type} (follows : G → G → Prop)
    (delight possession : G) (consequence : follows delight possession)
    (asymmetry : ∀ x y, follows x y → ¬ follows y x) : delight ≠ possession := by
  intro eq
  subst delight
  exact asymmetry possession possession consequence consequence

/-- I-II.2.7. A good inhering in the soul is a participated, particular
good. One good left outside its range suffices to exclude adequacy. -/
theorem particular_soul_good_inadequate {G : Type} (desired inherent participated : G → Prop)
    (supplies : G → G → Prop) (participation : ∀ g, inherent g → participated g)
    (limited : ∀ g, participated g → ∃ x, desired x ∧ ¬ supplies g x)
    {g} (soul : inherent g) : ¬ Adequate desired supplies g := by
  obtain ⟨x, hx, lacks⟩ := limited g (participation g soul)
  exact unmet_desire_excludes hx lacks

/-- I-II.2.8. Created goodness is received and consequently restricted.
Together with the creator/creature division this identifies the only
possible object of complete happiness. -/
theorem only_god_adequate {G : Type} (desired created participated : G → Prop)
    (supplies : G → G → Prop) (god : G) (division : ∀ g, g = god ∨ created g)
    (receives : ∀ g, created g → participated g)
    (limited : ∀ g, participated g → ∃ x, desired x ∧ ¬ supplies g x)
    {g} (complete : Adequate desired supplies g) : g = god := by
  cases division g with
  | inl same => exact same
  | inr creature =>
    obtain ⟨x, want, lacks⟩ := limited g (receives g creature)
    exact (unmet_desire_excludes want lacks complete).elim

end Aquinas.MoralCandidates
