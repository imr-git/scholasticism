import Scholasticism.Aquinas.ConcretePredication

namespace Aquinas.TheManWhoTodayBecameWhite

open Aquinas.ConcretePredication

/-- III.16.7 arg. 1, ad 1. The relative pronoun refers to the Son whose
descent is asserted. Fixing his identity rules out a new personal sonship. -/
theorem the_davidic_descent_of_the_relative_pronouns_referent_presupposes_the_same_son
    {P : Type} (referent son : P) (isSon fromDavid : P → Bool → Prop)
    (who : referent = son) (always : ∀ t, isSon son t) (descent : Begins (fromDavid referent)) :
    Begins (fromDavid son) ∧ (isSon referent true ∧ fromDavid referent true) ∧
    ¬ Begins (isSon referent) := by
  subst referent
  exact ⟨descent, ⟨always true, descent.2⟩, fun h => h.1 (always false)⟩

/-- III.16.7 co., ad 2. Augustine's two orders of composition both
begin. An absolute beginning of the person or of deity fails separately. -/
theorem the_two_orders_of_augustines_composition_leave_person_and_deity_without_beginning
    (human divine existsAt : Bool → Prop) (eternalDeity : ∀ t, divine t)
    (eternalSubject : ∀ t, existsAt t) (assumption : Begins human) :
    (Begins (fun t => human t ∧ divine t) ∧ Begins (fun t => divine t ∧ human t)) ∧
    (¬ Begins existsAt ∧ ¬ Begins divine) := by
  obtain ⟨forward, reverse, unchanged⟩ :=
    beginning_of_a_conjunction_and_beginning_of_deity_differ human divine eternalDeity assumption
  exact ⟨⟨forward, reverse⟩, fun h => h.1 (eternalSubject false), unchanged⟩

/-- III.16.7 arg. 3, s.c., ad 3. The equivalence of the two expressions
transports the truth value appropriate to each scope. An identification
of their personal and compositional readings would yield a contradiction. -/
theorem the_equivalence_of_deification_and_becoming_god_respects_the_scope_of_becoming
    (human divine : Bool → Prop) (personal composite : Prop)
    (forever : ∀ t, divine t) (assumption : Begins human)
    (personalMeaning : personal ↔ Begins divine)
    (compositeMeaning : composite ↔ Begins (fun t => human t ∧ divine t)) :
    composite ∧ ¬ personal ∧ ¬ (composite ↔ personal) := by
  obtain ⟨beginning, _, never⟩ :=
    beginning_of_a_conjunction_and_beginning_of_deity_differ human divine forever assumption
  have yes := compositeMeaning.mpr beginning
  have no := fun p => never (personalMeaning.mp p)
  exact ⟨yes, no, fun same => no (same.mp yes)⟩

/-- III.16.7 arg. 4, ad 4. Hold Socrates fixed and inspect his two
predicates yesterday and today. The counterexample has no Christological premise. -/
theorem socrates_can_today_become_white_without_the_white_thing_today_becoming_human :
    ∃ human white : Bool → Prop, human false ∧ human true ∧ white true ∧
      Begins white ∧ ¬ Begins human := by
  exact ⟨fun _ => True, fun t => t = true, trivial, trivial, rfl,
    ⟨Bool.noConfusion, rfl⟩, fun h => h.1 trivial⟩

/-- III.16.7 co. In the rival construction, becoming means entering
a symmetric relationship. It permits reversal even for distinct bearers. -/
theorem the_two_subjects_reading_reverses_the_new_relation_while_keeping_the_bearers_distinct
    {P : Type} (man word : P) (joined : Bool → P → P → Prop) (distinct : man ≠ word)
    (symmetric : ∀ t x y, joined t x y → joined t y x)
    (union : Begins (fun t => joined t man word)) :
    Begins (fun t => joined t word man) ∧ man ≠ word := by
  exact ⟨⟨fun h => union.1 (symmetric false word man h), symmetric true man word union.2⟩, distinct⟩

/-- III.16.7 co. The general reading quantifies over bearers. The further
premise that no bearer had been both before the assumption is needed
to pass from a change in this one bearer to a new existential truth. -/
theorem a_first_human_bearer_who_is_divine_makes_the_general_predication_new
    {P : Type} (word : P) (human divine : P → Bool → Prop)
    (earlier : ∀ p, human p false → ¬ divine p false)
    (forever : ∀ t, divine word t) (incarnate : human word true) :
    Begins (fun t => ∃ p, human p t ∧ divine p t) ∧ ¬ Begins (divine word) := by
  constructor
  · refine ⟨?_, ⟨word, incarnate, forever true⟩⟩
    rintro ⟨p, humanity, deity⟩
    exact earlier p humanity deity
  · exact fun h => h.1 (forever false)

end Aquinas.TheManWhoTodayBecameWhite
