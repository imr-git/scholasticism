import Scholasticism.Aquinas.MoralCircumstances

namespace Aquinas.CircumstancesAndTheirSubject

/-- I–II.7.1 arg. 1 and ad 1. The primary ground can remain after an aggravating feature has been removed. -/
theorem the_strength_added_by_a_circumstance_does_not_make_it_the_primary_ground_of_accusation {Case : Type}
    (plain aggravated : Case)
    (substance deceit charge : Case → Prop)
    (weight : Case → Nat)
    (sameKind : substance plain ∧ substance aggravated)
    (primaryGround : ∀ x, substance x → charge x)
    (difference : ¬ deceit plain ∧ deceit aggravated)
    (stronger : weight plain < weight aggravated) :
    (charge plain ∧ charge aggravated) ∧ weight plain < weight aggravated ∧ ¬ (∀ x, charge x → deceit x) := by
  have base := primaryGround plain sameKind.1
  exact ⟨⟨base, primaryGround aggravated sameKind.2⟩, stronger, fun all => difference.1 (all plain base)⟩

/-- I–II.7.1 s.c. Aristotle’s particulars provide a minor premise. A metaphysical classification supplies the major. -/
theorem a_particular_condition_of_this_act_falls_under_the_individuating_accidents {Act Condition : Type}
    (c : Condition)
    (a : Act)
    (circumstance particular individuates : Condition → Act → Prop)
    (givenC : circumstance c a)
    (aristotle : ∀ x y, circumstance x y → particular x y)
    (major : ∀ x y, particular x y → individuates x y) :
    particular c a ∧ individuates c a := by
  have h := aristotle c a givenC
  exact ⟨h, major c a h⟩

/-- I–II.7.1 co. The transfer from spatial proximity preserves two conditions. Bare exteriority also belongs to irrelevant occurrences. -/
theorem the_transferred_spatial_name_requires_both_exteriority_and_a_bearing_on_the_act {Act Condition : Type}
    (c distant : Condition)
    (a : Act)
    (circumstance touches essential accident : Condition → Act → Prop)
    (outside : ¬ essential c a)
    (ordered : touches c a)
    (irrelevant : ¬ essential distant a ∧ ¬ touches distant a)
    (nameRule : ∀ x y, circumstance x y ↔ touches x y ∧ ¬ essential x y)
    (category : ∀ x y, touches x y → ¬ essential x y → accident x y) :
    (circumstance c a ∧ accident c a) ∧ ¬ circumstance distant a ∧ ¬ (∀ x, ¬ essential x a → circumstance x a) := by
  have named := (nameRule c a).mpr ⟨ordered, outside⟩
  have classification := Aquinas.MoralCircumstances.circumstances_as_accidents circumstance touches essential accident a c (fun x y => (nameRule x y).mp) category named
  have excluded : ¬ circumstance distant a := fun h => irrelevant.2 ((nameRule distant a).mp h).1
  exact ⟨⟨named, classification⟩, excluded, fun all => excluded (all distant irrelevant.1)⟩

/-- The examples in I–II.7.1 ad 2–3 distinguish a subject from what it
    receives. The arrows below represent immediate reception. -/
inductive Term where
  | socrates | pale | musical | body | surface | color
  deriving DecidableEq

def receivedBy : Term → Term → Bool
  | .pale, .socrates | .musical, .socrates | .surface, .body | .color, .surface => true
  | _, _ => false

def sameImmediateSubject (x y : Term) : Prop :=
  ∃ s, receivedBy x s = true ∧ receivedBy y s = true

/-- I–II.7.1 arg. 2 and ad 2. Two accidents can coincide in Socrates
    without either accident inhering directly in the other. -/
theorem coincidence_in_one_subject_does_not_require_mutual_inherence :
    sameImmediateSubject .pale .musical ∧
    receivedBy .pale .musical = false ∧ receivedBy .musical .pale = false := by
  exact ⟨⟨.socrates, rfl, rfl⟩, rfl, rfl⟩

/-- I–II.7.1 arg. 3 and ad 3. A surface mediates the reception of
    color by a body. This ordered relation differs from co-inherence. -/
theorem a_mediating_surface_gives_an_order_absent_from_simple_coincidence :
    (∃ m, receivedBy .color m = true ∧ receivedBy m .body = true) ∧
    ¬ sameImmediateSubject .color .surface ∧ receivedBy .color .body = false := by
  refine ⟨⟨.surface, rfl, rfl⟩, ?_, rfl⟩
  rintro ⟨s, c, h⟩
  cases s <;> simp_all [receivedBy]

/-- I–II.7.1 ad 3. A person may occupy a place apart from this act. The mode of doing this act requires its exercise. -/
theorem a_personal_condition_and_the_manner_of_an_act_need_not_be_received_in_the_same_order {Time : Type}
    (before during : Time)
    (present acting manner : Time → Prop)
    (located : present before ∧ present during)
    (occurs : ¬ acting before ∧ acting during)
    (qualifiedAct : manner during)
    (mediated : ∀ t, manner t → acting t) :
    (present before ∧ ¬ manner before) ∧ (acting during ∧ manner during) ∧ ¬ (∀ t, present t → acting t) := by
  exact ⟨⟨located.1, fun m => occurs.1 (mediated before m)⟩,
    ⟨occurs.2, qualifiedAct⟩, fun all => occurs.1 (all before located.1)⟩

end Aquinas.CircumstancesAndTheirSubject
