import Scholasticism.Aquinas.FullnessOfGrace

namespace Aquinas.HeadAndMembers

/-- III.8.1. The three respects of the head analogy have separate grounds:
    nearness, fullness, and causal direction. The paired fullness lemma from
    III.7.9 supplies the degree and range of the created grace. -/
theorem priority_fullness_and_direction {Member Effect : Type}
    (christ : Member) (near degree : Member → Nat) (realized : Effect → Prop)
    (fromSource : Member → Effect → Prop) (governs : Member → Member → Prop)
    (order : ∀ m, near m ≤ near christ) (influx : ∀ x y, near x ≤ near y → degree x ≤ degree y)
    (range : ∀ e, realized e → fromSource christ e) (direction : ∀ m, governs christ m) :
    (∀ m, near m ≤ near christ ∧ degree m ≤ degree christ ∧ governs christ m) ∧
      (∀ e, realized e → fromSource christ e) := by
  obtain ⟨maximum, scope⟩ :=
    Aquinas.FullnessOfGrace.two_dimensions_of_fullness christ near degree realized fromSource order influx range
  exact ⟨fun m => ⟨order m, maximum m, direction m⟩, scope⟩

/-- III.8.1 ad 2. A household head may answer to a civic head. The natural
    image does not transfer the absence of a superior for an anatomical head. -/
theorem nested_communities_admit_nested_headship :
    ∃ (leads : Nat → Nat → Prop), leads 0 1 ∧ leads 1 2 ∧ ¬ leads 1 0 :=
  ⟨fun a b => a+1 = b, rfl, rfl, by decide⟩

/-- III.8.2. Two routes from soul to body: direction of bodily acts as
    instruments of justice, and the future bodily effect of the soul's glory.
    Neither requires identifying bodily operation and bodily glorification. -/
theorem instruments_of_justice_and_communication_of_glory {Person Act : Type}
    (just glorified bodilyLife : Person → Prop) (uses serves : Person → Act → Prop)
    (movement : ∀ p a, just p → uses p a → serves p a) (overflow : ∀ p, glorified p → bodilyLife p)
    (p : Person) (j : just p) : (∀ a, uses p a → serves p a) ∧ (glorified p → bodilyLife p) :=
  ⟨fun a => movement p a j, overflow p⟩

inductive Grade where | glory | charity | faith | laterActual | neverActual
  deriving DecidableEq

def actual : Grade → Bool
  | .glory | .charity | .faith => true
  | .laterActual | .neverActual => false

def eventuallyActual : Grade → Bool
  | .neverActual => false
  | _ => true

/-- III.8.3. The three actual grades belong to the wider class of people
    united at some time. There are potential members who will become actual
    and potential members who never will. The latter lose even potential
    membership after earthly life, on the account being interpreted. -/
theorem present_potential_and_eventual_membership :
    (∀ g, actual g = true → eventuallyActual g = true) ∧
    (actual .laterActual = false ∧ eventuallyActual .laterActual = true) ∧
    (actual .neverActual = false ∧ eventuallyActual .neverActual = false) := by
  refine ⟨?_, ⟨rfl,rfl⟩,rfl,rfl⟩
  intro g
  cases g <;> decide

theorem earthly_possibility_can_expire_without_becoming_actual :
    ∃ (possible joined : Bool → Prop), possible false ∧ ¬ possible true ∧
      (∀ t, ¬ joined t) ∧ (∀ t, joined t → possible t) :=
  ⟨fun after => after = false, fun _ => False, rfl, Bool.noConfusion, fun _ => id,
    fun _ h => h.elim⟩

/-- III.8.4. Shared orientation to fruition places both kinds in the
    community. The condition for Christ to govern that community then
    applies to angels as well as to humans, despite their different natures. -/
theorem different_natures_can_share_one_end_and_head {Being End : Type}
    (human angel : Being → Prop) (endOf : Being → End) (fruition : End)
    (member headed : Being → Prop) (destiny : ∀ b, human b ∨ angel b → endOf b = fruition)
    (ordered : ∀ b, endOf b = fruition → member b) (oneHead : ∀ b, member b → headed b) :
    (∀ b, human b → headed b) ∧ (∀ b, angel b → headed b) :=
  ⟨fun b h => oneHead b (ordered b (destiny b (Or.inl h))),
    fun b a => oneHead b (ordered b (destiny b (Or.inr a)))⟩

/-- III.8.5. The principle of an outward act is the actuality possessed by
    its agent. Eminence explains when it extends beyond the agent. The two
    roles can therefore be witnessed by the same individual habit. -/
theorem one_habit_with_personal_and_communicative_effects {Gift Member : Type}
    (g : Gift) (perfects eminent : Gift → Prop) (gives : Gift → Member → Prop)
    (own : perfects g) (full : eminent g)
    (spread : ∀ h, perfects h → eminent h → ∀ m, gives h m) :
    ∃ one, one = g ∧ perfects one ∧ ∀ m, gives one m :=
  ⟨g, rfl, own, spread g own full⟩

/-- III.8.6. Jurisdiction bounded in time is enough to refute the
    unrestricted scope claimed of the one who gives grace interiorly. -/
theorem delegated_office_and_interior_influence :
    ∃ (governs : Bool → Bool → Prop) (givesWithin : Bool → Prop),
      (∀ t, governs true t) ∧ governs false false ∧ ¬ governs false true ∧
      givesWithin true ∧ ¬ givesWithin false :=
  ⟨fun principal t => principal = true ∨ t = false, fun principal => principal = true,
    fun _ => Or.inl rfl, Or.inr rfl, fun h => h.elim Bool.noConfusion Bool.noConfusion,
    rfl, Bool.noConfusion⟩

/-- III.8.7 ad 2–3. A shared orientation can unite differently motivated
    acts. It is not necessary to posit a new suggestion for each imitator. -/
theorem imitation_without_an_individual_suggestion :
    ∃ (imitates prompted : Bool → Prop) (objectOfChoice : Bool → Bool),
      (∀ p, imitates p) ∧ prompted true ∧ ¬ prompted false ∧
      objectOfChoice true ≠ objectOfChoice false :=
  ⟨fun _ => True, fun p => p = true, id, fun _ => True.intro, rfl, Bool.noConfusion, Bool.noConfusion⟩

/-- III.8.8. A late figure may exceed all earlier figures in the bad
    quality, while historical agents cannot have been induced by him.
    The failure of efficient priority leaves the comparison of degree open. -/
theorem culmination_can_follow_those_it_exceeds :
    ∃ (date degree : Bool → Nat) (induces : Bool → Bool → Prop),
      (∀ p, degree p ≤ degree true) ∧ degree false < degree true ∧
      date false < date true ∧ ¬ induces true false ∧
      (∀ p q, induces p q → date p ≤ date q) := by
  let index := fun late : Bool => if late then 1 else 0
  refine ⟨index,index,fun p q => index p < index q,?_,by decide,by decide,by decide,?_⟩
  · intro p
    cases p <;> simp [index]
  · exact fun _ _ h => Nat.le_of_lt h

end Aquinas.HeadAndMembers
