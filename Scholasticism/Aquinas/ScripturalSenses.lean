import Scholasticism.Aquinas.SacredDoctrine

namespace Aquinas.ScripturalSenses

/-- I.1.9. Hosea describes God speaking by likenesses through the prophets.
    Given the definition of metaphor and the status of that teaching, the
    passage witnesses a metaphor within sacred teaching. -/
theorem prophetic_speech_supplies_an_instance_of_metaphorical_teaching {W : Type}
    (prophetic byLikeness metaphor sacred : W → Prop) (hosea : ∃ w, prophetic w ∧ byLikeness w)
    (figure : ∀ w, byLikeness w → metaphor w) (authority : ∀ w, prophetic w → sacred w) :
    ∃ w, sacred w ∧ metaphor w := by
  obtain ⟨w, prophet, likeness⟩ := hosea
  exact ⟨w, authority w prophet, figure w likeness⟩

/-- I.1.9 arg. 1 and ad 1. A device common to poetry and sacred instruction
    does not force their ends to coincide. -/
theorem one_figure_can_serve_two_distinct_ends {D E F : Type}
    (poetry doctrine : D) (delight instruction : E) (figure : F)
    (uses : D → F → Prop) (purpose : D → F → E) (poet : uses poetry figure)
    (teacher : uses doctrine figure) (one : purpose poetry figure = delight)
    (two : purpose doctrine figure = instruction) (distinct : delight ≠ instruction) :
    (∃ f, uses poetry f ∧ uses doctrine f) ∧ purpose poetry figure ≠ purpose doctrine figure :=
  ⟨⟨figure, poet, teacher⟩, fun eq => distinct (one.symm.trans (eq.trans two))⟩

/-- I.1.9 co. The appropriateness of a particular image for beginners
    follows from the general teaching theorem plus a pedagogical premise
    about their ability to learn from an apt image. -/
theorem a_beginner_can_be_taught_through_an_apt_image {T I : Type}
    (spiritual : T → Prop) (sensible : I → Prop) (represents apt teachesBeginner : I → T → Prop)
    (images : ∀ t, spiritual t → ∃ i, sensible i ∧ represents i t)
    (learning : ∀ i t, sensible i → represents i t → apt i t)
    (accessible : ∀ i t, apt i t → teachesBeginner i t) :
    ∀ t, spiritual t → ∃ i, represents i t ∧ teachesBeginner i t := by
  intro t ht
  obtain ⟨i, repr, fit⟩ := Aquinas.SacredDoctrine.teaching_by_sensible_likeness
    spiritual sensible represents apt images learning t ht
  exact ⟨i, repr, accessible i t fit⟩

/-- I.1.9 arg. 2 and ad 2. The same truth may be veiled in one passage
    and expressed openly in another. Local obscurity does not imply that
    Scripture withholds every open expression of that truth. -/
theorem local_obscurity_is_compatible_with_open_instruction_elsewhere {W T : Type}
    (veiled clear : W → T → Prop) (w : W) (t : T) (figure : veiled w t)
    (otherPlace : ∀ p x, veiled p x → ∃ q, clear q x) (obscureHere : ¬ clear w t) :
    ∃ q, q ≠ w ∧ clear q t := by
  obtain ⟨q, plain⟩ := otherPlace w t figure
  exact ⟨q, fun eq => obscureHere (eq ▸ plain), plain⟩

/-- I.1.9 arg. 3 and ad 3. The preferred image may have lower bodily
    dignity while scoring higher on all three pedagogical grounds in the reply. -/
theorem the_lowly_image_can_better_mark_divine_transcendence {I : Type}
    (low noble : I) (rank : I → Nat) (blocksBodilyError marksDistance veils : I → Prop)
    (apt : I → Prop) (lower : rank low < rank noble) (first : blocksBodilyError low)
    (second : marksDistance low) (third : veils low)
    (criterion : ∀ i, blocksBodilyError i → marksDistance i → veils i → apt i) :
    apt low ∧ ¬ (∀ i, apt i → rank noble ≤ rank i) :=
  ⟨criterion low first second third, fun all => Nat.not_le_of_lt lower (all low (criterion low first second third))⟩

/-- I.1.10. Two spiritual readings can branch from a single literal event.
    Construct them, recover a literal referent by the foundation theorem,
    and use uniqueness to identify it. -/
theorem two_spiritual_readings_can_share_one_literal_event {W T : Type}
    (literal : W → T → Prop) (figures : T → T → Prop) (w : W) (event p q : T)
    (history : literal w event) (unique : ∀ x, literal w x → x = event)
    (one : figures event p) (two : figures event q) (distinct : p ≠ q) :
    (∃ x, literal w x ∧ x = event) ∧
    (∃ a b, a ≠ b ∧ Aquinas.SacredDoctrine.spiritualSense literal figures w a ∧
      Aquinas.SacredDoctrine.spiritualSense literal figures w b) := by
  have a : Aquinas.SacredDoctrine.spiritualSense literal figures w p := ⟨event, history, one⟩
  obtain ⟨x, hx⟩ := Aquinas.SacredDoctrine.spiritual_sense_requires_literal a
  exact ⟨⟨x, hx, unique x hx⟩, ⟨p, q, distinct, a, ⟨event, history, two⟩⟩⟩

inductive SpiritualUse where | oldToNew | christToConduct | newToGlory deriving DecidableEq
inductive Reading where | history | allegory | moral | anagogy deriving DecidableEq
inductive LiteralTask where | report | giveCause | reconcile
inductive HughsReading where | historical | allegorical | tropological deriving DecidableEq

def useAsReading : SpiritualUse → Reading
  | .oldToNew => .allegory
  | .christToConduct => .moral
  | .newToGlory => .anagogy

def augustinianAllegory (r : Reading) : Prop := r ≠ .history
def augustinianLiteral (_ : LiteralTask) : Reading := .history

def hugh : Reading → HughsReading
  | .history => .historical
  | .moral => .tropological
  | .allegory | .anagogy => .allegorical

/-- I.1.10 co., ad 2. Translate between the taxonomies by the direction in
    which a thing signifies. Augustine groups three spiritual uses, while
    Hugh groups allegory and anagogy and preserves a distinct moral use. -/
theorem the_three_spiritual_uses_explain_the_two_shorter_classifications :
    (∀ u, augustinianAllegory (useAsReading u)) ∧
    (∀ treatment, augustinianLiteral treatment = .history) ∧
    hugh (useAsReading .oldToNew) = hugh (useAsReading .newToGlory) ∧
    hugh (useAsReading .christToConduct) ≠ hugh (useAsReading .newToGlory) := by
  refine ⟨?_, fun _ => rfl, rfl, by decide⟩
  intro u
  cases u <;> simp [augustinianAllegory, useAsReading]

/-- I.1.10 co. Authorial intention also leaves room for several literal
    readings. Simultaneous understanding permits multiple intended readings
    but entails their presence only given actual intention for this wording. -/
theorem several_intended_readings_can_belong_to_one_letter {W T : Type}
    (w : W) (p q : T) (intends literal : W → T → Prop) (distinct : p ≠ q)
    (first : intends w p) (second : intends w q) (meaning : ∀ a t, intends a t → literal a t) :
    ¬ ∀ x y, literal w x → literal w y → x = y :=
  fun unique => distinct (unique p q (meaning w p first) (meaning w q second))

/-- I.1.10 ad 1. A necessary teaching reached by a figure still has a
    literal ground somewhere in Scripture. If the present passage does
    not state it plainly, the ground must be another passage. -/
theorem a_truth_needed_for_faith_has_a_literal_ground_elsewhere {W T : Type}
    (w : W) (t : T) (necessary : T → Prop) (spiritual plain argumentFrom : W → T → Prop)
    (need : necessary t) (here : spiritual w t) (indirect : ¬ plain w t)
    (ground : ∀ v x, necessary x → spiritual v x → ∃ p, plain p x)
    (warrant : ∀ p x, plain p x → argumentFrom p x) :
    ∃ p, p ≠ w ∧ plain p t ∧ argumentFrom p t := by
  obtain ⟨p, hp⟩ := ground w t need here
  exact ⟨p, fun eq => indirect (eq ▸ hp), hp, warrant p t hp⟩

/-- I.1.10 arg. 3 and ad 3. The literal sense of the parabolic expression
    is what the author signifies through it. The corporeal image is not
    thereby predicated of God. -/
theorem the_arm_signifies_operative_power_in_the_literal_sense {W T : Type}
    (arm : W) (power limb : T) (intended : W → T) (literal : W → T → Prop)
    (figure : intended arm = power) (interpret : ∀ w t, literal w t ↔ intended w = t)
    (different : power ≠ limb) : literal arm power ∧ ¬ literal arm limb :=
  ⟨(interpret arm power).2 figure, fun hl => different (figure.symm.trans ((interpret arm limb).1 hl))⟩

end Aquinas.ScripturalSenses
