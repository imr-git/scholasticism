import Scholasticism.Aquinas.MoralHabitSubjects
import Scholasticism.Aquinas.MoralEssenceOfGrace

namespace Aquinas.TheColorOfASurfaceAndTheGraceOfASoul

/-- The form completing human nature provides the term of a bodily disposition.
An irreflexive ordering blocks an inference that the soul must be prepared to
receive itself simply because it completes the human. -/
theorem being_the_form_toward_which_the_body_is_disposed_does_not_make_the_soul_its_own_recipient
    {S : Type} (toward : S → S → Prop) (body soul : S) (disposition : toward body soul)
    (asOther : ∀ s, ¬ toward s s) : body ≠ soul ∧ ¬ toward soul soul := by
  exact ⟨fun e => asOther soul (e ▸ disposition), asOther soul⟩

/-- The promise in 2 Peter concerns participation. In the interpretation
developed in I–II.110.4, grace is the principle of this life, with the
supernatural virtues subsequently perfecting powers for its operations. -/
theorem participation_and_the_priority_of_supernatural_life_locate_grace_before_its_operative_virtues
    {H S : Type} (subject : H → S) (sharesLife sourceOfLife : H → Prop)
    (beforePowers : S → Prop) (grace virtue : H) (essence : S)
    (share : sharesLife grace) (reading : ∀ h, sharesLife h → sourceOfLife h)
    (order : ∀ h, sourceOfLife h → beforePowers (subject h))
    (location : ∀ s, beforePowers s → s = essence) (faculty : subject virtue ≠ essence) :
    subject grace = essence ∧ subject grace ≠ subject virtue ∧ grace ≠ virtue := by
  have g := MoralEssenceOfGrace.priority_to_the_powers_locates_grace_in_the_souls_essence
    subject beforePowers essence grace (order grace (reading grace share)) location
  have d : subject grace ≠ subject virtue := fun e => faculty (e.symm.trans g)
  exact ⟨g, d, fun e => d (congrArg subject e)⟩

/-- Second Peter addresses hearers through a promise. Even when one addressee
has come to share in what was promised, the address as such entails neither
present participation for everyone nor an anatomical or metaphysical locus. -/
theorem a_shared_promise_can_reach_someone_who_has_yet_to_participate :
    ∃ promised participates : Bool → Prop, (∀ b, promised b) ∧
      participates true ∧ ¬ participates false ∧ ¬ (∀ b, promised b → participates b) := by
  exact ⟨fun _ => True, fun b => b = true, fun _ => True.intro, rfl,
    Bool.noConfusion, fun h => Bool.noConfusion (h false True.intro)⟩

/-- The distinct proximate subjects of intellectual wisdom and temperance
follow on Aristotle's assignment to the rational and the obedient appetitive
parts, with a premise distinguishing these parts in the relevant respect. -/
theorem the_distribution_of_wisdom_and_temperance_requires_distinct_proximate_subjects
    {H P : Type} (operative : H → Prop) (proximate power rational : P → Prop)
    (inSubject : H → P → Prop) (wisdom temperance : H) (w : operative wisdom) (t : operative temperance)
    (principle : ∀ h, operative h → ∃ p, proximate p ∧ inSubject h p) (faculty : ∀ p, proximate p → power p)
    (intellectual : ∀ p, inSubject wisdom p → rational p) (appetitive : ∀ p, inSubject temperance p → ¬ rational p) :
    ∃ p q, power p ∧ power q ∧ inSubject wisdom p ∧ inSubject temperance q ∧ p ≠ q := by
  obtain ⟨p, pw, hw⟩ := MoralHabitSubjects.operative_habits_in_powers_of_soul
    operative proximate power inSubject wisdom w principle faculty
  obtain ⟨q, pq, ht⟩ := MoralHabitSubjects.operative_habits_in_powers_of_soul
    operative proximate power inSubject temperance t principle faculty
  exact ⟨p,q,pw,pq,hw,ht,fun e => appetitive q ht (e ▸ intellectual p hw)⟩

/-- To bear a color by having a surface is to bear two ordered accidents in
one subject. The surface need not be a further substance bearing the color. -/
theorem a_body_can_bear_color_through_a_surface_while_no_accident_is_a_subject_in_its_own_right
    {S A : Type} (bears : S → A → Prop) (depends : A → A → Prop) (selfSubsisting : A → Prop)
    (body : S) (surface color : A) (c : bears body color) (onSurface : depends color surface)
    (ground : ∀ s x y, bears s x → depends x y → bears s y) (accidental : ∀ a, ¬ selfSubsisting a) :
    (∃ s, bears s surface ∧ bears s color ∧ depends color surface) ∧ ¬ selfSubsisting surface := by
  exact ⟨⟨body,ground body color surface c onSurface,c,onSurface⟩,accidental surface⟩

/-- An alternative reply distinguishes the order of perfection from generation
in one learner. Actual knowledge precedes mere capacity in perfection, while
that same learner can possess the capacity earlier in time. -/
theorem the_learners_capacity_and_completed_knowledge_can_have_opposite_orders :
    let acquired : Bool → Nat := fun complete => if complete then 1 else 0
    let degree : Bool → Nat := fun complete => if complete then 2 else 1
    acquired false < acquired true ∧ degree false < degree true ∧
      ¬ (∀ a b, degree b < degree a → acquired a < acquired b) := by
  exact ⟨by decide, by decide, fun h => (by decide : ¬ (1 < 0)) (h true false (by decide))⟩

/-- The first reply to the ordering objection distinguishes a disposition
measured by nature from the operative perfection of a faculty. In this
latter case the faculty supplies the subject presupposed by the habit. -/
theorem the_priority_of_nature_in_the_order_to_operation_does_not_put_each_operative_habit_before_its_power
    {S : Type} (earlier : S → S → Prop) (nature power habit : S)
    (principle : earlier nature power) (subject : earlier power habit)
    (trans : ∀ a b c, earlier a b → earlier b c → earlier a c) (irr : ∀ a, ¬ earlier a a) :
    earlier nature habit ∧ ¬ earlier habit power := by
  exact ⟨trans nature power habit principle subject, fun e => irr power (trans power habit power subject e)⟩

/-- Two readings agree on which hearers participate but assign different
subjects to grace. To select essence rather than faculty requires evidence
beyond the extension of the participation predicate. -/
theorem agreement_about_who_participates_does_not_determine_the_subject_of_grace :
    ∃ participants : Bool → Bool → Prop, ∃ locus : Bool → Bool,
      participants true true ∧ ¬ participants true false ∧ locus true ≠ locus false ∧
      ¬ (∀ a b, (∀ p, participants a p ↔ participants b p) → locus a = locus b) := by
  exact ⟨fun _ p => p = true, fun isEssential => isEssential, rfl, Bool.noConfusion, Bool.noConfusion,
    fun h => Bool.noConfusion (h true false (fun _ => Iff.rfl))⟩

end Aquinas.TheColorOfASurfaceAndTheGraceOfASoul

