import Scholasticism.Aquinas.MoralVirtuesInGlory
import Scholasticism.Aquinas.VitalPowers

namespace Aquinas.TheJusticeThatRemainsAndThePowersRestored

/-- I-II.67.1 arg. 1 and ad 1. Equating two conditions of life with
respect to marriage is silent on other respects. This is a countermodel
to the unrestricted transfer used to get from likeness to an angel to the
absence of every moral disposition. -/
theorem agreement_about_marriage_does_not_transfer_every_predicate :
    ∃ (marries bearsDisposition : Bool → Prop),
      (¬ marries true ∧ ¬ marries false) ∧
      bearsDisposition true ∧ ¬ bearsDisposition false :=
  ⟨fun _ => False, (· = true), ⟨id, id⟩, rfl, Bool.noConfusion⟩

/-- I-II.67.1 arg. 2, co., ad 2. The end of the active works noted by
Gregory eliminates their occasions. The asserted steadfast adherence to
God supplies a different exercise of the rational order of fortitude. -/
theorem losing_the_occasions_of_mortal_courage_leaves_room_for_steadfast_adherence
    {P : Type} (adheres ordered inDanger facesDanger : P → Prop) (p : P)
    (steadfast : adheres p) (rule : ∀ x, adheres x → ordered x) (peace : ¬ inDanger p)
    (occasion : ∀ x, facesDanger x → inDanger x) :
    (ordered p ∧ ¬ facesDanger p) ∧ ¬ (∀ x, ordered x → facesDanger x) := by
  obtain ⟨form, safe⟩ := MoralVirtuesInGlory.formal_rational_order_can_persist_without_earthly_struggle
    adheres ordered inDanger p steadfast rule peace
  have inactive : ¬ facesDanger p := fun act => safe (occasion p act)
  exact ⟨⟨form, inactive⟩, fun all => inactive (all p form)⟩

/-- I-II.67.1 co. Augustine considers the four Godward acts. The
conditions on preference and delight concern all goods or defects.
Excluding earthly occasions does not make the positive act of adherence
or subjection disappear. -/
theorem adherence_and_subjection_can_remain_when_no_lesser_good_rivals_God
    {Good : Type} (god : Good) (created harmful pleases : Good → Prop)
    (rank : Good → Nat) (adheres submits : Prop)
    (highest : ∀ x, created x → rank x < rank god)
    (temperate : ∀ x, pleases x → ¬ harmful x) (fortitude : adheres) (justice : submits) :
    (¬ ∃ x, created x ∧ rank god ≤ rank x) ∧ adheres ∧
      (¬ ∃ x, harmful x ∧ pleases x) ∧ submits :=
  ⟨fun ⟨x, creature, rival⟩ => Nat.not_le_of_lt (highest x creature) rival, fortitude,
    fun ⟨x, defect, delight⟩ => temperate x delight defect, justice⟩

/-- I-II.67.1 s.c., co., ad 3. Justice has two grounds of continuity.
The will persists through separation and reunion, and its submission to
its superior provides a recognizable act in both states. -/
theorem a_persisting_will_can_exercise_justice_before_and_after_reunion
    {S : Type} (willSubsists submits actuallyJust paysDebt : S → Prop)
    (apart reunited : S) (will : willSubsists apart ∧ willSubsists reunited)
    (due : submits apart ∧ submits reunited)
    (form : ∀ s, willSubsists s → submits s → actuallyJust s)
    (noAccounts : ¬ paysDebt apart) :
    (actuallyJust apart ∧ actuallyJust reunited) ∧ ¬ (∀ s, actuallyJust s → paysDebt s) := by
  have earlier := form apart will.1 due.1
  exact ⟨⟨earlier, form reunited will.2 due.2⟩, fun all => noAccounts (all apart earlier)⟩

/-- I-II.67.1 arg. 3 and ad 3. A habit whose subject is a sensitive
power requires that power to be actual in order to be present there in
act. Its seminal persistence has another ground, in reason and will. -/
theorem loss_of_an_organic_subject_leaves_a_sensitive_virtue_in_its_root
    {P S : Type} (power : P) (compound soul : S) (subjectOf rootOf : P → S)
    (survives : S → Prop) (actual rooted hasHabit habitInRoot : P → Prop)
    (subject : subjectOf power = compound) (origin : rootOf power = soul)
    (death : ¬ survives compound) (life : survives soul)
    (inheres : ∀ p, actual p → survives (subjectOf p))
    (root : ∀ p, survives (rootOf p) → rooted p)
    (habitRequires : ∀ p, hasHabit p → actual p) (seed : rooted power → habitInRoot power) :
    (rooted power ∧ habitInRoot power) ∧ ¬ hasHabit power := by
  obtain ⟨inactive, retained⟩ := Prima.a_sensory_power_remains_in_its_root_after_separation
    P S power compound soul subjectOf rootOf survives actual rooted subject origin death life inheres root
  exact ⟨⟨retained, seed retained⟩, fun held => inactive (habitRequires power held)⟩

/-- I-II.67.1 ad 3. Distinguish the two states after death. Reunion
restores organic powers, and here Aquinas additionally stipulates their
perfect obedience to reason. Those premises support possible exercise of
courage and temperance in the reunited state. -/
theorem restored_powers_and_obedience_allow_their_virtues_in_the_reunited_state
    {F : Type} (irascible concupiscible : F) (restored obeys apt : F → Prop)
    (organs : restored irascible ∧ restored concupiscible)
    (order : obeys irascible ∧ obeys concupiscible)
    (seat : ∀ p, restored p → obeys p → apt p) :
    apt irascible ∧ apt concupiscible :=
  ⟨seat irascible organs.1 order.1, seat concupiscible organs.2 order.2⟩

end Aquinas.TheJusticeThatRemainsAndThePowersRestored
