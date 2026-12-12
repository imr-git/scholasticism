import Scholasticism.Aquinas.TwoOrdersOfEndsAndTheNeedForCharity

namespace Aquinas.VoluntaryAssentAndHopeOfFutureMerits

/-- I-II.65.4 arg. 1 and ad 1. A higher rank does not transmit a lower
habit's conditions of existence. The model retains the dependence of
infused moral virtue on charity while allowing an initial assent. -/
theorem the_rank_of_faith_does_not_transfer_the_conditions_of_infused_prudence :
    ∃ (holds : Bool → Prop) (rank : Bool → Nat) (charity : Prop),
      rank false < rank true ∧ (holds false → charity) ∧ holds true ∧ ¬ charity := by
  refine ⟨(· = true),fun v => if v then 1 else 0,False,?_,?_,rfl,id⟩
  · decide
  · intro impossible
    cases impossible

/-- I-II.65.4 arg. 2, co., ad 2. The Tractate on John supplies voluntariness;
the perfection of this movement of will is a further condition of formed faith. -/
theorem augustines_voluntary_believer_can_assent_without_the_perfection_of_the_will
    {P : Type} (assents voluntary rightlyWills charity formed : P → Prop) (person : P)
    (belief : assents person) (willing : ∀ p, assents p → voluntary p)
    (absence : ¬ charity person) (form : ∀ p, formed p → rightlyWills p)
    (love : ∀ p, rightlyWills p → charity p) :
    voluntary person ∧ assents person ∧ ¬ formed person :=
  ⟨willing person belief,
    MoralVirtueConnection.unformed_faith_lacks_the_perfection_of_virtue
      assents charity rightlyWills formed person belief absence form love⟩

/-- I-II.65.4 s.c. The genealogy gloss gives the order of generation.
A stage after one habit appears and before its successor appears witnesses
separability, even if charity is first in perfection. -/
theorem distinct_stages_in_the_generation_of_faith_hope_and_charity_allow_an_unformed_interval
    {V : Type} (faith hope charity : V) (onset : V → Nat) (better : V → V → Prop)
    (first : onset faith < onset hope) (second : onset hope < onset charity)
    (perfection : better charity faith ∧ better charity hope) :
    (onset faith < onset charity ∧ better charity faith ∧ better charity hope) ∧
      (∃ t, onset faith ≤ t ∧ t < onset hope) ∧ (∃ t, onset hope ≤ t ∧ t < onset charity) := by
  have order := MoralTheologicalVirtues.generation_and_perfection_have_different_orders
    (fun v w => onset v < onset w) better faith hope charity first second
    (fun _ _ _ => Nat.lt_trans) perfection
  exact ⟨order,⟨onset faith,Nat.le_refl _,first⟩,⟨onset hope,Nat.le_refl _,second⟩⟩

/-- I-II.65.4 arg. 3, co., ad 3. A person can expect beatitude and propose
to acquire merits later without now having the merits on which a perfect
act of hope is based. The proposed acquisition need never be accomplished. -/
theorem hoping_on_the_basis_of_merits_one_proposes_to_acquire_can_lack_charity_now
    {P : Type} (expects proposes merits charity perfectHope : P → Prop) (person : P)
    (anticipation : expects person) (purpose : proposes person)
    (missing : ¬ charity person) (meritorious : ∀ p, merits p → charity p)
    (presentGround : ∀ p, perfectHope p → merits p) :
    (expects person ∧ proposes person) ∧ ¬ merits person ∧ ¬ perfectHope person := by
  have absent : ¬ merits person := fun h => missing (meritorious person h)
  exact ⟨⟨anticipation,purpose⟩,absent,fun h => absent (presentGround person h)⟩

/-- I-II.65.4 co. Performing a materially just deed does not yet show a
perfect act of justice. Right choice also concerns how it is done. -/
theorem performing_a_just_deed_without_right_choice_does_not_manifest_perfect_justice
    {A : Type} (justMatter rightChoice actOfPerfectJustice : A → Prop) (act : A)
    (deed : justMatter act) (choice : ¬ rightChoice act)
    (mode : ∀ a, actOfPerfectJustice a → rightChoice a) :
    justMatter act ∧ ¬ actOfPerfectJustice act := ⟨deed,fun h => choice (mode act h)⟩

end Aquinas.VoluntaryAssentAndHopeOfFutureMerits
