import Scholasticism.Aquinas.MoralSorrow
import Scholasticism.Aquinas.TheTeachersExampleAndTheJudgmentOfPleasure

namespace Aquinas.WhatJoyAndSorrowAreAbout

/-- I-II.35.4 co., ad 1. A response is specified by its direction as well
as its term. The predicates describe states of the term. In particular,
retreat from white leaves more possibilities than approach to black. -/
theorem approaching_black_entails_leaving_white_while_the_converse_can_fail
    {S : Type} (white black : S → Prop) (middle : S)
    (opposition : ∀ s, white s → ¬ black s) (neither : ¬ white middle ∧ ¬ black middle) :
    (∀ s, ¬ (white s ∧ black s)) ∧ (∀ s, black s → ¬ white s) ∧
      (∀ s, ¬ (white s ∧ ¬ white s)) ∧ ¬ (∀ s, ¬ white s → black s) :=
  ⟨fun s h => opposition s h.1 h.2, fun s b a => opposition s a b,
   fun _ h => h.2 h.1, fun all => neither.2 (all middle neither.1)⟩

/-- A difference of genus alone does not tell us whether there is a
specific opposite. In the example justice concerns one matter and
intemperance another. Neither is a way of exercising the other. -/
theorem justice_and_intemperance_differ_in_genus_without_being_specific_contraries
    {H G M : Type} (kind : H → G) (matter : H → M) (justice injustice excess : H)
    (oppositeKinds : kind justice ≠ kind injustice) (sameVice : kind injustice = kind excess)
    (sameMatter : matter justice = matter injustice) (otherMatter : matter injustice ≠ matter excess) :
    (kind justice ≠ kind injustice ∧ matter justice = matter injustice) ∧
      (kind justice ≠ kind excess ∧ ¬ (matter justice = matter excess)) :=
  ⟨⟨oppositeKinds,sameMatter⟩,fun h => oppositeKinds (h.trans sameVice.symm),
    fun h => otherMatter (sameMatter.symm.trans h)⟩

/-- The disparate example is grief for a dead friend and joy in
contemplation. Distinct objects alone would not prove independence.
Four assignments exhibit the absence of either implication. -/
theorem the_loss_of_a_friend_and_the_exercise_of_contemplation_admit_independent_appraisals :
    ∃ (grieves rejoices : Bool × Bool → Prop),
      (∃ s, grieves s ∧ rejoices s) ∧ (∃ s, grieves s ∧ ¬ rejoices s) ∧
      (∃ s, ¬ grieves s ∧ rejoices s) ∧ (∃ s, ¬ grieves s ∧ ¬ rejoices s) := by
  refine ⟨fun s => s.1 = true, fun s => s.2 = true, ?_⟩
  exact ⟨⟨(true,true),rfl,rfl⟩, ⟨(true,false),rfl,by decide⟩,
    ⟨(false,true),by decide,rfl⟩, ⟨(false,false),by decide,by decide⟩⟩

/-- Rom 12:15 supplies two acts of charity. It is an extra metaphysical
premise of the sed contra that specifically contrary responses cannot
proceed from one habit under the same aspect. -/
theorem one_charity_yields_compatible_responses_to_a_neighbors_good_and_evil
    {H A G : Type} (fromHabit : H → A → Prop) (pursues rejects : A → G → Prop)
    (opposed : G → G → Prop) (aligned contrary : A → A → Prop)
    (love : H) (joy grief : A) (good evil : G)
    (romans : fromHabit love joy ∧ fromHabit love grief)
    (welcome : pursues joy good) (compassion : rejects grief evil) (privation : opposed good evil)
    (direction : ∀ x y g e, pursues x g → rejects y e → opposed g e → aligned x y)
    (oneHabit : ∀ h a b, fromHabit h a → fromHabit h b → ¬ contrary a b) :
    (aligned joy grief ∧ ¬ contrary joy grief) ∧ ¬ (∀ a b, contrary a b) := by
  have agree := MoralSorrow.sorrow_and_joy_can_agree_in_direction pursues rejects opposed
    aligned joy grief good evil welcome compassion privation direction
  have pair := oneHabit love joy grief romans.1 romans.2
  exact ⟨⟨agree,pair⟩,fun all => pair (all joy grief)⟩

/-- Aquinas's Romans commentary invokes Prov 2:14 and 1 Cor 13:6 to
restrict rejoicing with one's neighbor to the neighbor's genuine good. -/
theorem pauls_injunction_to_share_joy_does_not_extend_to_rejoicing_in_wrongdoing
    {A : Type} (rejoices wrong delights good share : A → Prop)
    (proverbs : ∃ a, wrong a ∧ rejoices a) (joy : ∀ a, rejoices a → delights a)
    (object : ∀ a, wrong a → rejoices a → ¬ good a)
    (charity : ∀ a, share a → good a) :
    (∃ a, delights a ∧ ¬ share a) ∧ ¬ (∀ a, delights a → share a) := by
  obtain ⟨⟨a,pleasure,misplaced⟩,_⟩ :=
    TheTeachersExampleAndTheJudgmentOfPleasure.proverbs_supplies_a_counterexample_to_unqualified_goodness_when_joy_takes_wrongdoing_as_its_object
      rejoices wrong delights good proverbs joy object
  have refusal := fun h => misplaced (charity a h)
  exact ⟨⟨a,pleasure,refusal⟩,fun all => refusal (all a pleasure)⟩

/-- Ad 2. The appetitive subject accepts or flees. Generic relief and
interference follow on these dispositions even for a specifically
compatible pair. No claim that every grief is cured is assumed. -/
theorem relief_and_interference_can_belong_to_the_same_subject_across_different_objects
    {A : Type} (repose flight : A → Prop) (relieves impedes contrary : A → A → Prop)
    (joy grief : A) (accepts : repose joy) (rejects : flight grief)
    (relief : ∀ a b, repose a → flight b → relieves a b)
    (interference : ∀ a b, flight a → repose b → impedes a b) (pair : ¬ contrary joy grief) :
    (relieves joy grief ∧ impedes grief joy) ∧ ¬ (∀ a b, relieves a b → contrary a b) :=
  ⟨⟨relief joy grief accepts rejects,interference grief joy rejects accepts⟩,
    fun all => pair (all joy grief (relief joy grief accepts rejects))⟩

/-- Ad 3 supplies a second answer in terms of the effects on animal
nature. The comparative signs are a model of strengthening and being
weighed down. The article gives no numerical measure. -/
theorem strengthening_and_burdening_the_animal_have_opposite_effects_even_when_the_objects_agree
    {A G : Type} (pursues rejects : A → G → Prop) (opposed : G → G → Prop)
    (aligned : A → A → Prop) (joy grief : A) (good evil : G)
    (welcome : pursues joy good) (flight : rejects grief evil) (terms : opposed good evil)
    (direction : ∀ x y g e, pursues x g → rejects y e → opposed g e → aligned x y)
    (before afterJoy afterGrief : Nat) (stronger : before < afterJoy)
    (burdened : afterGrief < before) :
    aligned joy grief ∧ afterGrief < afterJoy ∧ ¬ (afterJoy ≤ afterGrief) := by
  have accord := MoralSorrow.sorrow_and_joy_can_agree_in_direction pursues rejects opposed
    aligned joy grief good evil welcome flight terms direction
  exact ⟨accord,by omega,by omega⟩

end Aquinas.WhatJoyAndSorrowAreAbout
