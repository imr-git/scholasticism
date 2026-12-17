import Scholasticism.Aquinas.ReliefAndTheMemoryOfALostFriend
import Scholasticism.Aquinas.ThePraiseOfAnotherAndTheJoyOfJohn

namespace Aquinas.CarryingTheBurdenOfAFriend

/-- The first explanation concerns how a distress is borne. The loss
can remain entirely the sufferer's although the recognised willingness
of a friend to bear it makes its burden seem lighter. -/
theorem imagining_a_burden_shared_can_change_what_is_borne_without_dividing_the_loss
    {C : Type} (alone accompanied : C) (original felt : C → Nat)
    (seesCompanion expectsHelp : C → Prop) (sameLoss : original alone = original accompanied)
    (friend : seesCompanion accompanied) (solidarity : ∀ c, seesCompanion c → expectsHelp c)
    (comparison : expectsHelp accompanied → felt accompanied < felt alone) :
    (original alone = original accompanied ∧ felt accompanied < felt alone) ∧
      ¬ (∀ x y, original x = original y → felt x = felt y) := by
  have relief := comparison (solidarity accompanied friend)
  exact ⟨⟨sameLoss,relief⟩,fun all => Nat.ne_of_lt relief (all alone accompanied sameLoss).symm⟩

/-- In the second explanation the friend's act informs the sufferer
of a good, being loved. Apply the earlier account of the ways an act
of another can affect one's own pleasure, then the account of relief. -/
theorem a_friends_response_can_ease_a_grief_through_the_love_it_makes_known
    {A S : Type} (act : A) (grief : S) (sympathy informs benefits shares enjoys rests : A → Prop)
    (afflicts : S → Prop) (relieves : A → S → Prop)
    (condolence : sympathy act) (recognized : ∀ a, sympathy a → informs a)
    (effect : ∀ a, benefits a → enjoys a) (awareness : ∀ a, informs a → enjoys a)
    (union : ∀ a, shares a → enjoys a) (present : afflicts grief)
    (repose : ∀ a, enjoys a → rests a) (medicine : ∀ a s, rests a → afflicts s → relieves a s) :
    informs act ∧ enjoys act ∧ relieves act grief := by
  have known := recognized act condolence
  have delight := ThePraiseOfAnotherAndTheJoyOfJohn.anothers_act_can_be_connected_by_effect_appraisal_or_affection
    act benefits informs shares enjoys (Or.inr (Or.inl known)) effect awareness union
  have relief := ReliefAndTheMemoryOfALostFriend.any_actual_repose_in_good_can_mitigate_a_sorrow_from_another_source
    enjoys rests afflicts relieves repose medicine act grief delight.1 present
  exact ⟨known,delight.1,relief⟩

/-- Augustine's shared rejoicing at the conversion of Victorinus
and consolation in grief both manifest friendship. From a shared
cause of delight one cannot infer that both original affects grow. -/
theorem a_sign_of_friendship_can_gladden_both_the_rejoicing_and_the_afflicted
    {A : Type} (conversion loss : A) (sharedJoy sharedGrief sign delightful : A → Prop)
    (joy : sharedJoy conversion) (sorrow : sharedGrief loss)
    (participation : ∀ a, sharedJoy a ∨ sharedGrief a → sign a)
    (love : ∀ a, sign a → delightful a) (relieved increased : A → Prop)
    (lessens : ∀ a, sharedGrief a → delightful a → relieved a)
    (opposite : ∀ a, relieved a → ¬ increased a) :
    (delightful conversion ∧ delightful loss) ∧ ¬ (∀ a, sharedGrief a → increased a) := by
  have good := love conversion (participation conversion (Or.inl joy))
  have comfort := love loss (participation loss (Or.inr sorrow))
  exact ⟨⟨good,comfort⟩,fun all => opposite loss (lessens loss sorrow comfort) (all loss sorrow)⟩

/-- Reciprocal love can make a friend's pain an additional reason
for grief. The reply adds that awareness of the love causing that
pain pleases more. In an additive illustration, the burden then falls
even though the second cause of pain has positive weight. -/
theorem the_new_sorrow_for_a_friend_can_be_outweighed_by_the_pleasure_of_being_loved
    (original addedGrief comfort : Nat) (first : 0 < original) (reciprocity : 0 < addedGrief)
    (greater : addedGrief < comfort) :
    original < original + addedGrief ∧ original + addedGrief - comfort < original := by omega

/-- 'Another self' explains why the friend's pain matters. A sorrow
viewed under that aspect and a consolation through its cause can
be ascribed to the same occasion without identifying the objects. -/
theorem a_friend_can_be_saddened_by_anothers_pain_and_consoled_by_its_cause
    {E : Type} (account : MoralSorrowRemedies.Account E) (occasion : E)
    (condoles perceivesLove grievesForFriend : E → Prop) (pity : condoles occasion)
    (reciprocates : ∀ e, condoles e → grievesForFriend e)
    (evidence : ∀ e, condoles e → perceivesLove e) (loved : ∀ e, perceivesLove e → account.pleasant e) :
    (grievesForFriend occasion ∧ account.relievesSorrow occasion) ∧
      ¬ (∀ e, grievesForFriend e → ¬ account.relievesSorrow e) := by
  have grief := reciprocates occasion pity
  have relief := MoralSorrowRemedies.friends_grief_signifies_love account condoles perceivesLove pity evidence loved
  exact ⟨⟨grief,relief⟩,fun all => all occasion grief relief⟩

/-- In the printed parallel in Aquinas's commentary on Job, the
visitors' tears and their later accusatory speech are different acts.
A genuine sign of compassion gives no guarantee about every later word. -/
theorem the_compassion_shown_by_visiting_job_does_not_justify_every_subsequent_rebuke
    {A : Type} (visit accusation : A) (friendsAct seeksToConsole compassion harsh relievesByItsWords : A → Prop)
    (visitors : friendsAct visit ∧ seeksToConsole visit) (sign : ∀ a, seeksToConsole a → compassion a)
    (reply : friendsAct accusation ∧ harsh accusation) (opposes : ∀ a, harsh a → ¬ relievesByItsWords a) :
    (compassion visit ∧ ¬ relievesByItsWords accusation) ∧ ¬ (∀ a, friendsAct a → relievesByItsWords a) := by
  have unkind := opposes accusation reply.2
  exact ⟨⟨sign visit visitors.2,unkind⟩,fun all => unkind (all accusation reply.1)⟩

end Aquinas.CarryingTheBurdenOfAFriend
