import Scholasticism.Aquinas.VoluntaryAssentAndHopeOfFutureMerits
import Scholasticism.Aquinas.MoralVirtueComparisons
import Scholasticism.Aquinas.TheGoodWilledAndItsBeneficiary

namespace Aquinas.TheGoodAlreadyLovedAndTheHeatThatPrepares

/-- I-II.66.6 s.c. and co. Holding the object constant leaves different
relations to it. Faith concerns what is unseen, hope what is still to be
possessed, and charity an already present union in love. -/
theorem unseen_unpossessed_and_affectively_present_distinguish_three_relations_to_one_object
    {V O : Type} (objectOf : V → O) (faith hope charity : V) (god : O)
    (same : objectOf faith = god ∧ objectOf hope = god ∧ objectOf charity = god)
    (unseen unpossessed united : V → Prop) (superior : V → V → Prop)
    (belief : unseen faith) (awaiting : unpossessed hope) (love : united charity)
    (nearer : ∀ v w, united v → (unseen w ∨ unpossessed w) → superior v w) :
    (objectOf faith = objectOf charity ∧ objectOf hope = objectOf charity) ∧
    superior charity faith ∧ superior charity hope := by
  have rank := MoralVirtueComparisons.charity_is_nearer_to_the_object_held_in_common
    united (fun w => unseen w ∨ unpossessed w) superior charity faith hope
    love (Or.inl belief) (Or.inr awaiting) nearer
  exact ⟨⟨same.1.trans same.2.2.symm,same.2.1.trans same.2.2.symm⟩,rank⟩

/-- I-II.66.6 arg. 1, ad 1. For an object above the human subject,
reception in the knower and affective tendency toward the beloved in its
own being preserve different terms of comparison. -/
theorem the_two_modes_of_reaching_a_superior_object_reverse_the_comparison_for_a_lower_object
    {O : Type} (inItself inKnower loveTerm knowledgeTerm : O → Nat)
    (higher lower : O) (above : inKnower higher < inItself higher)
    (below : inItself lower < inKnower lower)
    (goesOut : ∀ x, loveTerm x = inItself x) (received : ∀ x, knowledgeTerm x = inKnower x) :
    knowledgeTerm higher < loveTerm higher ∧ loveTerm lower < knowledgeTerm lower := by
  simpa only [goesOut,received] using And.intro above below

/-- I-II.66.6 ad 1. The role of disclosing an object leaves open the role
of regulating an appetite. Aquinas assigns both functions in different
ways to practical reason and to theological faith. -/
theorem disclosure_of_the_object_does_not_entail_government_of_appetitive_motion :
    ∃ (showsObject regulates : Bool → Prop), showsObject true ∧ regulates true ∧
      showsObject false ∧ ¬ regulates false ∧ ¬ (∀ h, showsObject h → regulates h) :=
  ⟨fun _ => True,fun p => p = true,True.intro,rfl,True.intro,Bool.noConfusion,
    fun all => Bool.noConfusion (all false True.intro)⟩

/-- I-II.66.6 arg. 2 and ad 2. Augustine's premise that hope presupposes
love does not identify the antecedent love with love of friendship. Even
wishing some good for another is compatible with pursuing one's own further
advantage; mere desire of a benefit for oneself is a weaker premise still. -/
theorem the_love_presupposed_by_hope_does_not_yet_establish_the_love_of_friendship
    {A : Type} (hopes desiresBenefit wishesAnotherGood refersToSelf friendship : A → Prop)
    (person : A) (hope : hopes person) (presupposes : ∀ a, hopes a → desiresBenefit a)
    (wish : wishesAnotherGood person) (ownEnd : refersToSelf person)
    (forFriendsSake : ∀ a, friendship a → ¬ refersToSelf a) :
    desiresBenefit person ∧ ¬ friendship person := by
  have distinction := TheGoodWilledAndItsBeneficiary.wishing_a_friend_some_good_can_coexist_with_subordination_to_ones_own_advantage
    person wishesAnotherGood refersToSelf friendship wish ownEnd forFriendsSake
  exact ⟨presupposes person hope,distinction.1.2⟩

/-- I-II.66.6 arg. 3 and ad 3. A disposition may be ordered to a higher
perfection. Fire's heat preparing matter for a soul witnesses the failure
of a general inference from being a disposing cause to superior rank. -/
theorem fire_preparing_matter_for_soul_defeats_a_rank_rule_for_all_disposing_causes
    {F : Type} (disposes : F → F → Prop) (rank : F → Nat) (heat soul : F)
    (prepares : disposes heat soul) (higherForm : rank heat < rank soul) :
    ¬ (∀ x y, disposes x y → rank y < rank x) :=
  fun rule => Nat.lt_asymm higherForm (rule heat soul prepares)

/-- I-II.66.6 ad 3. Preparing the next habit in the order of generation
and conferring perfection have different consequences for the ranking of
the three virtues. The model separates both causal relations explicitly. -/
theorem successive_dispositions_are_compatible_with_charity_perfecting_the_earlier_virtues :
    ∃ (prepares perfects : Nat → Nat → Prop),
      prepares 0 1 ∧ prepares 1 2 ∧ perfects 2 0 ∧ perfects 2 1 ∧
      (∀ a b, perfects a b → b < a) ∧ ¬ (∀ a b, prepares a b → b < a) := by
  refine ⟨(fun a b => b = a + 1),(fun a b => a = 2 ∧ b < 2),rfl,rfl,?_,?_,?_,?_⟩
  · decide
  · decide
  · intro a b h
    exact h.1 ▸ h.2
  · intro uniform
    exact (by decide : ¬ (1 : Nat) < 0) (uniform 0 1 rfl)

/-- I-II.66.6 ad 2–3. At a stage between the onsets of hope and charity,
hope already presupposes love of the benefit sought. The interval is a
possible order of acquisition as in I-II.65.4, not a delay in every case. -/
theorem hope_can_presuppose_love_of_benefit_before_the_onset_of_friendship
    {V : Type} (faith hope charity : V) (onset : V → Nat) (better : V → V → Prop)
    (desiresBeatitude : Nat → Prop) (faithFirst : onset faith < onset hope)
    (hopeFirst : onset hope < onset charity) (perfection : better charity faith ∧ better charity hope)
    (antecedent : ∀ t, onset hope ≤ t → desiresBeatitude t) :
    (∃ t, onset hope ≤ t ∧ desiresBeatitude t ∧ ¬ onset charity ≤ t) ∧
      ¬ (∀ t, desiresBeatitude t → onset charity ≤ t) := by
  obtain ⟨_, _, t, hopes, before⟩ :=
    VoluntaryAssentAndHopeOfFutureMerits.distinct_stages_in_the_generation_of_faith_hope_and_charity_allow_an_unformed_interval
      faith hope charity onset better faithFirst hopeFirst perfection
  have desires := antecedent t hopes
  have absent := Nat.not_le_of_lt before
  exact ⟨⟨t, hopes, desires, absent⟩, fun all => absent (all t desires)⟩

end Aquinas.TheGoodAlreadyLovedAndTheHeatThatPrepares
