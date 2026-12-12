import Scholasticism.Aquinas.MoralSorrowCauses
import Scholasticism.Lombard.MixedWorshipAffinityAndSponsorshipArguments
import Scholasticism.Aquinas.PossibilityPrivationAndTheirProperMeasure

namespace Aquinas.TheLostGoodAndThePresentEvil

/-- I-II.36.1 arg. 1 and ad 1. Augustine's example is a Christian who
remains attached to riches. Faith can remain when the loss of that good
hurts. Loss of an evil would instead have the aspect of a good. -/
theorem the_loss_of_wealth_can_hurt_without_destroying_the_foundation_that_survives_it
    {G : Type} (wealth injury : G) (good evil attached removed : G → Prop)
    (lossAsEvil lossAsGood : G → Prop) (foundation : Prop)
    (riches : good wealth ∧ attached wealth ∧ removed wealth)
    (relief : evil injury ∧ removed injury) (faith : foundation)
    (grief : ∀ g, good g → attached g → removed g → lossAsEvil g)
    (recovery : ∀ g, evil g → removed g → lossAsGood g)
    (aspects : ∀ g, lossAsGood g → ¬ lossAsEvil g) :
    (foundation ∧ lossAsEvil wealth) ∧ (lossAsGood injury ∧ ¬ lossAsEvil injury) ∧
      ¬ (∀ g, removed g → lossAsEvil g) := by
  have welcome := recovery injury relief.1 relief.2
  have difference := aspects injury welcome
  exact ⟨⟨faith,grief wealth riches.1 riches.2.1 riches.2.2⟩,⟨welcome,difference⟩,
    fun all => difference (all injury relief.2)⟩

/-- The apprehension of a privation need not posit an extra entity
subsisting in things. The good supplies the account of what is lacking
and the absence thus understood can be an object of thought. -/
theorem a_privation_known_through_a_good_can_be_thought_without_an_independent_positive_account
    {G : Type} (evil : G) (privation independent knownAlone conceived : G → Prop)
    (lack : privation evil) (dependence : ∀ g, privation g → ¬ independent g)
    (positive : ∀ g, knownAlone g → independent g) (seenByRemoval : conceived evil) :
    (conceived evil ∧ ¬ knownAlone evil) ∧ ¬ (∀ g, conceived g → independent g) := by
  have throughGood := Prima.having_a_good_in_the_definition_of_a_privation_excludes_an_independent_positive_account
    G evil privation independent knownAlone lack dependence positive
  exact ⟨⟨seenByRemoval,throughGood⟩,fun all => dependence evil lack (all evil seenByRemoval)⟩

/-- Different causal descriptions of one loss. The good presupposed by
a privation need not be what sorrow directly rejects. The primary
object in the conclusion is that rejected under the aspect of evil. -/
theorem the_good_presupposed_by_grief_need_not_be_the_object_it_rejects
    {P G : Type} (grieves : P → G → Prop) (deprives : G → G → Prop)
    (fitting : P → G → Prop) (p : P) (injury : G) (presentGrief : grieves p injury)
    (basis : ∀ x e, grieves x e → ∃ g, fitting x g ∧ deprives e g)
    (takenAsGood : ∀ g, fitting p g → ¬ grieves p g) :
    ∃ g, fitting p g ∧ deprives injury g ∧ grieves p injury ∧ ¬ grieves p g ∧ injury ≠ g := by
  obtain ⟨g,actual,suitable,lost⟩ := MoralSorrowCauses.present_evil_as_object_lost_good_as_its_basis
    grieves deprives fitting p injury presentGrief basis
  have distinct := takenAsGood g suitable
  exact ⟨g,suitable,lost,actual,distinct,fun same => distinct (same ▸ actual)⟩

/-- Arg. 2, ad 2. The thing whose possession delights is the same thing
whose absence grieves. Its presentation under contrary descriptions
can specify contrary acts without multiplying the underlying good. -/
theorem contrary_presentations_of_one_good_can_specify_joy_and_grief
    {A G : Type} (term : A → G × Bool) (opposed : (G × Bool) → (G × Bool) → Prop)
    (contrary : A → A → Prop) (joy grief : A) (g : G)
    (absence : term grief = (g,false)) (possession : term joy = (g,true))
    (casesOfPresence : ∀ x, opposed (x,false) (x,true))
    (specifies : ∀ x y, opposed (term x) (term y) → contrary x y) :
    (term grief).1 = (term joy).1 ∧ (term grief).2 ≠ (term joy).2 ∧ contrary grief joy := by
  have distinction := MoralSorrow.pain_and_delight_have_opposed_termini term opposed contrary
    grief joy (g,true) (g,false) absence possession (casesOfPresence g) specifies
  exact ⟨by simp [absence,possession],by simp [absence,possession],distinction⟩

/-- Arg. 3, co., ad 3. Approach and withdrawal belong to one descent.
The inclination prioritizes the destination; the formal term of
withdrawal is what the body leaves. The same causal configuration can
therefore assign love and its derivative grief different formal terms. -/
theorem a_common_source_of_approach_and_withdrawal_does_not_transmit_its_primary_object_to_every_effect
    {A G : Type} (arisesFrom : A → A → Prop) (primary : A → G)
    (source approach withdrawal : A) (fitting opposed : G)
    (first : arisesFrom approach source ∧ primary approach = fitting)
    (later : arisesFrom withdrawal source ∧ primary withdrawal = opposed)
    (inclination : primary source = fitting) (different : fitting ≠ opposed) :
    (primary approach = primary source ∧ primary withdrawal ≠ primary source) ∧
      ¬ (∀ a, arisesFrom a source → primary a = primary source) := by
  have apart : primary withdrawal ≠ primary source := fun same =>
    different (inclination.symm.trans (same.symm.trans later.2))
  exact ⟨⟨first.2.trans inclination.symm,apart⟩,fun all => apart (all withdrawal later.1)⟩

/-- John of Damascus's distinction uses the object's temporal mode as
apprehended. His text explicitly allows both real and apparent evils. -/
theorem an_expected_evil_and_a_present_apparent_evil_can_move_fear_and_sorrow_differently
    {G : Type} (threat appearance : G) (expected present takenAsEvil realEvil feared grieved : G → Prop)
    (future : expected threat ∧ takenAsEvil threat) (now : present appearance ∧ takenAsEvil appearance)
    (mistake : ¬ realEvil appearance) (anticipation : ∀ g, expected g → takenAsEvil g → feared g)
    (suffering : ∀ g, present g → takenAsEvil g → grieved g) :
    (feared threat ∧ grieved appearance) ∧ ¬ (∀ g, grieved g → realEvil g) := by
  have distress := suffering appearance now.1 now.2
  exact ⟨⟨anticipation threat future.1 future.2,distress⟩,fun all => mistake (all appearance distress)⟩

/-- Co. Appetite is moved through apprehension. Once avoidance is
specified by what is presented as repugnant and approach by what is
presented as fitting, a difference of formal objects follows. This is
compatible with a single love being the principle of both movements. -/
theorem the_formal_object_of_withdrawal_follows_the_presented_evil_even_when_love_tends_first_to_good
    {A G : Type} (primary : A → G) (approaches withdraws arisesFrom : A → A → Prop)
    (love joy grief : A) (good evil : G)
    (bond : primary love = good) (opposed : good ≠ evil)
    (movements : approaches joy love ∧ withdraws grief love)
    (approach : ∀ a, approaches a love → primary a = good)
    (withdrawal : ∀ a, withdraws a love → primary a = evil)
    (fromLove : ∀ a, approaches a love ∨ withdraws a love → arisesFrom a love) :
    (primary grief = evil ∧ primary joy = good) ∧
      ¬ (∀ a, arisesFrom a love → primary a = primary love) := by
  have attainment := approach joy movements.1
  have recoil := withdrawal grief movements.2
  have orders := a_common_source_of_approach_and_withdrawal_does_not_transmit_its_primary_object_to_every_effect
    arisesFrom primary love joy grief good evil ⟨fromLove joy (Or.inl movements.1),attainment⟩
    ⟨fromLove grief (Or.inr movements.2),recoil⟩ bond opposed
  exact ⟨⟨recoil,attainment⟩,orders.2⟩


/-- Dulcitius I.7 repeats De fide et operibus on 1 Cor 7:15.
Lombard IV.39 cites the latter passage for the legitimacy of the
prior marriage. Augustine can call the separation blameless and
still ascribe pain to losing the spouse to whom one was attached. -/
theorem blameless_separation_for_faith_can_still_cost_the_believer_a_good_that_was_loved
    {U : Type} (refusal peace : U) (legitimate beforeConversion counseled refuses blameless : U → Prop)
    (attached grieves : U → Prop) (marriage : legitimate refusal) (cause : refuses refusal)
    (departure : ∀ u, refuses u → blameless u) (history : beforeConversion peace) (advice : counseled peace)
    (criterion : ∀ u, counseled u → legitimate u) (affection : attached refusal)
    (cost : ∀ u, attached u → refuses u → grieves u) :
    (legitimate refusal ∧ blameless refusal ∧ grieves refusal) ∧ ¬ (∀ u, blameless u → ¬ grieves u) := by
  obtain ⟨pair,_,_⟩ := Lombard.the_marriage_called_legitimate_in_augustines_desertion_case_precedes_the_justification_of_separation
    refusal peace legitimate beforeConversion counseled refuses blameless marriage cause departure history advice criterion
  have pain := cost refusal affection cause
  exact ⟨⟨pair.1,pair.2,pain⟩,fun all => all refusal pair.2 pain⟩


end Aquinas.TheLostGoodAndThePresentEvil
