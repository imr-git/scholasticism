import Scholasticism.Aquinas.MoralSorrowCauses
import Scholasticism.Aquinas.TheAbsentGoodAndTheUnnamedAversion
import Scholasticism.Aquinas.ThePsalmOfRemembranceAndHopeDeferred

namespace Aquinas.DesireHopeAndThePresentObstacle

/-- Co., arg. 1, ad 1. Love of a good can initiate pursuit and, through
the opposition of an obstacle to that good, initiate aversion as well.
The different objects of the two movements do not separate their origins. -/
theorem love_of_one_good_can_explain_both_its_pursuit_and_rejection_of_what_obstructs_it
    {G : Type} (g e : G) (loved sought rejected : G → Prop) (harms : G → G → Prop)
    (love : loved g) (obstacle : harms e g) (different : g ≠ e)
    (pursuit : ∀ x, loved x → sought x) (opposition : ∀ x y, sought x → harms y x → rejected y) :
    (sought g ∧ rejected e ∧ g ≠ e) ∧ ¬ (∀ x y, sought x → rejected y → x = y) := by
  have approach := pursuit g love
  have flight := opposition g e approach obstacle
  exact ⟨⟨approach,flight,different⟩,fun all => different (all g e approach flight)⟩

/-- Delay and definitive loss are different ways of preventing the
attainment sought. The obstacle is the object grieved at now; desire
for the future good is an interior source of that response. -/
theorem a_delayed_good_and_an_entirely_removed_good_can_each_give_desire_an_obstacle_to_grieve_over
    {P G E : Type} (desires : P → G → Prop) (delays removes prevents : E → G → Prop)
    (contrary grieves : P → E → Prop) (p : P) (g : G) (delay loss : E)
    (want : desires p g) (postponed : delays delay g) (lost : removes loss g)
    (obstruction : ∀ e x, delays e x ∨ removes e x → prevents e x)
    (motion : ∀ a x e, desires a x → prevents e x → contrary a e)
    (apprehends : ∀ a e, contrary a e → grieves a e) :
    grieves p delay ∧ grieves p loss := by
  have response := MoralSorrowCauses.thwarted_desire_can_cause_sorrow desires prevents contrary grieves p g
  exact ⟨response delay want (obstruction delay g (Or.inl postponed)) motion apprehends,
    response loss want (obstruction loss g (Or.inr lost)) motion apprehends⟩

/-- The broad use of cupiditas names love as the common inclination.
Strict desire for a good one does not yet have can explain some
sorrows without being needed to explain loss of a good one enjoyed. -/
theorem the_universality_of_love_as_a_principle_does_not_make_strict_desire_a_principle_of_every_sorrow
    {S : Type} (deferred stripped : S) (sorrow fromLove fromStrictDesire wasEnjoyed absentBefore : S → Prop)
    (delayed : sorrow deferred ∧ fromStrictDesire deferred) (deprived : sorrow stripped ∧ wasEnjoyed stripped)
    (universal : ∀ s, sorrow s → fromLove s)
    (possessed : ¬ absentBefore stripped) (temporal : ∀ s, fromStrictDesire s → absentBefore s) :
    (fromLove deferred ∧ fromStrictDesire deferred) ∧
      (fromLove stripped ∧ wasEnjoyed stripped ∧ ¬ fromStrictDesire stripped) ∧ ¬ (∀ s, sorrow s → fromStrictDesire s) := by
  have prior := fun h => possessed (temporal stripped h)
  exact ⟨⟨universal deferred delayed.1,delayed.2⟩,⟨universal stripped deprived.1,deprived.2,prior⟩,
    fun all => prior (all stripped deprived.1)⟩

/-- Ad 2 gives two independent answers. Hope makes the future end
present in estimation. A present obstruction supplies a present
object of grief even when attainment itself lies wholly in the future. -/
theorem a_future_end_can_be_present_in_estimation_while_its_impediment_is_present_in_fact
    {X : Type} (endGood obstacle : X) (expected represented present : X → Prop)
    (frustrates : X → X → Prop) (grieves : X → Prop) (prospect : expected endGood)
    (future : ¬ present endGood) (anticipation : ∀ x, expected x → represented x)
    (inTheWay : present obstacle ∧ frustrates obstacle endGood)
    (distress : ∀ x, present x → frustrates x endGood → grieves x) :
    (represented endGood ∧ ¬ present endGood) ∧ (present obstacle ∧ grieves obstacle) ∧ endGood ≠ obstacle := by
  exact ⟨⟨anticipation endGood prospect,future⟩,⟨inTheWay.1,distress obstacle inTheWay.1 inTheWay.2⟩,
    fun eq => future (eq ▸ inTheWay.1)⟩

/-- An expectation can gladden and the waiting afflict while hope
remains. When an obstacle destroys the hope, the ground of that
particular delight is lost though the desire still gives rise to grief. -/
theorem hope_can_please_during_delay_and_its_loss_can_remove_that_ground_of_joy
    {G : Type} (waiting blocked : G) (expected delayed held glad grieves : G → Prop)
    (prospect : expected waiting) (delay : delayed waiting) (notYet : ¬ held waiting)
    (fromHope : ∀ x, expected x → glad x) (fromDelay : ∀ x, delayed x → ¬ held x → grieves x)
    (block : delayed blocked ∧ ¬ held blocked) (despair : ¬ expected blocked)
    (joyThroughHope : G → Prop) (requiresHope : ∀ x, joyThroughHope x → expected x) :
    (glad waiting ∧ grieves waiting) ∧ (grieves blocked ∧ ¬ joyThroughHope blocked) := by
  have earlier := ThePsalmOfRemembranceAndHopeDeferred.hope_can_gladden_through_an_estimate_and_afflict_through_delay_in_the_same_person
    waiting expected delayed held glad grieves prospect delay notYet fromHope fromDelay
  exact ⟨⟨earlier.1,earlier.2.1⟩,⟨fromDelay blocked block.1 block.2,fun h => despair (requiresHope blocked h)⟩⟩

/-- Augustine calls error and pain companions of ignorance and harmful
desire. The sed contra reads a causal parallel. Mere co-occurrence does
not supply that inference without the additional pairing premise. -/
theorem the_two_companions_in_the_enchiridion_require_a_causal_parallel_for_the_scholastic_inference :
    ∃ (accompanies causes : Bool → Bool → Prop),
      accompanies false false ∧ accompanies true true ∧ causes false false ∧
      ¬ causes true true ∧ ¬ (∀ x y, accompanies x y → causes x y) := by
  refine ⟨fun x y => x = y,fun x y => x = false ∧ y = false,rfl,rfl,⟨rfl,rfl⟩,?_,?_⟩
  · decide
  · intro all
    exact (by decide : (true : Bool) ≠ false) (all true true rfl).1

/-- From Augustine's restricted pair, the premise that an obstruction
to what is loved is felt as contrary explains the actual causal reading.
When a harmful good is attained it may instead occasion misguided joy,
a qualification Augustine supplies in the very next sentence. -/
theorem obtaining_and_being_thwarted_can_yield_different_affects_in_harmful_desire
    {S : Type} (thwarted successful : S) (craves prevented attained mistaken pained elated : S → Prop)
    (blocked : craves thwarted ∧ prevented thwarted) (wins : craves successful ∧ attained successful ∧ mistaken successful)
    (frustration : ∀ s, craves s → prevented s → pained s)
    (success : ∀ s, craves s → attained s → mistaken s → elated s) (distinct : ∀ s, prevented s → ¬ attained s) :
    (pained thwarted ∧ elated successful) ∧ thwarted ≠ successful := by
  have difference : thwarted ≠ successful := fun eq => distinct successful (eq ▸ blocked.2) wins.2.1
  exact ⟨⟨frustration thwarted blocked.1 blocked.2,success successful wins.1 wins.2.1 wins.2.2⟩,difference⟩

/-- Augustine's broad name can cover the primary inclination operative
in every sorrow. That lexical choice leaves the causal claim about
desire in its proper sense to be established separately. -/
theorem a_broad_name_for_the_source_of_every_sorrow_can_cover_love_without_making_every_source_strict_desire
    {S : Type} (sorrow : S → Prop) (arisesFrom : S → MoralPassions.Passion → Prop)
    (loveFirst : ∀ s, sorrow s → arisesFrom s .love) :
    ∃ wide : MoralPassions.Passion → Prop,
      (∀ s, sorrow s → ∃ p, wide p ∧ arisesFrom s p) ∧ ¬ (∀ p, wide p → p = .desire) := by
  obtain ⟨wide,love,_,_,_,proper⟩ := TheAbsentGoodAndTheUnnamedAversion.a_name_covering_love_and_hope_supplies_no_identity_of_their_species
  exact ⟨wide,fun s h => ⟨.love,love,loveFirst s h⟩,proper⟩


end Aquinas.DesireHopeAndThePresentObstacle
