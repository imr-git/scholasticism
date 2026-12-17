import Scholasticism.Aquinas.TheKindsOfNecessityAndTheNaturalDesireForHappiness
import Scholasticism.Aquinas.TheExteriorDeedAsObjectAsEffectAndAsFruit
import Scholasticism.Lombard.AvoidabilityAndOriginalVirtueArguments

namespace Aquinas.Prima

/-- ST I. 82.2, arg. 1 Evil outside the intention of the will. -/
theorem willing_only_under_an_aspect_of_good_does_not_compel_the_selection_of_every_particular_thing_that_appears_good
    (Kind : Type)
    (selected forgone : Kind)
    (appearsGood wills : Kind → Prop)
    (formalObject : ∀ k, wills k → appearsGood k)
    (choice : wills selected)
    (alternative : appearsGood forgone ∧ ¬ wills forgone)
    : (appearsGood selected ∧ appearsGood forgone ∧ selected ≠ forgone) ∧ ¬ (∀ k, appearsGood k → wills k) := by
  exact ⟨⟨formalObject _ choice,alternative.1,fun e => alternative.2 (e ▸ choice)⟩,fun all => alternative.2 (all _ alternative.1)⟩

/-- ST I. 82.2, arg. 2 What follows from being a mover. -/
theorem a_mover_which_prompts_an_act_on_one_occasion_need_not_necessitate_it_on_every_occasion
    (Person Kind : Type)
    (first second : Person)
    (advantage : Kind)
    (presentTo selected : Person → Kind → Prop)
    (moved : presentTo first advantage ∧ selected first advantage)
    (forgone : presentTo second advantage ∧ ¬ selected second advantage)
    : (∃ p, presentTo p advantage ∧ selected p advantage) ∧ ¬ (∀ p, presentTo p advantage → selected p advantage) := by
  exact ⟨⟨_,moved⟩,fun all => forgone.2 (all _ forgone.1)⟩

/-- ST I. 82.2, arg. 3 Augustine on animals brought to Adam. -/
theorem augustines_claim_that_appearances_move_every_living_soul_leaves_the_rational_power_of_withholding_assent_intact
    (Person Kind : Type)
    (animal human : Person)
    (appearance : Kind)
    (affected assents : Person → Kind → Prop)
    (canJudge : Person → Prop)
    (presentation : affected animal appearance ∧ affected human appearance)
    (discrimination : canJudge human ∧ ¬ canJudge animal)
    (refusal : ¬ assents human appearance)
    : (affected human appearance ∧ canJudge human ∧ ¬ assents human appearance) ∧ ¬ (∀ x k, affected x k → assents x k) ∧ human ≠ animal := by
  exact ⟨⟨presentation.2,discrimination.1,refusal⟩,fun all => refusal (all _ _ presentation.2),fun e => discrimination.2 (e ▸ discrimination.1)⟩

/-- ST I. 82.2, s. c. Augustine on the two uses of the will. -/
theorem the_wills_role_in_both_sinning_and_living_rightly_leaves_room_for_the_requisite_assistance_in_its_good_use
    (Person : Type)
    (just sinner : Person)
    (livesRightly willsRightly aided sins : Person → Prop)
    (life : livesRightly just)
    (agency : ∀ p, livesRightly p → willsRightly p)
    (grace : ∀ p, livesRightly p → aided p)
    (bad : sins sinner ∧ ¬ willsRightly sinner)
    : (willsRightly just ∧ aided just) ∧ (sins sinner ∧ just ≠ sinner) ∧ ¬ (∃ p, livesRightly p ∧ ¬ aided p) := by
  have h := Aquinas.TheExteriorDeedAsObjectAsEffectAndAsFruit.augustines_claim_about_living_rightly_allows_the_need_of_grace_in_the_will just livesRightly willsRightly aided life agency grace
  exact ⟨h.1,⟨bad.1,fun e => bad.2 (e ▸ h.1.1)⟩,h.2⟩

/-- ST I. 82.2, s. c. The Master’s extended quotation and the Summa’s conclusion. -/
theorem the_two_courses_transmitted_by_lombard_exclude_any_uniform_moral_outcome_of_willing_as_such
    (Kind : Type)
    (wrong good : Kind)
    (possible sins upright voluntary freed helped : Kind → Prop)
    (outcomes : sins wrong ∧ upright good)
    (opposed : ∀ x, sins x → ¬ upright x)
    (agency : ∀ x, sins x ∨ upright x → voluntary x)
    (attainable : possible good)
    (liberation : ∀ x, upright x → freed x)
    (assistance : ∀ x, upright x → helped x)
    : (voluntary wrong ∧ voluntary good ∧ wrong ≠ good) ∧ (freed good ∧ helped good) ∧ ¬ (∀ x, voluntary x → upright x) ∧ ¬ (∀ x, voluntary x → sins x) := by
  have h := Lombard.the_will_by_which_one_can_sin_or_live_rightly_needs_liberation_and_help_to_live_rightly wrong good possible sins upright voluntary freed helped outcomes opposed agency attainable liberation assistance
  exact ⟨h.1,h.2.1,h.2.2.2,fun all => opposed good (all good h.1.2.1) outcomes.2⟩

/-- ST I. 82.2, co. A logical contrast between two kinds of proposition. -/
theorem a_contingent_proposition_can_be_denied_with_the_first_principles_standing_but_a_demonstrated_conclusion_cannot
    (Kind : Type)
    (witnessCase : Kind)
    (principles contingent conclusion : Kind → Prop)
    (countermodel : principles witnessCase ∧ ¬ contingent witnessCase)
    (demonstration : ∀ w, principles w → conclusion w)
    : (conclusion witnessCase ∧ ¬ contingent witnessCase) ∧ (∀ w, ¬ conclusion w → ¬ principles w) ∧ ¬ (∀ w, principles w → contingent w) := by
  exact ⟨⟨demonstration _ countermodel.1,countermodel.2⟩,fun w n p => n (demonstration _ p),fun all => countermodel.2 (all _ countermodel.1)⟩

/-- ST I. 82.2, co. What changes when a proof is learned. -/
theorem the_objective_connection_of_a_demonstrable_truth_with_its_principles_can_precede_a_persons_assent_to_it
    (Kind : Type)
    (before after : Kind)
    (acceptsPrinciples knowsConnection assents : Kind → Prop)
    (principles : acceptsPrinciples before ∧ acceptsPrinciples after)
    (initial : ¬ assents before)
    (learned : knowsConnection after)
    (reason : ∀ t, acceptsPrinciples t → knowsConnection t → assents t)
    : (¬ knowsConnection before ∧ assents after) ∧ before ≠ after ∧ ¬ (∀ t, acceptsPrinciples t → assents t) := by
  have later := reason _ principles.2 learned
  exact ⟨⟨fun h => initial (reason _ principles.1 h),later⟩,fun e => initial (e ▸ later),fun all => initial (all _ principles.1)⟩

/-- ST I. 82.2, co. Particular goods that can be forgone. -/
theorem the_possibility_of_happiness_without_a_given_particular_good_excludes_that_goods_necessity_for_happiness
    (Person Kind : Type)
    (witnessCase : Person)
    (gift : Kind)
    (happy : Person → Prop)
    (possesses : Person → Kind → Prop)
    (required : Kind → Prop)
    (alternative : happy witnessCase ∧ ¬ possesses witnessCase gift)
    (necessary : ∀ g, required g → ∀ p, happy p → possesses p g)
    : (happy witnessCase ∧ ¬ possesses witnessCase gift) ∧ ¬ required gift := by
  exact ⟨alternative,an_optional_good_lacks_the_necessity_of_beatitude Kind Person gift happy possesses required ⟨_,alternative⟩ necessary⟩

/-- ST I. 82.2, co. The known necessity of the ultimate object. -/
theorem a_wayfarers_ability_to_turn_away_does_not_supply_an_alternative_for_one_who_sees_the_divine_essence
    (Person Kind : Type)
    (wayfarer blessed : Person)
    (possibility : Kind)
    (sees : Person → Prop)
    (willsHappy knowsUnique adheres : Person → Kind → Prop)
    (natural : ∀ p w, willsHappy p w)
    (vision : sees blessed)
    (manifest : ∀ p w, sees p → knowsUnique p w)
    (practical : ∀ p w, willsHappy p w → knowsUnique p w → adheres p w)
    (openCase : ¬ adheres wayfarer possibility)
    : (∀ w, adheres blessed w) ∧ ¬ sees wayfarer ∧ wayfarer ≠ blessed := by
  have adhere : ∀ p, sees p → ∀ w, adheres p w := fun p h w => practical _ _ (natural _ _) (manifest _ _ h)
  have n : ¬ sees wayfarer := fun h => openCase (adhere _ h _)
  exact ⟨adhere _ vision,n,fun e => n (e ▸ vision)⟩

/-- ST I. 82.2, ad 1 The multiplicity within good. -/
theorem a_will_restricted_to_good_as_its_formal_object_still_admits_different_particular_choices
    (Person Kind : Type)
    (first second : Person)
    (good : Kind → Prop)
    (chooses : Person → Kind)
    (criterion : ∀ p, good (chooses p))
    (variety : chooses first ≠ chooses second)
    : (good (chooses first) ∧ good (chooses second)) ∧ ¬ (∀ p q, chooses p = chooses q) := by
  exact ⟨⟨criterion _,criterion _⟩,fun all => variety (all _ _)⟩

/-- ST I. 82.2, ad 2 A finite good and the scope of the will. -/
theorem an_available_good_which_fails_to_supply_one_sought_perfection_does_not_exhaust_the_wills_range
    (Kind : Type)
    (particular unmet : Kind)
    (sought sufficient necessitates : Kind → Prop)
    (supplies : Kind → Kind → Prop)
    (need : sought unmet)
    (limit : ¬ supplies particular unmet)
    (adequate : ∀ g, sufficient g → ∀ x, sought x → supplies g x)
    (total : ∀ g, necessitates g → sufficient g)
    : ¬ sufficient particular ∧ ¬ necessitates particular := by
  have n : ¬ sufficient particular := fun h => limit (adequate _ h _ need)
  exact ⟨n,fun h => n (total _ h)⟩

/-- ST I. 82.2, ad 3 What the comparison of reasons contributes. -/
theorem comparing_two_presented_goods_can_reverse_the_preference_fixed_by_the_first_appearance_alone
    (Kind : Type)
    (first second : Kind)
    (immediate considered : Kind → Nat)
    (initial : immediate second < immediate first)
    (comparison : considered first < considered second)
    : first ≠ second ∧ ¬ (∀ x y, immediate x < immediate y → considered x < considered y) := by
  exact ⟨fun e => Nat.lt_irrefl _ (e ▸ comparison),fun all => Nat.lt_asymm comparison (all _ _ initial)⟩

end Aquinas.Prima
