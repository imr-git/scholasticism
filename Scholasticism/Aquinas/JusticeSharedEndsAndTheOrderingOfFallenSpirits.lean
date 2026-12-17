import Scholasticism.Lombard.AngelicGraceAndPowerArguments
import Scholasticism.Aquinas.TheThreeSensesOfOrderInTheFallenAngels

namespace Aquinas.Prima

/-- ST I. 109.2, arg. 1 Whose justice?. -/
theorem the_absence_of_personal_justice_excludes_rule_only_if_all_ruling_depends_on_justice_of_the_immediate_ruler
    (Being : Type)
    (ruler spirit : Being)
    (just presides : Being → Prop)
    (orderedBy : Being → Being → Prop)
    (arrangement : just ruler ∧ orderedBy spirit ruler)
    (wicked : ¬ just spirit)
    (office : presides spirit)
    : (∃ x, just x ∧ orderedBy spirit x) ∧ ¬ (∀ x, presides x → just x) := by
  exact ⟨⟨ruler,arrangement⟩,fun f => wicked (f _ office)⟩

/-- ST I. 109.2, arg. 2 Contention among the proud. -/
theorem quarrels_over_one_aim_do_not_exclude_coordinated_obedience_in_pursuing_another
    (Aim : Type)
    (prize injury : Aim)
    (agree quarrel cooperate : Aim → Prop)
    (dispute : quarrel prize ∧ ¬ agree prize)
    (commonEnd : agree injury)
    (obedience : ∀ x, agree x → cooperate x)
    : (quarrel prize ∧ cooperate injury) ∧ prize ≠ injury ∧ ¬ (∀ x, ¬ cooperate x) := by
  have c := obedience _ commonEnd
  exact ⟨⟨dispute.1,c⟩,fun h => dispute.2 (h ▸ commonEnd),fun f => f _ c⟩

/-- ST I. 109.2, arg. 3 Nature, fault and punishment. -/
theorem the_penal_loss_of_freedom_only_reverses_natural_precedence_if_every_higher_fault_must_lower_the_office_held
    (Spirit : Type)
    (higher lower : Spirit)
    (office fault misery : Spirit → Nat)
    (position : office lower < office higher)
    (guilt : fault lower < fault higher)
    (penalty : ∀ a b, fault a < fault b → misery a < misery b)
    : (office lower < office higher ∧ misery lower < misery higher) ∧ ¬ (∀ a b, misery a < misery b → office b ≤ office a) := by
  have m := penalty _ _ guilt
  exact ⟨⟨position,m⟩,fun f => Nat.not_le_of_lt position (f _ _ m)⟩

/-- ST I. 109.2, s. c. A present instance in the third class. -/
theorem the_glosss_three_present_superiorities_supply_a_distinct_pair_of_fallen_spirits_and_leave_the_future_question_separate
    (Person Rank Stage : Type)
    (fallen : Rank)
    (now later : Stage)
    (kind : Person → Rank)
    (governs : Stage → Person → Person → Prop)
    (examples : ∀ k, ∃ x y, kind x = k ∧ kind y = k ∧ governs now x y)
    (noSelfRule : ∀ x, ¬ governs now x x)
    (endPeer : ∀ x y, kind x = kind y → ¬ governs later x y)
    : (∃ x y, kind x = fallen ∧ kind y = fallen ∧ x ≠ y ∧ governs now x y) ∧ (∀ x y, governs later x y → kind x ≠ kind y) := by
  have h := Lombard.the_three_present_orders_attest_distinct_superiors_and_subjects_without_perpetuating_any_case_of_peer_rule fallen now later kind governs examples noSelfRule endPeer
  obtain ⟨x,y,fx,fy,d,p,_⟩ := h.1 fallen
  exact ⟨⟨x,y,fx,fy,d,p⟩,h.2.2.2⟩

/-- ST I. 109.2, co. From the rank of natures to the ordering of acts. -/
theorem dependence_of_an_operation_on_a_superiors_action_transfers_natural_precedence_to_a_directed_office
    (Spirit : Type)
    (higher lower : Spirit)
    (precedes actionUnder governs : Spirit → Spirit → Prop)
    (nature : precedes higher lower)
    (operation : ∀ a b, precedes a b → actionUnder b a)
    (rule : ∀ a b, actionUnder b a → governs a b)
    (strict : ∀ a, ¬ governs a a)
    : (actionUnder lower higher ∧ governs higher lower) ∧ higher ≠ lower := by
  have g := natural_ranking_orders_the_acts_of_fallen_spirits Spirit higher lower precedes actionUnder governs nature operation rule
  exact ⟨⟨operation _ _ nature,g⟩,fun h => strict _ (h ▸ g)⟩

/-- ST I. 109.2, co. A second reason from Wisdom. -/
theorem the_universal_scope_of_wisdom_reaches_a_fallen_creature_while_leaving_the_particular_form_of_its_government_to_further_argument
    (Being : Type)
    (higher lower : Being)
    (creature ordered : Being → Prop)
    (governs : Being → Being → Prop)
    (creation : creature higher ∧ creature lower)
    (wisdom : ∀ x, creature x → ordered x)
    (office : governs higher lower ∧ ¬ governs lower higher)
    : (ordered higher ∧ ordered lower) ∧ ¬ (∀ x y, ordered x → ordered y → governs x y) := by
  have h := wisdom _ creation.1
  have l := wisdom _ creation.2
  exact ⟨⟨h,l⟩,fun f => office.2 (f _ _ l h)⟩

/-- ST I. 109.2, ad 1 The justice of God’s ordering. -/
theorem a_just_governing_order_can_assign_a_place_to_an_unjust_spirit_without_making_that_spirit_just
    (Being : Type)
    (god spirit : Being)
    (just : Being → Prop)
    (assigns : Being → Being → Prop)
    (justlyPlaced : Being → Prop)
    (divine : just god)
    (charge : assigns god spirit)
    (orderLaw : ∀ a b, just a → assigns a b → justlyPlaced b)
    (perversity : ¬ just spirit)
    : (justlyPlaced spirit ∧ ¬ just spirit) ∧ ¬ (∀ x, justlyPlaced x → just x) := by
  have h := orderLaw _ _ divine charge
  exact ⟨⟨h,perversity⟩,fun f => perversity (f _ h)⟩

/-- ST I. 109.2, ad 2 The stronger associate. -/
theorem a_shared_unjust_aim_and_the_greater_strength_of_another_can_explain_obedience_without_friendship
    (Agent : Type)
    (follower leader : Agent)
    (seeksWickedEnd sinner : Agent → Prop)
    (power : Agent → Nat)
    (obeys friend : Agent → Agent → Prop)
    (purpose : seeksWickedEnd follower ∧ seeksWickedEnd leader)
    (wicked : sinner leader ∧ sinner follower)
    (inequality : power follower < power leader)
    (alliance : ∀ a b, seeksWickedEnd a → seeksWickedEnd b → power a < power b → obeys a b)
    (animosity : ¬ friend follower leader)
    : (obeys follower leader ∧ ¬ friend follower leader) ∧ ¬ (∀ a b, a ≠ b → sinner a → sinner b → power a < power b) := by
  have h := alliance _ _ purpose.1 purpose.2 inequality
  exact ⟨⟨h,animosity⟩,fun f => Nat.lt_asymm inequality (f leader follower (fun e => Nat.lt_irrefl _ (e ▸ inequality)) wicked.1 wicked.2)⟩

/-- ST I. 109.2, ad 3 What superior office brings the rebel. -/
theorem presiding_in_evil_can_add_to_misery_while_the_natural_ranking_of_humans_and_angels_is_compared_on_different_premises
    (Being : Type)
    (higher lower humanOne humanTwo : Being)
    (nature wrong misery : Being → Nat)
    (speciesDifference : nature lower < nature higher)
    (humanEquality : nature humanOne = nature humanTwo)
    (leadership : wrong lower < wrong higher)
    (penalty : ∀ a b, wrong a < wrong b → misery a < misery b)
    : (nature humanOne = nature humanTwo ∧ nature lower < nature higher) ∧ misery lower < misery higher ∧ ¬ (∀ a b, nature a < nature b → misery b ≤ misery a) := by
  have m := penalty _ _ leadership
  exact ⟨⟨humanEquality,speciesDifference⟩,m,fun f => Nat.not_le_of_lt m (f _ _ speciesDifference)⟩

end Aquinas.Prima
