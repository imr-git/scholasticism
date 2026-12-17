import Scholasticism.Aquinas.KnowingThatGodIs
import Scholasticism.Aquinas.TheTruthOfAnUtteranceAndItsDirectionToGod

namespace Aquinas.Prima

/-- ST I. 109.4, arg. 1 Does every act of government enlighten its subject?. -/
theorem a_jurisdiction_that_includes_restraining_an_act_need_not_enlighten_the_subject_in_every_exercise
    (Act : Type)
    (restraint : Act)
    (limits governs enlightens : Act → Prop)
    (curb : limits restraint)
    (office : ∀ x, limits x → governs x)
    (darkness : ¬ enlightens restraint)
    : (governs restraint ∧ ¬ enlightens restraint) ∧ ¬ (∀ x, governs x → enlightens x) := by
  have g := office _ curb
  exact ⟨⟨g,darkness⟩,fun f => darkness (f _ g)⟩

/-- ST I. 109.4, arg. 2 The omitted condition for negligence. -/
theorem the_subjects_bad_act_implies_the_superiors_negligence_only_with_a_duty_to_prevent_that_act
    (Act : Type)
    (permitted : Act)
    (wrongful underAuthority mustPrevent negligent : Act → Prop)
    (caseGiven : wrongful permitted ∧ underAuthority permitted)
    (mandate : ¬ mustPrevent permitted)
    (duty : ∀ x, negligent x → mustPrevent x)
    : (wrongful permitted ∧ underAuthority permitted ∧ ¬ negligent permitted) ∧ ¬ (∀ x, wrongful x → underAuthority x → negligent x) := by
  have n := fun h => mandate (duty _ h)
  exact ⟨⟨caseGiven.1,caseGiven.2,n⟩,fun f => n (f _ caseGiven.1 caseGiven.2)⟩

/-- ST I. 109.4, arg. 3 Which ordering does the instance disprove?. -/
theorem a_higher_natural_grade_in_one_of_the_fallen_refutes_a_universal_natural_ranking_only
    (Spirit : Type)
    (faithful fallen : Spirit)
    (holy rebellious : Spirit → Prop)
    (rank : Spirit → Nat)
    (kinds : holy faithful ∧ rebellious fallen)
    (inequality : rank faithful < rank fallen)
    : (∃ x y, holy x ∧ rebellious y ∧ rank x < rank y) ∧ ¬ (∀ x y, holy x → rebellious y → rank y ≤ rank x) := by
  exact ⟨⟨faithful,fallen,kinds.1,kinds.2,inequality⟩,fun f => Nat.not_le_of_lt inequality (f _ _ kinds.1 kinds.2)⟩

/-- ST I. 109.4, s. c. The two last steps in Augustine’s argument. -/
theorem the_government_of_a_fallen_rational_spirit_through_a_just_rational_spirit_remains_under_the_creator_in_augustines_series
    (Being : Type)
    (god holy fallen : Being)
    (governs : Being → Being → Prop)
    (rational just : Being → Prop)
    (agents : rational holy ∧ rational fallen)
    (character : just holy ∧ ¬ just fallen)
    (higher : governs god holy)
    (augustine : ∀ a b, rational a → rational b → just a → ¬ just b → governs a b)
    (transitive : ∀ a b c, governs a b → governs b c → governs a c)
    : (governs holy fallen ∧ governs god holy ∧ governs god fallen) ∧ holy ≠ fallen := by
  have g := augustine _ _ agents.1 agents.2 character.1 character.2
  exact ⟨⟨g,higher,transitive _ _ _ higher g⟩,fun e => character.2 (e ▸ character.1)⟩

/-- ST I. 109.4, s. c. How much the Powers restrain. -/
theorem gregorys_restraining_office_prevents_the_full_extent_of_a_hostile_aim_without_requiring_the_cessation_of_all_trials
    (Trial : Type)
    (trial : Trial)
    (desired actual : Trial → Nat)
    (remaining : 0 < actual trial)
    (restrained : actual trial < desired trial)
    : (0 < actual trial ∧ actual trial < desired trial) ∧ ¬ (∀ x, actual x < desired x → actual x = 0) := by
  exact ⟨⟨remaining,restrained⟩,fun f => (Nat.ne_of_gt remaining) (f _ restrained)⟩

/-- ST I. 109.4, co. Precedence by the end in which the ruler participates. -/
theorem participation_in_the_divine_end_can_ground_authority_over_a_subject_who_has_more_natural_power
    (Spirit : Type)
    (holy fallen : Spirit)
    (enjoys : Spirit → Prop)
    (exceeds governs : Spirit → Spirit → Prop)
    (power : Spirit → Nat)
    (beatitude : enjoys holy)
    (deprivation : ¬ enjoys fallen)
    (dignity : ∀ a b, enjoys a → ¬ enjoys b → exceeds a b)
    (orderLaw : ∀ a b, exceeds a b → governs a b)
    (natural : power holy < power fallen)
    : (governs holy fallen ∧ power holy < power fallen) ∧ ¬ (∀ a b, governs a b → power b ≤ power a) := by
  have h := angelic_governance_follows_participation_in_the_divine_end Spirit holy fallen enjoys exceeds governs beatitude deprivation dignity orderLaw
  exact ⟨⟨h,natural⟩,fun f => Nat.not_le_of_lt natural (f _ _ h)⟩

/-- ST I. 109.4, ad 1 The assessor and the executioner. -/
theorem the_same_sentence_can_be_illuminating_in_the_revealers_direction_and_received_for_a_contrary_end
    (Role Message : Type)
    (revealer hearer : Role)
    (order : Message)
    (received directs illumes : Role → Message → Prop)
    (common : received revealer order ∧ received hearer order)
    (purposes : directs revealer order ∧ ¬ directs hearer order)
    (account : ∀ a m, illumes a m ↔ received a m ∧ directs a m)
    : (illumes revealer order ∧ ¬ illumes hearer order) ∧ revealer ≠ hearer ∧ ¬ (∀ a b m, received a m → received b m → illumes a m → illumes b m) := by
  have good := (account _ _).2 ⟨common.1,purposes.1⟩
  have bad := fun h => purposes.2 ((account _ _).1 h).2
  exact ⟨⟨good,bad⟩,fun e => bad (e ▸ good),fun f => bad (f _ _ _ common.1 common.2 good)⟩

/-- ST I. 109.4, ad 2 Wisdom’s permission and the minister’s commission. -/
theorem permission_of_a_particular_evil_for_a_further_good_excludes_a_universal_duty_of_ministers_to_prevent_every_harm
    (Event Good : Type)
    (evil permitted blocks : Event → Prop)
    (good : Good → Prop)
    (canDraw : Event → Good → Prop)
    (caseGiven : ∃ e, evil e ∧ permitted e)
    (providence : ∀ e, permitted e → evil e → (∃ g, good g ∧ canDraw e g))
    (commission : ∀ e, permitted e → ¬ blocks e)
    : (∃ e g, evil e ∧ good g ∧ canDraw e g ∧ ¬ blocks e) ∧ ¬ (∀ e, evil e → blocks e) := by
  have h := Aquinas.KnowingThatGodIs.permission_of_an_evil_can_satisfy_the_condition_of_good_providence evil good permitted canDraw caseGiven providence
  obtain ⟨e,g,he,hp,hg,draw⟩ := h.1
  exact ⟨⟨e,g,he,hg,draw,commission _ hp⟩,fun f => commission _ hp (f _ he)⟩

/-- ST I. 109.4, ad 3 The force of the commission. -/
theorem the_authority_of_divine_justice_can_reverse_the_comparison_of_natural_power_without_reversing_the_natural_ranks
    (Spirit : Type)
    (holy fallen : Spirit)
    (natural delegated : Spirit → Nat)
    (judges : Spirit → Spirit → Prop)
    (nature : natural holy < natural fallen)
    (higherJustice : natural fallen < delegated holy)
    (commission : ∀ a b, natural b < delegated a → judges a b)
    : (natural holy < delegated holy ∧ judges holy fallen) ∧ ¬ (∀ a b, judges a b → natural b ≤ natural a) := by
  have j := commission _ _ higherJustice
  exact ⟨⟨Nat.lt_trans nature higherJustice,j⟩,fun f => Nat.not_le_of_lt nature (f _ _ j)⟩

/-- ST I. 109.4, ad 3 What the two analogies license. -/
theorem judging_every_salvific_question_correctly_leaves_open_a_different_subject_outside_the_scope_of_the_pauline_commentary
    (Matter : Type)
    (act spiritual outside : Matter)
    (ethical salvific judges defaultOpen : Matter → Prop)
    (subjects : ethical act ∧ salvific spiritual)
    (limits : ¬ ethical outside ∧ ¬ salvific outside)
    (virtue : ∀ x, ethical x → judges x)
    (spirit : ∀ x, salvific x → judges x)
    (openCase : defaultOpen outside ∧ ¬ judges outside)
    : (judges act ∧ judges spiritual ∧ defaultOpen outside) ∧ ¬ (∀ x, judges x) ∧ ¬ (∀ x, ethical x ∨ salvific x) := by
  exact ⟨⟨virtue _ subjects.1,spirit _ subjects.2,openCase.1⟩,fun f => openCase.2 (f _),fun f => (f outside).elim limits.1 limits.2⟩

end Aquinas.Prima
