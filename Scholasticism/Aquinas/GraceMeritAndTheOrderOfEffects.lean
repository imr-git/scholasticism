import Scholasticism.Aquinas.TheOrderOfLoveChoiceAndDirection

namespace Aquinas.Prima

/-- ST I. 23.5, arg. 1 The gloss attributed to Ambrose. -/
theorem a_foreseen_return_supports_an_inference_to_merit_only_if_the_return_is_an_independent_ground_of_the_gift
    (Kind : Type)
    (returning : Kind)
    (foreknown wholehearted mercy followsIndependently : Kind → Prop)
    (returnToGod : foreknown returning ∧ wholehearted returning)
    (gloss : ∀ x, foreknown x → wholehearted x → mercy x)
    (independence : ∀ x, foreknown x → wholehearted x → mercy x → followsIndependently x)
    : mercy returning ∧ followsIndependently returning := by
  have h := gloss _ returnToGod.1 returnToGod.2
  exact ⟨h,independence _ returnToGod.1 returnToGod.2 h⟩

/-- ST I. 23.5, arg. 2 A reason for mercy. -/
theorem the_presumption_that_only_foreseen_merit_can_explain_rational_choice_is_an_exhaustiveness_assumption
    (Kind : Type)
    (reason foreseenMerit : Kind → Prop)
    (intelligible : ∃ r, reason r)
    (alternatives : ∀ r, reason r → foreseenMerit r)
    : ∃ r, reason r ∧ foreseenMerit r := by
  obtain ⟨r,h⟩ := intelligible
  exact ⟨r,h,alternatives _ h⟩

/-- ST I. 23.5, arg. 3 Which equalities would require equal gifts?. -/
theorem equal_nature_and_original_condition_explain_unequal_gifts_by_personal_merit_only_under_a_rule_for_equal_deserts
    (Kind : Type)
    (first second : Kind)
    (nature originalCondition merit gift : Kind → Nat)
    (commonNature : nature first = nature second)
    (commonState : originalCondition first = originalCondition second)
    (difference : gift first ≠ gift second)
    (ruleOfJustice : ∀ x y, nature x = nature y → originalCondition x = originalCondition y → merit x = merit y → gift x = gift y)
    : merit first ≠ merit second := fun same => difference (ruleOfJustice _ _ commonNature commonState same)

/-- ST I. 23.5, s. c. What Titus 3:5 excludes. -/
theorem tituss_exclusion_of_works_reaches_the_decree_if_an_external_meritorious_ground_would_also_ground_salvation
    (Kind : Type)
    (priorWork groundsSalvation groundsPlan : Kind → Prop)
    (titus : ∀ w, priorWork w → ¬ groundsSalvation w)
    (sameGift : ∀ w, groundsPlan w → groundsSalvation w)
    : ¬ (∃ w, priorWork w ∧ groundsPlan w) := fun ⟨w,prior,why⟩ => titus w prior (sameGift _ why)

/-- ST I. 23.5, co. The range of the denial about Jacob and Esau. -/
theorem pauls_exclusion_of_all_prenatal_works_blocks_a_former_life_account_where_a_restriction_to_this_life_would_not
    (Person Kind : Type)
    (jacob esau : Person)
    (didBefore meritsBy : Person → Kind → Prop)
    (jacobNone : ∀ e, ¬ didBefore jacob e)
    (esauNone : ∀ e, ¬ didBefore esau e)
    (merit : ∀ p e, meritsBy p e → didBefore p e)
    : ¬ (∃ e, meritsBy jacob e ∨ meritsBy esau e) := by
  have h := Lombard.absence_of_prior_deeds_excludes_a_prenatal_merit_of_choice jacob esau didBefore meritsBy jacobNone esauNone merit
  exact fun ⟨e,case⟩ => case.elim (h.1 e) (h.2 e)

/-- ST I. 23.5, co. The proposed first step from unaided human power. -/
theorem the_earliest_saving_thought_cannot_be_an_unassisted_initiative_if_thought_itself_depends_on_grace
    (Kind : Type)
    (firstStep savingThought aided unassisted : Kind → Prop)
    (requires : Kind → Kind → Prop)
    (priority : ∀ s, firstStep s → (∃ t, savingThought t ∧ unassisted t ∧ requires s t))
    (sufficiency : ∀ t, savingThought t → aided t)
    (opposition : ∀ t, aided t → ¬ unassisted t)
    : ¬ (∃ s, firstStep s) := by
  rintro ⟨s,p⟩
  obtain ⟨t,think,alone,_⟩ := priority s p
  exact opposition _ (sufficiency _ think) alone

/-- ST I. 23.5, co. The king’s gift and the rider’s use. -/
theorem the_free_use_of_a_gift_can_itself_be_inside_the_effect_of_grace
    (Kind : Type)
    (faith work : Kind)
    (human voluntary aided independentMerit : Kind → Prop)
    (believes : human faith)
    (doesWork : human work)
    (agency : ∀ e, human e → voluntary e)
    (grace : ∀ e, human e → aided e)
    (outside : ∀ e, independentMerit e → ¬ aided e)
    : (voluntary faith ∧ ¬ independentMerit faith) ∧ (voluntary work ∧ ¬ independentMerit work) ∧ ¬ (∀ e, voluntary e → ¬ aided e) := by
  have h := Lombard.faith_and_works_can_be_attributed_to_a_willing_recipient_and_to_the_giver_who_prepares_the_will faith work human voluntary aided believes doesWork agency grace
  have f := Lombard.gratuitous_justifying_grace_cannot_make_a_prior_claim_to_predestination_out_of_its_own_effect faith aided independentMerit h.1.2 outside
  exact ⟨⟨h.1.1,f⟩,⟨h.2.1.1,fun m => outside _ m h.2.1.2⟩,h.2.2⟩

/-- ST I. 23.5, co. Final and meritorious ordering among the effects. -/
theorem two_particular_effects_can_have_distinct_causal_roles_without_assigning_the_whole_an_external_human_ground
    (Kind : Type)
    (grace merit glory : Kind)
    (forEnd disposesTo : Kind → Kind → Prop)
    (saving inside externalGround : Kind → Prop)
    (endOfGift : forEnd grace glory)
    (desert : disposesTo merit glory)
    (totality : ∀ e, saving e → inside e)
    (externality : ∀ e, externalGround e → ¬ inside e)
    : (forEnd grace glory ∧ disposesTo merit glory) ∧ ¬ (∃ e, saving e ∧ externalGround e) := by
  have h := merit_cannot_be_an_external_ground_of_the_whole_gift Kind saving inside externalGround totality externality
  exact ⟨⟨endOfGift,desert⟩,fun ⟨e,s,x⟩ => h _ s x⟩

/-- ST I. 23.5, ad 1 The qualification of the Pauline gloss. -/
theorem foreseen_good_use_can_explain_the_gift_as_its_end_without_being_an_earlier_merit
    (Kind : Type)
    (grant use : Kind)
    (givenFor depends : Kind → Kind → Prop)
    (priorMerit : Kind → Prop)
    (purpose : givenFor grant use)
    (help : depends use grant)
    (prior : ∀ x, priorMerit x → ¬ depends x grant)
    : givenFor grant use ∧ ¬ priorMerit use := ⟨purpose,fun m => prior _ m help⟩

/-- ST I. 23.5, ad 2 Two explanatory scopes. -/
theorem a_first_source_of_the_order_and_a_local_reason_between_two_effects_answer_different_questions
    (Kind : Type)
    (earlier later goodness : Kind)
    (included : Kind → Prop)
    (fromSource explains : Kind → Kind → Prop)
    (parts : included earlier ∧ included later)
    (order : explains earlier later)
    (total : ∀ x, included x → fromSource x goodness)
    : explains earlier later ∧ fromSource earlier goodness ∧ fromSource later goodness := ⟨order,total _ parts.1,total _ parts.2⟩

/-- ST I. 23.5, ad 3 The builder’s two stones. -/
theorem the_order_of_a_wall_can_require_two_places_without_selecting_which_interchangeable_stone_fills_each
    (Person Kind : Type)
    (left right : Kind)
    (stone other : Person)
    (fits : Person → Kind → Prop)
    (places : left ≠ right)
    (first : fits stone left ∧ fits stone right)
    (second : fits other left ∧ fits other right)
    (separate : stone ≠ other)
    : ((fits stone left ∧ fits other right) ∧ (fits other left ∧ fits stone right)) ∧ ¬ (∀ k, fits stone k → k = left) ∧ stone ≠ other := ⟨⟨⟨first.1,second.2⟩,⟨second.1,first.2⟩⟩,fun uniform => places (uniform _ first.2).symm,separate⟩

/-- ST I. 23.5, ad 3 The householder and the daily wage. -/
theorem granting_unequal_surpluses_can_leave_each_workers_agreed_due_intact
    (Kind : Type)
    (early late : Kind)
    (paid baseline : Kind → Nat)
    (coin : paid early = paid late)
    (fairEarly : baseline early ≤ paid early)
    (fairLate : baseline late ≤ paid late)
    (differentLabor : baseline late < baseline early)
    : baseline early ≤ paid early ∧ baseline late ≤ paid late ∧ paid early - baseline early < paid late - baseline late := by
  have a := coin
  have b := fairEarly
  have c := fairLate
  have d := differentLabor
  omega

end Aquinas.Prima
