import Scholasticism.Aquinas.OneActOfLoveAndUnequalGifts

namespace Aquinas.Prima

/-- ST I. 20.4, arg. 1 The Son delivered up for all. -/
theorem giving_the_son_for_humanity_would_rank_humanity_above_him_only_if_a_gift_for_another_determined_overall_preference
    (Kind : Type)
    (christ humanity : Kind)
    (givenFor lovedMore better : Kind → Kind → Prop)
    (paul : givenFor christ humanity)
    (excellence : better christ humanity)
    (transfer : ∀ x y, givenFor x y → lovedMore y x)
    : better christ humanity ∧ lovedMore humanity christ := ⟨excellence,transfer _ _ paul⟩

/-- ST I. 20.4, arg. 2 Taking hold of Abraham’s descendants. -/
theorem the_inference_from_help_given_to_abrahams_descendants_to_their_higher_rank_requires_an_additional_rule
    (Kind : Type)
    (angel human : Kind)
    (ranksAbove : Kind → Kind → Prop)
    (natureAssumed : Kind → Prop)
    (preferred : Kind → Kind → Prop)
    (psalm : ranksAbove angel human)
    (hebrews : natureAssumed human ∧ ¬ natureAssumed angel)
    (transfer : ∀ x y, natureAssumed x → ¬ natureAssumed y → preferred x y)
    : ranksAbove angel human ∧ preferred human angel := ⟨psalm,transfer _ _ hebrews.1 hebrews.2⟩

/-- ST I. 20.4, arg. 3 Who loves, and who is loved?. -/
theorem the_peter_and_john_objection_uses_two_independent_comparisons_of_love_in_opposite_directions
    (Kind : Type)
    (peter john : Kind)
    (lovesMoreChrist moreLovedByChrist better : Kind → Kind → Prop)
    (witnesses : lovesMoreChrist peter john ∧ moreLovedByChrist john peter)
    (merit : ∀ x y, lovesMoreChrist x y → better x y)
    (favor : ∀ x y, moreLovedByChrist x y → better x y)
    (strict : ∀ x y, better x y → ¬ better y x)
    : False := strict _ _ (merit _ _ witnesses.1) (favor _ _ witnesses.2)

/-- ST I. 20.4, arg. 4 The plank after shipwreck and the sheep recovered. -/
theorem greater_joy_at_repentance_would_invert_the_rank_of_innocence_only_if_joy_measured_intrinsic_worth_alone
    (Kind : Type)
    (innocent penitent : Kind)
    (moreExcellent greaterJoy lovedMore : Kind → Kind → Prop)
    (plank : moreExcellent innocent penitent)
    (sheep : greaterJoy penitent innocent)
    (transfer : ∀ x y, greaterJoy x y → lovedMore x y)
    : moreExcellent innocent penitent ∧ lovedMore penitent innocent := ⟨plank,transfer _ _ sheep⟩

/-- ST I. 20.4, arg. 5 Present justice and final beatitude. -/
theorem judging_from_present_rectitude_alone_can_reverse_the_comparison_based_on_the_final_good_given
    (Kind : Type)
    (justNow sinner : Kind)
    (presentlyBetter greaterFinalGift : Kind → Kind → Prop)
    (current : presentlyBetter justNow sinner)
    (endRule : greaterFinalGift sinner justNow)
    (strict : ∀ x y, greaterFinalGift x y → ¬ greaterFinalGift y x)
    : ¬ (∀ x y, presentlyBetter x y → greaterFinalGift x y) := fun h => strict _ _ endRule (h _ _ current)

/-- ST I. 20.4, s. c. Likeness and the good. -/
theorem the_appeal_to_likeness_requires_a_comparative_principle_beyond_the_proverb_in_sirach
    (Kind : Type)
    (better moreLikeGod moreLoved : Kind → Kind → Prop)
    (participation : ∀ x y, better x y → moreLikeGod x y)
    (attraction : ∀ x y, moreLikeGod x y → moreLoved x y)
    : ∀ x y, better x y → moreLoved x y := fun x y h => attraction _ _ (participation _ _ h)

/-- ST I. 20.4, co. A comparison grounded in the gift. -/
theorem the_greater_good_received_yields_greater_love_in_the_sense_established_by_the_previous_article
    (Person Kind : Type)
    (given intended : Person → Kind)
    (greater : Kind → Kind → Prop)
    (lovedMore : Person → Person → Prop)
    (source : ∀ x, intended x = given x)
    (meaning : ∀ x y, greater (intended x) (intended y) → lovedMore x y)
    : ∀ x y, greater (given x) (given y) → lovedMore x y := greater_good_entails_greater_love_as_to_effect Person Kind given intended greater lovedMore source meaning

/-- ST I. 20.4, ad 1 The name above every name. -/
theorem the_honor_conferred_on_christ_and_his_victory_survive_his_being_given_for_others
    (Kind : Type)
    (christ rest : Kind)
    (given intended : Kind → Nat)
    (lovedMore : Kind → Kind → Prop)
    (givenFor : Kind → Kind → Prop)
    (source : ∀ x, intended x = given x)
    (meaning : ∀ x y, intended y < intended x → lovedMore x y)
    (eminence : given rest < given christ)
    (offering : givenFor christ rest)
    : lovedMore christ rest ∧ givenFor christ rest := ⟨the_greater_good_received_yields_greater_love_in_the_sense_established_by_the_previous_article Kind Nat given intended (fun a b => b < a) lovedMore source meaning _ _ eminence,offering⟩

/-- ST I. 20.4, ad 2 Nature, grace, and the assumed humanity. -/
theorem angelic_superiority_in_nature_does_not_impose_a_uniform_ranking_in_grace_and_glory
    (Kind : Type)
    (angel human higherHuman lowerAngel : Kind)
    (angelic humanKind : Kind → Prop)
    (glory : Kind → Nat)
    (kinds : angelic angel ∧ humanKind human ∧ humanKind higherHuman ∧ angelic lowerAngel)
    (greaterAngel : glory human < glory angel)
    (greaterHuman : glory lowerAngel < glory higherHuman)
    : ¬ (∀ a h, angelic a → humanKind h → glory h ≤ glory a) ∧ ¬ (∀ a h, angelic a → humanKind h → glory a ≤ glory h) := ⟨fun r => Nat.not_le_of_gt greaterHuman (r _ _ kinds.2.2.2 kinds.2.2.1),fun r => Nat.not_le_of_gt greaterAngel (r _ _ kinds.1 kinds.2.1)⟩

/-- ST I. 20.4, ad 2 A remedy proportioned to need. -/
theorem greater_treatment_given_to_the_sick_servant_does_not_measure_greater_dignity_than_the_healthy_son
    (Kind : Type)
    (servant son : Kind)
    (remedyCost antecedentRank : Kind → Nat)
    (expense : remedyCost son < remedyCost servant)
    (rank : antecedentRank servant ≤ antecedentRank son)
    : ¬ (∀ x y, remedyCost y < remedyCost x → antecedentRank y < antecedentRank x) := fun h => Nat.not_lt_of_ge rank (h _ _ expense)

/-- ST I. 20.4, ad 2 Healing, creaturely rank, and a promised end. -/
theorem augustines_comparison_of_the_human_remedy_and_the_holy_angels_distinguishes_three_orders
    (Kind : Type)
    (human angel : Kind)
    (remedy need byNature promised : Kind → Nat)
    (healing : remedy angel < remedy human)
    (illness : need angel < need human)
    (orderOfNature : byNature human < byNature angel)
    (commonEnd : promised human = promised angel)
    : need angel < need human ∧ ¬ (promised angel < promised human) ∧ ¬ (∀ x y, remedy x < remedy y → byNature x < byNature y) := by
  have h := Lombard.receiving_a_greater_remedy_can_manifest_greater_need_without_entailing_superiority_to_the_holy_angels human angel remedy need byNature promised healing illness orderOfNature commonEnd
  exact ⟨h.1.2,h.2.2⟩

/-- ST I. 20.4, ad 3 Augustine’s two lives. -/
theorem peter_and_john_as_figures_of_two_lives_supply_different_respects_for_greater_love
    (Kind : Type)
    (action contemplation : Kind)
    (longing duration : Kind → Nat)
    (pilgrim : longing contemplation < longing action)
    (permanence : duration action < duration contemplation)
    : ¬ (∀ x y, longing y < longing x → duration y < duration x) := fun h => Nat.lt_asymm permanence (h _ _ pilgrim)

/-- ST I. 20.4, ad 3 The Church and the mother of Jesus. -/
theorem pastoral_charge_and_personal_intimacy_can_support_opposite_comparisons_without_opposite_judgments_of_charity
    (Kind : Type)
    (peter john : Kind)
    (members personal : Kind → Nat)
    (flock : members john < members peter)
    (mother : personal peter < personal john)
    : ¬ (∀ x y, members y < members x → personal y < personal x) := fun r => Nat.lt_asymm mother (r _ _ flock)

/-- ST I. 20.4, ad 3 Visible signs and distinct gifts. -/
theorem visible_fervor_and_familiarity_do_not_determine_hidden_charity_without_a_further_comparison
    (Kind : Type)
    (first second : Kind)
    (outward inward : Kind → Nat)
    (appearances : outward first = outward second)
    (interior : inward first ≠ inward second)
    : ¬ (∀ p q, outward p = outward q → inward p = inward q) := fun rule => interior (rule _ _ appearances)

/-- ST I. 20.4, ad 4 Recovery, innocence, and renewed zeal. -/
theorem greater_joy_at_a_recovery_can_follow_greater_renewed_fervor_while_equal_grace_leaves_innocence_preferable
    (Kind : Type)
    (vigorous other innocent : Kind)
    (penitent : Kind → Prop)
    (grace : Kind → Nat)
    (restored : penitent vigorous ∧ penitent other)
    (recovery : grace innocent < grace vigorous)
    (comparison : grace other ≤ grace innocent)
    : (∃ p, penitent p ∧ grace innocent < grace p) ∧ ¬ (∀ p, penitent p → grace innocent < grace p) := ⟨⟨vigorous,restored.1,recovery⟩,fun all => Nat.not_lt_of_ge comparison (all _ restored.2)⟩

/-- ST I. 20.4, ad 4 A hundred marks for a poor person or a king. -/
theorem the_same_hundred_marks_form_a_greater_relative_gift_against_a_smaller_stock
    (poor king : Nat)
    (positive : 0 < poor)
    (disparity : poor < king)
    : 0 < king ∧ 100 * poor < 100 * king := by omega

/-- ST I. 20.4, ad 5 A time index for the two persons compared. -/
theorem present_and_future_goodness_must_be_compared_at_the_dates_when_their_goods_are_given
    (Kind : Type)
    (now later : Kind)
    (justPerson sinner : Kind → Nat)
    (present : sinner now < justPerson now)
    (finalGift : justPerson later < sinner later)
    : now ≠ later ∧ ¬ (∀ t, sinner t ≤ justPerson t) := by
  refine ⟨?_,fun h => Nat.not_le_of_gt finalGift (h _)⟩
  intro eq
  subst later
  exact Nat.lt_asymm present finalGift

end Aquinas.Prima
