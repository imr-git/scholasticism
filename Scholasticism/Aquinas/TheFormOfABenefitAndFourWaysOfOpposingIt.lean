import Scholasticism.Aquinas.GratitudeAndBenefit
import Scholasticism.Aquinas.ARepeatedFaultAndTheGroundOfAFormerPardon

namespace Aquinas.TheFormOfABenefitAndFourWaysOfOpposingIt

/-- III.88.2, arg. 1. The objection cites blasphemy and sin against the Holy Spirit as offenses that can exceed a named case in gravity. It questions the classification only if the four are identified by absolute gravity. -/
theorem a_graver_offense_outside_the_four_named_cases_disproves_their_exhaustion_of_the_gravest_cases
    {F : Type}
    (listed other : F)
    (inFour : F → Prop)
    (graver : F → F → Prop)
    (members : inFour listed ∧ ¬ inFour other)
    (comparison : graver other listed) :
    ¬ (∀ x y, inFour y → graver x y → inFour x) := fun all => members.2 (all _ _ members.1 comparison)

/-- III.88.2, ad 1. Aquinas says the distinguishing mark is the directly opposed form of the benefit. The existence of a graver fault need not place it among the faults marked by this direct relation. -/
theorem direct_opposition_to_the_form_of_a_pardon_is_a_different_ordering_from_absolute_gravity
    {F : Type}
    (direct other : F)
    (againstForm : F → Prop)
    (graver : F → F → Prop)
    (specific : againstForm direct)
    (lessDirect : ¬ againstForm other)
    (greater : graver other direct) :
    (againstForm direct ∧ graver other direct) ∧ ¬ (∀ x y, againstForm y → graver x y → againstForm x) := ⟨⟨specific,greater⟩,fun all => lessDirect (all _ _ specific greater)⟩

/-- III.88.2, arg. 2. The objection adopts Rabanus’s extension of the full debt to the original debt. It next adds the light debts of the Lord’s Prayer and proposes a converse from the type of fault that can be recalled to the type of act causing recall. -/
theorem rabanuss_inclusion_of_a_forgiven_original_debt_prevents_restricting_all_the_debt_in_matthew_to_deeds_after_baptism
    {D : Type}
    (original subsequent : D)
    (owedOriginally aroseAfterBaptism includedInWhole demanded : D → Prop)
    (origin : owedOriginally original)
    (prior : ¬ aroseAfterBaptism original)
    (later : aroseAfterBaptism subsequent)
    (oldIncluded : ∀ d, owedOriginally d → includedInWhole d)
    (newIncluded : ∀ d, aroseAfterBaptism d → includedInWhole d)
    (whole : ∀ d, includedInWhole d → demanded d) :
    (demanded original ∧ demanded subsequent) ∧ ¬ (∀ d, demanded d → aroseAfterBaptism d) := Lombard.rabanuss_reading_of_the_entire_debt_includes_the_original_debt_forgiven_at_baptism original subsequent owedOriginally aroseAfterBaptism includedInWhole demanded origin prior later oldIncluded newIncluded whole

/-- III.88.2, ad 2. The reply distinguishes the prior faults for which pardon was granted from the later fault by which the gift is opposed. A past venial fault can appear on the first side. A present venial fault, acting beside the end without aversion, lacks the opposition required on the second. -/
theorem a_past_venial_fault_can_fall_within_the_scope_of_a_benefit_despised_by_a_later_mortal_act_without_a_new_venial_fault_having_that_same_effect
    {F A : Type}
    (oldLight : F)
    (newLight laterGrave : A)
    (pardoned : F → Prop)
    (despises : A → Prop)
    (aggravatedBy : A → F → Prop)
    (old : pardoned oldLight)
    (newAct : despises laterGrave ∧ ¬ despises newLight)
    (effect : ∀ a f, pardoned f → (aggravatedBy a f ↔ despises a)) :
    aggravatedBy laterGrave oldLight ∧ ¬ aggravatedBy newLight oldLight := ⟨(effect _ _ old).2 newAct.1,fun h => newAct.2 ((effect _ _ old).1 h)⟩

/-- III.88.2, arg. 3. The objection treats preservation from sin as a benefit of grace, invoking Augustine’s Confessions. Its conclusion uses absolute magnitude as a sufficient measure of later ingratitude. -/
theorem innocence_as_a_greater_absolute_gift_would_entail_greater_ingratitude_only_if_the_recipient_added_no_other_respect_of_comparison
    {G : Type}
    (innocence pardon : G)
    (greaterGift greaterIngratitude : G → G → Prop)
    (preservation : greaterGift innocence pardon)
    (inference : ∀ a b, greaterGift a b → greaterIngratitude a b) :
    greaterIngratitude innocence pardon := inference _ _ preservation

/-- III.88.2, ad 3. Aquinas uses the two rankings already distinguished in II–II.106.2. The second remedy is a lesser absolute good relative to unbroken innocence, but for the recipient who has offended it is more gratuitous. -/
theorem a_greater_gift_of_preservation_in_itself_can_coexist_with_a_more_gratuitous_pardon_for_an_unworthy_recipient
    {G : Type}
    (preservation pardon : G)
    (greaterAbsolutely moreGratuitousForRecipient : G → G → Prop)
    (magnitude : greaterAbsolutely preservation pardon)
    (gratuity : moreGratuitousForRecipient pardon preservation)
    (asymmetric : ∀ a c, moreGratuitousForRecipient a c → ¬ moreGratuitousForRecipient c a) :
    (greaterAbsolutely preservation pardon ∧ moreGratuitousForRecipient pardon preservation) ∧ ¬ (∀ a c, greaterAbsolutely a c → moreGratuitousForRecipient a c) := ⟨⟨magnitude,gratuity⟩,Aquinas.GratitudeAndBenefit.magnitude_of_the_gift_and_gratuity_relative_to_the_recipient_can_rank_differently greaterAbsolutely moreGratuitousForRecipient preservation pardon magnitude gratuity asymmetric⟩

/-- III.88.2, s. c.. The counterauthority takes Matthew 18 as Gregory interprets it. The form of the giver’s benefit was remission of a debt. The recipient who will not release a fellow servant acts directly against that form. -/
theorem refusal_to_forgive_a_fellow_servant_can_be_measured_against_the_form_of_the_gift_the_servant_previously_received
    {A : Type}
    (refusal : A)
    (opposesForm opposesBenefit aggravates : A → Prop)
    (parallelDebt : opposesForm refusal)
    (specialCase : ∀ a, opposesForm a → opposesBenefit a)
    (ingratitude : ∀ a, opposesBenefit a → aggravates a) :
    opposesForm refusal ∧ aggravates refusal := Aquinas.Tertia.refusal_to_forgive_can_oppose_both_a_benefit_and_the_specific_form_of_that_benefit A refusal opposesForm opposesBenefit aggravates parallelDebt specialCase ingratitude

/-- III.88.2, co.. The giver remits debts. The recipient turns to God in faith, rejects sin, and intends to submit to the keys in confession. Hatred, apostasy, regret at having repented, and contempt for confession respectively oppose these elements. -/
theorem the_four_listed_oppositions_can_be_derived_from_the_givers_remission_and_three_elements_on_the_recipients_side
    {A B : Type}
    (hatred apostasy regret contempt : A)
    (remission faith rejection submission : B)
    (opposes : A → B → Prop)
    (component : B → Prop)
    (special : A → Prop)
    (forms : component remission ∧ component faith ∧ component rejection ∧ component submission)
    (oppositions : opposes hatred remission ∧ opposes apostasy faith ∧ opposes regret rejection ∧ opposes contempt submission)
    (ruleForm : ∀ a b, opposes a b → component b → special a) :
    special hatred ∧ special apostasy ∧ special regret ∧ special contempt := ⟨ruleForm _ _ oppositions.1 forms.1,ruleForm _ _ oppositions.2.1 forms.2.1,ruleForm _ _ oppositions.2.2.1 forms.2.2.1,ruleForm _ _ oppositions.2.2.2 forms.2.2.2⟩

end Aquinas.TheFormOfABenefitAndFourWaysOfOpposingIt
