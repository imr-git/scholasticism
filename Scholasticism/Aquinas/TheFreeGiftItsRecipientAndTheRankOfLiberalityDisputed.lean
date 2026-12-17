import Scholasticism.Aquinas.TheProperUseOfWealthAndTheGiversDispositionDisputed

namespace Aquinas.TheFreeGiftItsRecipientAndTheRankOfLiberalityDisputed

/-- II-II.117.4, arg. 1. The objector notes that those unfamiliar with want may spend more readily. Its conclusion requires the stronger claim that prudent direction must always favor preservation over expenditure. -/
theorem the_objection_from_prudence_presupposes_that_retaining_resources_is_always_more_prudent_than_giving
    {A : Type}
    (prudent prefersGiving : A → Prop)
    (act : A)
    (direction : prudent act)
    (priority : ∀ a, prudent a → ¬ prefersGiving a) :
    ¬ prefersGiving act := priority act direction

/-- II-II.117.4, arg. 2. The objection notes that a liberal person sometimes regrets what was given and refrains from giving to everyone. This would displace giving as the chief act only if every instance were desirable. -/
theorem the_inference_from_regretting_a_gift_requires_that_the_liberal_person_should_welcome_every_gift_without_qualification
    {P : Type}
    (principallyGives regretsSomeGift : P → Prop)
    (giver : P)
    (experience : regretsSomeGift giver)
    (disputed : ∀ p, principallyGives p → ¬ regretsSomeGift p) :
    ¬ principallyGives giver := fun h => disputed giver h experience

/-- II-II.117.4, arg. 3. The objector supposes that someone primarily committed to giving would employ every means of increasing the capacity to give. The argument depends on that unrestricted principle about means. -/
theorem the_objection_from_not_asking_others_for_money_requires_using_every_available_means_to_a_principal_end
    {P : Type}
    (principallyGives solicits : P → Prop)
    (giver : P)
    (notRequesting : ¬ solicits giver)
    (everyMeans : ∀ p, principallyGives p → solicits p) :
    ¬ principallyGives giver := fun h => notRequesting (everyMeans giver h)

/-- II-II.117.4, arg. 4. The objection gives personal expenses priority over giving by appealing to an obligation to provide for oneself. Its conclusion presupposes agreement between that order and the distinctive act of liberal virtue. -/
theorem the_priority_of_self_provision_would_set_the_principal_act_of_liberality_only_if_its_order_fixed_the_order_of_virtue
    {A : Type}
    (priorDuty chiefExercise : A → A → Prop)
    (expense gift : A)
    (naturalProvision : priorDuty expense gift)
    (transfer : ∀ a b, priorDuty a b → chiefExercise a b) :
    chiefExercise expense gift := transfer expense gift naturalProvision

/-- II-II.117.4, s. c.. The contrary invokes Ethics 4 on the liberal person’s excellence in giving. The claim about primacy concerns the proper exercise of the virtue and is consistent with attention to other uses. -/
theorem aristotles_praise_of_giving_identifies_the_principal_exercise_of_liberality_in_his_account
    {A : Type}
    (especiallyPraised chiefExercise : A → Prop)
    (giving : A)
    (ethics : especiallyPraised giving)
    (classification : ∀ a, especiallyPraised a → chiefExercise a) :
    chiefExercise giving := classification giving ethics

/-- II-II.117.4, ad 1. Aquinas treats inexperience of want as capable of removing a fear which hinders giving. An absence of this impediment is compatible with easy expenditure lacking the stable virtuous disposition. -/
theorem removing_an_obstacle_to_giving_does_not_suffice_for_possession_of_the_virtue
    {P : Type}
    (unobstructed stableLiberalDisposition : P → Prop)
    (heir : P)
    (unimpeded : unobstructed heir)
    (withoutVirtue : ¬ stableLiberalDisposition heir) :
    ¬ (∀ p, unobstructed p → stableLiberalDisposition p) := fun h => withoutVirtue (h heir unimpeded)

/-- II-II.117.4, ad 2. Spending an entire budget leaves less than a positive amount needed for a later gift. -/
theorem a_transfer_to_one_recipient_can_exhaust_what_was_needed_to_give_to_another (budget reserved : Nat) (need : 0 < reserved) :
    budget - budget < reserved := by simpa using need

/-- II-II.117.4, ad 3. The reply distinguishes the active principle of giving from the receptive role of obtaining and asking. Cultivating the yield of one’s own possessions supplies a possible route to giving without solicitation. -/
theorem giving_from_the_yield_of_ones_own_goods_can_be_prepared_without_soliciting_others
    {P : Type}
    (tendsResources canGive solicits : P → Prop)
    (giver : P)
    (care : tendsResources giver)
    (income : ∀ p, tendsResources p → canGive p)
    (noRequest : ¬ solicits giver) :
    ∃ p, canGive p ∧ ¬ solicits p := ⟨giver,income giver care,noRequest⟩

/-- II-II.117.4, ad 4. Aquinas assigns nature an inclination toward self-provision and stresses the extension of care to another in a gift. His distinction leaves the ordinary duty of personal provision intact. -/
theorem a_natural_inclination_toward_personal_expense_does_not_determine_what_liberality_adds
    {A : Type}
    (naturalProvision extendsToOther : A → Prop)
    (expense gift : A)
    (personal : naturalProvision expense ∧ ¬ extendsToOther expense)
    (giftDirected : extendsToOther gift) :
    naturalProvision expense ∧ gift ≠ expense := ⟨personal.1,fun h => personal.2 (h ▸ giftDirected)⟩

/-- II-II.117.5, arg. 1. The objector notes that the more a transfer is already owed the less it has the character of a free gift. This tests the claim that each gift must itself be a strict repayment. -/
theorem an_inverse_relation_between_strict_indebtedness_and_free_giving_challenges_only_a_strict_classification_under_justice
    {A : Type}
    (freeGift alreadyDue : A → Prop)
    (gift : A)
    (free : freeGift gift)
    (donation : ¬ alreadyDue gift) :
    ¬ (∀ a, freeGift a → alreadyDue a) := fun h => donation (h gift free)

/-- II-II.117.5, arg. 2. The objection contrasts justice’s concern with operations and liberality’s concern with attachment to money. It assumes that the remaining classification is temperance. -/
theorem concerning_the_passions_implies_a_relation_to_temperance_only_if_all_passions_relevant_to_liberality_fall_under_it
    {V : Type}
    (moderatesPassion belongsToTemperance : V → Prop)
    (liberality : V)
    (affections : moderatesPassion liberality)
    (allPassions : ∀ v, moderatesPassion v → belongsToTemperance v) :
    belongsToTemperance liberality := allPassions liberality affections

/-- II-II.117.5, arg. 3. The objection compares a fitting gift made from mercy with one made liberally. Its classification by charity requires the common outward act of giving to determine the relevant virtue. -/
theorem an_act_shared_with_mercy_transfers_its_classification_only_under_a_common_formal_ground
    {A : Type}
    (fittingGift fromCharity : A → Prop)
    (donation : A)
    (fit : fittingGift donation)
    (commonGround : ∀ a, fittingGift a → fromCharity a) :
    fromCharity donation := commonGround donation fit

/-- II-II.117.5, s. c.. Ambrose is cited for dividing what sustains society into justice and beneficence, also called liberality or kindness. The inference extends that social description through the identification of names he gives. -/
theorem ambroses_account_of_human_society_places_beneficence_under_a_shared_social_description_with_justice
    {V : Type}
    (supportsSociety : V → Prop)
    (liberality beneficence : V)
    (ambrose : supportsSociety beneficence)
    (terminology : liberality = beneficence) :
    supportsSociety liberality := terminology ▸ ambrose

/-- II-II.117.5, ad 1. Aquinas admits a minimal sense of debt drawn from the giver’s fitting conduct. Applying the distinction in the answer to the donor’s own goods yields a transfer outside strict repayment. -/
theorem a_gift_can_meet_a_moral_claim_of_fittingness_while_involving_no_strict_repayment
    {A : Type}
    (fromOwn alreadyDue repayment : A → Prop)
    (gift : A)
    (own : fromOwn gift)
    (gratuitous : ¬ alreadyDue gift)
    (strict : ∀ a, repayment a → alreadyDue a) :
    ∃ a, fromOwn a ∧ ¬ repayment a := Aquinas.LiberalityAndUse.a_free_gift_of_ones_own_differs_from_returning_the_recipients_due fromOwn alreadyDue repayment gift own gratuitous strict

/-- II-II.117.5, ad 2. The reply distinguishes the desire for possessions from desires for bodily pleasure which specify the matter of temperance. The proposed case suffices to disprove inclusion on the basis of desire alone. -/
theorem desire_for_money_need_not_be_a_desire_for_bodily_pleasure_in_the_specific_sense_of_temperance
    {A : Type}
    (desiresMoney bodilyPleasure : A → Prop)
    (attachment : A)
    (wealth : desiresMoney attachment)
    (differentObject : ¬ bodilyPleasure attachment) :
    ¬ (∀ a, desiresMoney a → bodilyPleasure a) := fun h => differentObject (h attachment wealth)

/-- II-II.117.5, ad 3. Aquinas distinguishes what mercy and beneficence attend to in the recipient from the liberal giver’s relation to wealth. An appropriate gift to a stranger shows that prior particular affection is unnecessary. -/
theorem giving_fittingly_to_a_stranger_can_express_freedom_from_attachment_without_presupposing_intimate_friendship
    {G : Type}
    (liberalGift existingIntimacy : G → Prop)
    (giftToStranger : G)
    (readiness : liberalGift giftToStranger)
    (stranger : ¬ existingIntimacy giftToStranger) :
    ¬ (∀ g, liberalGift g → existingIntimacy g) := fun h => stranger (h giftToStranger readiness)

/-- II-II.117.6, arg. 1. The objection cites James 1 on God’s unstinting gifts. It argues to a ranking of virtues through likeness to God and needs that likeness to be greatest under the relevant description. -/
theorem ranking_liberality_from_the_description_in_james_of_divine_giving_requires_a_comparison_of_the_relevant_likenesses
    {V : Type}
    (moreLikeGod greaterVirtue : V → V → Prop)
    (liberality other : V)
    (likeness : moreLikeGod liberality other)
    (ranking : ∀ v w, moreLikeGod v w → greaterVirtue v w) :
    greaterVirtue liberality other := ranking liberality other likeness

/-- II-II.117.6, arg. 2. The objector uses Augustine on greatness and goodness, Dionysius on diffusion and Ambrose on generosity. It needs one specific type of giving to exhibit the highest instance of goodness. -/
theorem the_inference_from_the_diffusiveness_of_the_good_to_supreme_rank_requires_giving_money_to_exhaust_diffusion
    {V : Type}
    (highestDiffusion highestGood greatestVirtue : V → Prop)
    (liberality : V)
    (disputedSuperlative : highestDiffusion liberality)
    (dionysianCriterion : ∀ v, highestDiffusion v → highestGood v)
    (augustinianComparison : ∀ v, highestGood v → greatestVirtue v) :
    greatestVirtue liberality := augustinianComparison liberality (dionysianCriterion liberality disputedSuperlative)

/-- II-II.117.6, arg. 3. Boethius and Aristotle are cited on renown and love for the liberal. The objection adds the assumption that the preference of recipients orders virtues by their own excellence. -/
theorem the_popularity_of_the_generous_establishes_rank_only_if_usefulness_and_excellence_rank_virtues_alike
    {V : Type}
    (moreLoved higherRank : V → V → Prop)
    (liberal other : V)
    (observation : moreLoved liberal other)
    (presumption : ∀ v w, moreLoved v w → higherRank v w) :
    higherRank liberal other := presumption liberal other observation

/-- II-II.117.6, s. c.. The contrary cites Ambrose for ranking justice higher while calling liberality more welcome. Its two comparative judgments rule out a universal transfer from the latter measure to the former. -/
theorem ambroses_comparison_of_justice_and_liberality_distinguishes_higher_rank_from_greater_popularity
    {V : Type}
    (moreWelcome ranksHigher : V → V → Prop)
    (justice liberal : V)
    (ambrosePopularity : moreWelcome liberal justice)
    (ordering : ranksHigher justice liberal)
    (asymmetric : ∀ a b, ranksHigher a b → ¬ ranksHigher b a) :
    ¬ (∀ a b, moreWelcome a b → ranksHigher a b) := fun h => asymmetric justice liberal ordering (h liberal justice ambrosePopularity)

/-- II-II.117.6, ad 1. The reply takes God’s gifts as proceeding from love of those receiving them. A human likeness to this feature is therefore an instance under charity’s criterion, independent of human attachment to material wealth. -/
theorem divine_giving_in_james_is_related_to_love_of_the_recipient_under_the_aspect_aquinas_attributes_to_charity
    {A : Type}
    (fromLoveOfRecipient reflectsCharity : A → Prop)
    (gift : A)
    (divineExample : fromLoveOfRecipient gift)
    (formalGround : ∀ a, fromLoveOfRecipient a → reflectsCharity a) :
    reflectsCharity gift := formalGround gift divineExample

/-- II-II.117.6, ad 2. Aquinas grants diffusion of goodness in the exercise of every virtue. It supplies no single ranking by itself when the respective objects stand at different levels. -/
theorem every_virtue_can_issue_in_its_own_act_while_the_goods_of_those_acts_differ_in_rank
    {V G : Type}
    (issuesIn : V → G)
    (better : G → G → Prop)
    (liberal other : V)
    (priority : better (issuesIn other) (issuesIn liberal))
    (irreflexive : ∀ x, ¬ better x x) :
    issuesIn other ≠ issuesIn liberal := fun h => irreflexive (issuesIn liberal) (h ▸ priority)

/-- II-II.117.6, ad 3. Aquinas distinguishes friendship of utility from friendship for the good itself. The preceding comparison supplies the limit on inference from the fact that recipients particularly value access to external goods. -/
theorem broad_usefulness_of_liberality_does_not_determine_its_rank_by_the_good_proper_to_the_virtue
    {V : Type}
    (moreUseful higherByProperGood : V → V → Prop)
    (liberality other : V)
    (usefulness : moreUseful liberality other)
    (properRank : higherByProperGood other liberality)
    (asymmetry : ∀ a b, higherByProperGood a b → ¬ higherByProperGood b a) :
    ¬ (∀ a b, moreUseful a b → higherByProperGood a b) := Aquinas.LiberalityAndUse.broad_secondary_usefulness_does_not_alone_determine_a_virtues_rank moreUseful higherByProperGood liberality other usefulness properRank asymmetry

end Aquinas.TheFreeGiftItsRecipientAndTheRankOfLiberalityDisputed
