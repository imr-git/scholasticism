import Scholasticism.Aquinas.StandardsOfWisdomAndMotiveInUnderstatementDisputed
import Scholasticism.Aquinas.AffabilityAndDebt

namespace Aquinas.CommonGoodwillAndTheDebtOfCourtesyDisputed

/-- II-II.114.1, arg. 1. The objector reasons that virtue is a good, a good inspires love, and perfect friendship can follow this love. These premises concern the affective friendship distinguished in the reply. -/
theorem the_friendship_arising_from_virtue_in_aristotle_and_dionysius_is_friendship_under_an_affective_description
    {V : Type}
    (virtue lovable groundOfAffectiveFriendship : V → Prop)
    (good : ∀ v, virtue v → lovable v)
    (friendship : ∀ v, lovable v → groundOfAffectiveFriendship v) :
    ∀ v, virtue v → groundOfAffectiveFriendship v := fun v h => friendship v (good v h)

/-- II-II.114.1, arg. 2. The objection takes friendly conduct toward a stranger to feign an affection absent in the agent. This depends on the kind of friendship that the particular sign communicates. -/
theorem the_objection_from_simulation_requires_that_an_ordinary_sign_of_goodwill_claim_intimate_friendship
    {A : Type}
    (claimsIntimacy enjoysIntimacy misrepresents : A → Prop)
    (greeting : A)
    (allegedMeaning : claimsIntimacy greeting)
    (stranger : ¬ enjoysIntimacy greeting)
    (criterion : ∀ a, claimsIntimacy a → ¬ enjoysIntimacy a → misrepresents a) :
    misrepresents greeting := criterion greeting allegedMeaning stranger

/-- II-II.114.1, arg. 3. The objection sets the wise person in the house of sorrow against making life pleasant for others. An exclusion of affability follows only with the further premise that all such pleasure is unfitting. -/
theorem the_objection_from_ecclesiastes_treats_the_sages_caution_about_pleasure_as_a_ban_on_every_kind
    {A : Type}
    (bringsPleasure virtuous : A → Prop)
    (kindAct : A)
    (delight : bringsPleasure kindAct)
    (blanket : ∀ a, bringsPleasure a → ¬ virtuous a) :
    ¬ virtuous kindAct := blanket kindAct delight

/-- II-II.114.1, s. c.. The contrary cites Sirach 4. The premise about what legal precepts command locates this conduct among virtuous acts. The special kind of good is established independently in the answer. -/
theorem sirachs_command_to_be_affable_to_the_poor_places_that_conduct_among_acts_of_virtue
    {A : Type}
    (commanded virtuousAct : A → Prop)
    (affabilityToPoor : A)
    (sirach : commanded affabilityToPoor)
    (legalPremise : ∀ a, commanded a → virtuousAct a) :
    virtuousAct affabilityToPoor := legalPremise affabilityToPoor sirach

/-- II-II.114.1, ad 1. Aquinas distinguishes the friendships of Ethics 8 from the fitting manner of speech and conduct in Ethics 4. The latter has a good specific to the interaction even where intimate affection is absent. -/
theorem one_can_preserve_the_fitting_outward_order_of_a_social_exchange_without_the_affection_of_perfect_friendship
    {A : Type}
    (fitsCompany ordersCommonLife goodAsInteraction intimate : A → Prop)
    (greeting : A)
    (fitting : fitsCompany greeting)
    (order : ∀ a, fitsCompany a → ordersCommonLife a)
    (good : ∀ a, ordersCommonLife a → goodAsInteraction a)
    (stranger : ¬ intimate greeting) :
    goodAsInteraction greeting ∧ ¬ intimate greeting := ⟨Aquinas.AffabilityAndDebt.fitting_speech_and_conduct_supply_a_distinctive_social_good fitsCompany ordersCommonLife goodAsInteraction greeting fitting order good,stranger⟩

/-- II-II.114.1, ad 2. Aquinas describes some goodwill as natural between human beings and reads Sirach 13 in that connection. The truth of a sign depends on which kind of goodwill it expresses. -/
theorem a_greeting_can_truthfully_signify_goodwill_shared_with_a_stranger_without_professing_intimacy
    {A G : Type}
    (signifies possesses : A → G → Prop)
    (greeting : A)
    (general intimate : G)
    (scope : ∀ g, signifies greeting g → g = general)
    (goodwill : possesses greeting general)
    (unfamiliar : ¬ possesses greeting intimate) :
    (∀ g, signifies greeting g → possesses greeting g) ∧ ¬ signifies greeting intimate := ⟨fun g h => (scope g h).symm ▸ goodwill,fun h => unfamiliar ((scope intimate h).symm ▸ goodwill)⟩

/-- II-II.114.1, ad 3. Aquinas reads Ecclesiastes alongside consolation of those who mourn and Paul’s reflection on his letter in 2 Corinthians 7. The same letter can be associated with sorrow and an intended good distinct from that sorrow. -/
theorem a_letter_can_sadden_its_reader_and_be_welcome_for_the_repentance_it_occasions
    {A G : Type}
    (brings : A → G → Prop)
    (rejoicesIn : G → Prop)
    (letter : A)
    (sorrow repentance : G)
    (saddened : brings letter sorrow)
    (amended : brings letter repentance)
    (rejoices : rejoicesIn repentance)
    (qualification : ¬ rejoicesIn sorrow) :
    brings letter sorrow ∧ brings letter repentance ∧ repentance ≠ sorrow := ⟨saddened,amended,fun h => qualification (h ▸ rejoices)⟩

/-- II-II.114.2, arg. 1. The objection uses justice’s relation to what is due another. Its conclusion depends on treating friendly conduct as involving no debt in any sense. -/
theorem excluding_every_debt_from_living_pleasantly_with_others_would_exclude_that_act_from_virtues_attached_to_justice
    {A : Type}
    (attached owesSomeDebt : A → Prop)
    (act : A)
    (condition : ∀ a, attached a → owesSomeDebt a)
    (assumption : ¬ owesSomeDebt act) :
    ¬ attached act := fun h => assumption (condition act h)

/-- II-II.114.2, arg. 2. The objection notes that both affability and temperance concern pleasure. It assumes that this generic likeness suffices to place a particular virtue under temperance. -/
theorem classifying_every_pleasure_under_temperance_erases_the_distinction_between_sense_and_social_order
    {A : Type}
    (dealsWithPleasure belongsToTemperance : A → Prop)
    (courtesy : A)
    (commonFeature : dealsWithPleasure courtesy)
    (allPleasures : ∀ a, dealsWithPleasure a → belongsToTemperance a) :
    belongsToTemperance courtesy := allPleasures courtesy commonFeature

/-- II-II.114.2, arg. 3. The objection construes Aristotle’s similarity in dealing with acquaintances and strangers as identity of the particular response. The reply locates the similarity in suitability to each. -/
theorem the_charge_of_equal_treatment_assumes_the_same_norm_requires_identical_behaviour_toward_everyone
    {P A : Type}
    (respectsNorm : P → Prop)
    (response : P → A)
    (familiar stranger : P)
    (both : respectsNorm familiar ∧ respectsNorm stranger)
    (uniformity : ∀ p q, respectsNorm p → respectsNorm q → response p = response q) :
    response familiar = response stranger := uniformity familiar stranger both.1 both.2

/-- II-II.114.2, s. c.. The contrary cites Macrobius for placing friendship among the parts of justice. The explanation by a debt of moral honesty belongs to the answer. -/
theorem the_enumeration_in_macrobius_supplies_the_classification_of_friendliness_as_attached_to_justice
    {V : Type}
    (listed alliedToJustice : V → Prop)
    (friendliness : V)
    (macrobius : listed friendliness)
    (classification : ∀ v, listed v → alliedToJustice v) :
    alliedToJustice friendliness := classification friendliness macrobius

/-- II-II.114.2, ad 1. Aquinas explicitly compares the need for truth in social life with the need to make communal life tolerable. The same structure of natural debt applies under the second premise, except where another duty calls for a useful but painful response. -/
theorem the_social_ground_of_a_debt_of_honesty_extends_by_analogy_from_truthful_speech_to_fitting_courtesy
    {A : Type}
    (sustainsCommonLife necessaryForSociety morallyDue legallyDue directedToOther : A → Prop)
    (greeting : A)
    (harmony : sustainsCommonLife greeting)
    (necessity : ∀ a, sustainsCommonLife a → necessaryForSociety a)
    (naturalDebt : ∀ a, necessaryForSociety a → morallyDue a)
    (recipient : directedToOther greeting)
    (ordinary : ¬ legallyDue greeting) :
    ∃ a, directedToOther a ∧ morallyDue a ∧ ¬ legallyDue a := Aquinas.TrustTestimonyAndModestDisclosureDisputed.dependence_of_common_life_on_mutual_trust_gives_an_argument_for_a_debt_of_honesty sustainsCommonLife necessaryForSociety morallyDue legallyDue directedToOther greeting harmony necessity naturalDebt recipient ordinary

/-- II-II.114.2, ad 2. The reply distinguishes pleasures requiring restraint from that supplied by fitting rational dealings with another. A pleasant social case without the stated harmful ground defeats the proposed universal rule. -/
theorem pleasure_arising_from_a_reasonable_social_exchange_need_not_call_for_the_restraint_of_harmful_sensory_pleasure
    {A : Type}
    (sociallyPleasant harmfulExcess restraintDueOnThatGround : A → Prop)
    (greeting : A)
    (delight : sociallyPleasant greeting)
    (fitting : ¬ harmfulExcess greeting)
    (ground : ∀ a, restraintDueOnThatGround a → harmfulExcess a) :
    ¬ (∀ a, sociallyPleasant a → restraintDueOnThatGround a) := fun h => fitting (ground greeting (h greeting delight))

/-- II-II.114.2, ad 3. The same practical rule can specify a different fitting response for each relation. This function-based result distinguishes uniformity of the rule from equality of its values. -/
theorem one_rule_of_suitability_can_assign_different_conduct_to_familiar_people_and_strangers
    {P A : Type}
    (fitting response : P → A)
    (familiar stranger : P)
    (commonRule : ∀ p, response p = fitting p)
    (differentlyRelated : fitting familiar ≠ fitting stranger) :
    response familiar ≠ response stranger := fun h => differentlyRelated ((commonRule familiar).symm.trans (h.trans (commonRule stranger)))

end Aquinas.CommonGoodwillAndTheDebtOfCourtesyDisputed
