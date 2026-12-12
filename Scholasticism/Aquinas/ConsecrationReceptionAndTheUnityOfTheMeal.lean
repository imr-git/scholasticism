import Scholasticism.Aquinas.TertiaConfirmationAndEucharist
import Scholasticism.Lombard.EucharisticSignsAndParticipationArguments
import Scholasticism.Aquinas.WhoseOfficeItIsToPresentAndToConfirm

namespace Aquinas.ConsecrationReceptionAndTheUnityOfTheMeal

/-- III.73.1, arg. 1. The objection takes the perfective description in Dionysius as naming the complete specific effect of each rite. If distinct sacraments must have distinct proper effects, identity of proper effect would then exclude counting both. -/
theorem calling_two_rites_perfective_would_exclude_one_only_if_their_entire_effects_were_identical
    {R E : Type}
    (confirmation eucharist : R)
    (effect : R → E)
    (sacrament : R → Prop)
    (different : eucharist ≠ confirmation)
    (commonEnd : effect eucharist = effect confirmation)
    (first : sacrament confirmation)
    (unique : ∀ x y, sacrament x → sacrament y → effect x = effect y → x = y) :
    ¬ sacrament eucharist := fun claim => different (unique _ _ claim first commonEnd)

/-- III.73.1, ad 1. Aquinas distinguishes the perfection of an organism grown to maturity from perfection through the addition of food. Both rites can count as perfecting under a common description without having the same proper effect. -/
theorem the_common_description_of_perfection_leaves_growth_and_nourishment_distinct
    {R E : Type}
    (growth food : R)
    (maturity nourishment : E)
    (perfects : R → Prop)
    (effect : R → E)
    (common : perfects growth ∧ perfects food)
    (grows : effect growth = maturity)
    (feeds : effect food = nourishment)
    (distinct : maturity ≠ nourishment) :
    (perfects growth ∧ perfects food) ∧ effect growth ≠ effect food := ⟨common,fun h => distinct (grows.symm.trans (h.trans feeds))⟩

/-- III.73.1, arg. 2. The objector requires the visible species themselves to effect an invisible reality and considers the true and mystical bodies. Given the two denials and the exhaustive disjunction, the objector’s conclusion follows. -/
theorem the_visible_species_cannot_fulfill_the_objections_efficacy_test_under_either_of_its_two_objects
    {R : Type}
    (eucharist : R)
    (causesTrueBody causesMysticalBody qualifies : R → Prop)
    (objects : ∀ r, qualifies r → causesTrueBody r ∨ causesMysticalBody r)
    (first : ¬ causesTrueBody eucharist)
    (second : ¬ causesMysticalBody eucharist) :
    ¬ qualifies eucharist := fun h => (objects _ h).elim first second

/-- III.73.1, ad 2. Chrysostom’s exposition of John 5 distinguishes water as such from water bearing the Spirit’s power. Aquinas orders efficacy under the eucharistic species to the true body of Christ. Derivative efficacy need not make the sign the producer of the source it depends upon. -/
theorem the_analogy_with_baptismal_water_distinguishes_the_outward_species_from_the_principal_source_of_its_effect
    {A : Type}
    (water species : A)
    (active throughSource producesSource : A → Prop)
    (baptism : active water)
    (eucharistic : active species)
    (instrumentality : ∀ a, active a → throughSource a)
    (dependence : ∀ a, throughSource a → ¬ producesSource a) :
    (throughSource water ∧ throughSource species) ∧ ¬ producesSource species := ⟨⟨instrumentality _ baptism,instrumentality _ eucharistic⟩,dependence _ (instrumentality _ eucharistic)⟩

/-- III.73.1, arg. 3. Baptism and confirmation are completed in using their matter. The objection extends that order to every material rite and opposes it to the words spoken at consecration. -/
theorem application_to_the_recipient_would_be_essential_for_completion_under_a_universalization_of_baptism_and_confirmation
    {R : Type}
    (eucharist : R)
    (rite completeOnlyInUse completeAtConsecration : R → Prop)
    (extensionRule : ∀ r, rite r → completeOnlyInUse r)
    (opposition : ∀ r, completeOnlyInUse r → ¬ completeAtConsecration r)
    (words : completeAtConsecration eucharist) :
    ¬ rite eucharist := fun h => opposition _ (extensionRule _ h) words

/-- III.73.1, ad 3. Lombard IV.8 distinguishes what the sign contains from the further unity it signifies. Aquinas locates the first in the sacrament and the grace in its recipient. The distinction allows presence at consecration before actual reception. -/
theorem the_contained_body_and_signified_ecclesial_unity_distinguish_consecrated_presence_from_grace_in_the_recipient
    {R : Type}
    (body unity : R)
    (signifies contains : R → Prop)
    (first : signifies body)
    (presence : contains body)
    (last : signifies unity)
    (externality : ¬ contains unity) :
    (signifies body ∧ contains body) ∧ (signifies unity ∧ ¬ contains unity) ∧ body ≠ unity := Lombard.the_body_received_and_the_unity_signified_are_distinguished_by_sacramental_containment body unity signifies contains first presence last externality

/-- III.73.1, s. c.. Aquinas cites the prayer that this sacrament may not become an occasion of liability. Its usage identifies a particular object; the petition also distinguishes what is received from the reception’s outcome. -/
theorem the_postcommunion_addresses_the_gift_received_under_the_description_of_a_sacrament
    {R : Type}
    (gift : R)
    (prayedOver calledSacrament : R → Prop)
    (referent : prayedOver gift)
    (wording : ∀ r, prayedOver r → calledSacrament r) :
    ∃ r, prayedOver r ∧ calledSacrament r := ⟨gift,referent,wording _ referent⟩

/-- III.73.2, arg. 1. The objector interprets sacramenta as a count of complete sacraments. The question is which things the plural counts. -/
theorem the_plural_in_the_postcommunion_yields_multiple_sacraments_only_if_grammatical_number_counts_complete_rites
    {P : Type}
    (prayer : P)
    (plural severalRites : P → Prop)
    (wording : plural prayer)
    (numeral : ∀ p, plural p → severalRites p) :
    severalRites prayer := numeral _ wording

/-- III.73.2, ad 1. Aquinas notices that the liturgical sentence changes from plural gifts received to the singular this sacrament. Counting the material contributions and the formally complete rite under different descriptions reconciles both expressions. -/
theorem the_same_postcommunion_uses_both_numbers_and_thus_requires_an_account_of_what_each_counts
    {P : Type}
    (prayer : P)
    (saysPlural saysSingular countsParts countsWhole : P → Prop)
    (wording : saysPlural prayer ∧ saysSingular prayer)
    (firstReading : ∀ p, saysPlural p → countsParts p)
    (laterReading : ∀ p, saysSingular p → countsWhole p) :
    countsParts prayer ∧ countsWhole prayer := ⟨firstReading _ wording.1,laterReading _ wording.2⟩

/-- III.73.2, arg. 2. The objector argues from two things in the genus of sign to two things in the sacramental species. That count requires each materially different sign to individuate a complete rite. -/
theorem multiplying_material_signs_multiplies_rites_if_the_sign_to_rite_assignment_is_injective
    {S R : Type}
    (bread wine : S)
    (riteOf : S → R)
    (different : bread ≠ wine)
    (oneToOne : ∀ x y, riteOf x = riteOf y → x = y) :
    riteOf bread ≠ riteOf wine := fun h => different (oneToOne _ _ h)

/-- III.73.2, ad 2. The account of formal integrity in the determination supplies the counterexample to counting distinct ritual wholes by their material constituents. The modeling premise assigns food and drink to one and the same nourishment. -/
theorem a_single_meal_can_unite_two_material_signs_without_erasing_their_distinction
    {S E : Type}
    (bread wine : S)
    (nourishment : E)
    (endOf : S → E)
    (food : endOf bread = nourishment)
    (drink : endOf wine = nourishment)
    (different : bread ≠ wine) :
    (bread ≠ wine ∧ endOf bread = endOf wine) ∧ ¬ (∀ x y, endOf x = endOf y → x = y) := by
  have meal := Aquinas.Tertia.food_and_drink_can_form_one_complete_meal_under_a_common_end S E bread wine nourishment endOf food drink different
  exact ⟨meal,fun h => meal.1 (h _ _ meal.2)⟩

/-- III.73.2, arg. 3. The objector now counts acts of consecration rather than species. The same multiplicity argument depends on a separate assignment from those acts to ritual wholes. -/
theorem two_consecrations_yield_two_sacraments_only_when_every_distinct_consecration_individuates_its_own_sacrament
    {A R : Type}
    (overBread overWine : A)
    (completes : A → R)
    (two : overBread ≠ overWine)
    (oneToOne : ∀ a b, completes a = completes b → a = b) :
    completes overBread ≠ completes overWine := fun h => two (oneToOne _ _ h)

/-- III.73.2, ad 3. Aquinas grants the material multiplicity demonstrated by the objector. If the two acts contribute to a single complete rite, the general claim that identity of the whole ensures identity of the act fails. -/
theorem two_consecratory_acts_can_belong_to_one_completed_eucharistic_rite
    {A R : Type}
    (first second : A)
    (eucharist : R)
    (completes : A → R)
    (two : first ≠ second)
    (bread : completes first = eucharist)
    (wine : completes second = eucharist) :
    completes first = completes second ∧ ¬ (∀ a b, completes a = completes b → a = b) := by
  have same := bread.trans wine.symm
  exact ⟨same,fun h => two (h _ _ same)⟩

/-- III.73.2, s. c.. Paul’s many communicants are one body through participation in one bread in 1 Corinthians 10:17. The counterargument moves from the unity signified to unity of sign by a further premise about sacramental likeness. -/
theorem pauls_one_bread_and_one_body_ground_the_argument_for_the_unity_of_the_sign_through_resemblance
    {P R : Type}
    (first second : P)
    (bread : R)
    (ofOneBody : P → Prop)
    (shares : P → R → Prop)
    (signifiesUnity oneRite : R → Prop)
    (many : first ≠ second)
    (partaking : shares first bread ∧ shares second bread)
    (paul : ∀ p, shares p bread → ofOneBody p)
    (sign : signifiesUnity bread)
    (likeness : ∀ r, signifiesUnity r → oneRite r) :
    (first ≠ second ∧ ofOneBody first ∧ ofOneBody second) ∧ oneRite bread := ⟨⟨many,paul _ partaking.1,paul _ partaking.2⟩,likeness _ sign⟩

end Aquinas.ConsecrationReceptionAndTheUnityOfTheMeal
