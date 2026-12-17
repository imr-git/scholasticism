import Scholasticism.Aquinas.ConsecrationReceptionAndTheUnityOfTheMeal

namespace Aquinas.TheNecessaryUnityAndTheChildBeforeTheFirstCommunion

/-- III.73.3, arg. 1. The objection takes John 6:53 as a universal condition and identifies the eating named in the verse with receipt of the sacrament. III.65.4 makes the disputed identification explicit. -/
theorem identifying_all_eating_in_john_six_with_outward_reception_makes_the_outward_act_a_condition_for_life
    {P : Type}
    (lives eats receives : P → Prop)
    (john : ∀ p, lives p → eats p)
    (reading : ∀ p, eats p → receives p) :
    ∀ p, lives p → receives p := Aquinas.TheOrdersOfReceptionPerfectionAndNecessity.reading_john_six_as_requiring_outward_reception_in_every_case_would_make_that_act_necessary_to_life lives eats receives john reading

/-- III.73.3, ad 1. Fulgentius’s reply to Ferrandus grounds participation in baptismal membership and perseverance in unity. Lombard IV.9 c.1 transmits the claim, omitting the explicit phrase in baptismate. Aquinas combines it with Augustine’s exposition of John 6. -/
theorem a_baptized_member_who_dies_in_unity_before_eating_can_partake_in_the_eucharistic_benefit
    {P : Type}
    (departing : P)
    (baptized member inUnity orally participates benefit : P → Prop)
    (washing : baptized departing)
    (membership : ∀ p, baptized p → member p)
    (abides : inUnity departing)
    (beforeMeal : ¬ orally departing)
    (fellowship : ∀ p, member p → inUnity p → participates p)
    (signified : ∀ p, participates p → benefit p) :
    (member departing ∧ participates departing ∧ benefit departing ∧ ¬ orally departing) ∧ ¬ (∀ p, benefit p → orally p) := Lombard.the_member_who_dies_before_eating_can_receive_the_benefit_of_the_unity_signified_by_the_eucharist departing baptized member inUnity orally participates benefit washing membership abides beforeMeal fellowship signified

/-- III.73.3, arg. 2. The objection treats the analogy of nourishment as preserving actual reception as a universal condition. The determination distinguishes appropriation of a spiritual end by desire. -/
theorem the_nutrition_argument_transfers_the_necessity_of_bodily_eating_to_the_way_spiritual_food_is_received
    {P : Type}
    (nourished consumes canLive : P → Prop)
    (nutrition : ∀ p, canLive p → nourished p)
    (analogy : ∀ p, nourished p → consumes p) :
    ∀ p, canLive p → consumes p := fun p h => analogy p (nutrition p h)

/-- III.73.3, ad 2. Confessions VII.10.16 reverses the direction of assimilation. Aquinas adds the premise that incorporation can occur through desire before reception. Together they supply a spiritual instance outside the proposed universal bodily rule. -/
theorem incorporation_into_christ_by_desire_supplies_a_way_of_nourishment_that_corporeal_ingestion_does_not_model
    {P : Type}
    (candidate : P)
    (desires incorporated nourished orally : P → Prop)
    (desire : desires candidate)
    (transformation : ∀ p, desires p → incorporated p)
    (spiritualFood : ∀ p, incorporated p → nourished p)
    (omission : ¬ orally candidate) :
    (incorporated candidate ∧ nourished candidate) ∧ ¬ (∀ p, nourished p → orally p) := by
  have inc := transformation _ desire
  have nutrition := spiritualFood _ inc
  exact ⟨⟨inc,nutrition⟩,fun h => omission (h _ nutrition)⟩

/-- III.73.3, arg. 3. First Corinthians 11:26 supplies the Eucharist’s relation to Christ’s death. The objection would transfer baptism’s necessity if sharing the same reference determined necessity in every respect. -/
theorem sharing_the_reference_to_the_passion_gives_equal_necessity_only_if_that_reference_exhausts_the_end_of_each_rite
    {R E : Type}
    (baptism eucharist : R)
    (passion : E)
    (refers : R → E)
    (necessary : R → Prop)
    (first : refers baptism = passion)
    (second : refers eucharist = passion)
    (initiation : necessary baptism)
    (transfer : ∀ x y, refers x = refers y → necessary x → necessary y) :
    necessary eucharist := transfer _ _ (first.trans second.symm) initiation

/-- III.73.3, ad 3. Aquinas relates baptism to regeneration through the Passion, and Eucharist to perfected union with the one who suffered. Colossians 3:14 supplies the bond of perfection. -/
theorem faith_as_foundation_and_charity_as_bond_order_two_signs_of_one_passion_to_distinct_ends
    {R G : Type}
    (baptism eucharist : R)
    (foundation bond : G)
    (refersToPassion : R → Prop)
    (endOf : R → G)
    (signs : refersToPassion baptism ∧ refersToPassion eucharist)
    (faith : endOf baptism = foundation)
    (charity : endOf eucharist = bond)
    (distinct : foundation ≠ bond) :
    (refersToPassion baptism ∧ refersToPassion eucharist) ∧ endOf baptism ≠ endOf eucharist := ⟨signs,fun h => distinct (faith.symm.trans (h.trans charity))⟩

/-- III.73.3, s. c.. Augustine’s indicative cogitatis rebukes those overlooking the necessity of participation. The canonical subjunctive cogitetis is quoted as an injunction against denying life to children who have not outwardly communicated. The distinction between the two modes of participation explains how Aquinas reaches his claim. -/
theorem the_necessity_of_spiritual_participation_is_compatible_with_a_baptized_child_living_without_outward_reception
    {P : Type}
    (child : P)
    (lives participates outward : P → Prop)
    (john : ∀ p, lives p → participates p)
    (childCase : lives child ∧ ¬ outward child) :
    participates child ∧ ¬ (∀ p, lives p → outward p) := Aquinas.TheOrdersOfReceptionPerfectionAndNecessity.the_spiritual_reading_of_john_six_allows_the_condition_on_life_to_hold_without_every_person_having_received_outwardly child lives participates outward john childCase

end Aquinas.TheNecessaryUnityAndTheChildBeforeTheFirstCommunion
