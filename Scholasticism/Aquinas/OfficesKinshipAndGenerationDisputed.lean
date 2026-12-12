import Scholasticism.Aquinas.PersonalParticipationAndNearnessDisputed

namespace Aquinas.OfficesKinshipAndGenerationDisputed

/-- II-II.26.8, arg. 1. The objection uses Proverbs 18 and Valerius Maximus on freely chosen friendship. A single reversal suffices against the proposed uniform priority. -/
theorem the_friend_closer_than_a_brother_disproves_a_universal_priority_from_kinship_alone
    {P : Type}
    (relative chosenFriend : P → Prop)
    (closer : P → P → Prop)
    (brother companion : P)
    (kin : relative brother)
    (election : chosenFriend companion)
    (proverb : closer companion brother)
    (asymmetry : ∀ x y, closer x y → ¬ closer y x) :
    ¬ (∀ x y, relative x → chosenFriend y → closer x y) := fun h => asymmetry companion brother proverb (h brother companion kin election)

/-- II-II.26.8, arg. 2. Ambrose describes his attachment to spiritual children as no less than it would be to his bodily children and appeals to enduring fellowship. -/
theorem ambroses_love_of_those_begotten_in_the_gospel_counts_against_a_strict_priority_for_all_natural_offspring
    {P : Type}
    (spiritualChild naturalChild : P → Prop)
    (strictlyPreferred : P → P → Prop)
    (disciple child : P)
    (gospel : spiritualChild disciple)
    (family : naturalChild child)
    (ambrose : ¬ strictlyPreferred child disciple) :
    ¬ (∀ a b, naturalChild a → spiritualChild b → strictlyPreferred a b) := fun h => ambrose (h child disciple family gospel)

/-- II-II.26.8, arg. 3. Gregory makes action evidence of love. The objection takes precedence in one public office as evidence against unrestricted precedence of a parent. -/
theorem a_counterexample_from_obedience_blocks_an_unrestricted_precedence_of_the_family_office
    {P O : Type}
    (precedes : O → P → P → Prop)
    (parent publicOfficer : P)
    (office : O)
    (authority : precedes office publicOfficer parent)
    (asymmetry : ∀ o x y, precedes o x y → ¬ precedes o y x) :
    ¬ (∀ o, precedes o parent publicOfficer) := fun h => asymmetry office publicOfficer parent authority (h office)

/-- II-II.26.8, s. c.. The Decalogue commands honor to parents. Aquinas treats this as giving a distinctive obligation associated with natural origin. -/
theorem the_specific_command_about_parents_in_exodus_gives_a_special_case_of_honor_within_kinship
    {P : Type}
    (parent naturalKin owedHonor : P → Prop)
    (ancestor : P)
    (origin : parent ancestor)
    (kinship : ∀ p, parent p → naturalKin p)
    (exodus : ∀ p, parent p → owedHonor p) :
    ∃ p, naturalKin p ∧ owedHonor p := ⟨ancestor, kinship ancestor origin, exodus ancestor origin⟩

/-- II-II.26.8, ad 1. Aquinas grants the companion’s priority in chosen undertakings and the natural relative’s priority in provision of necessities. Their different directions show a difference in office. -/
theorem choice_in_common_undertakings_and_stability_of_natural_origin_can_determine_different_priorities
    {P O : Type}
    (priorIn : O → P → P → Prop)
    (relative companion : P)
    (necessities undertakings : O)
    (kinship : priorIn necessities relative companion)
    (choice : priorIn undertakings companion relative)
    (asymmetry : ∀ o p q, priorIn o p q → ¬ priorIn o q p) :
    necessities ≠ undertakings := Aquinas.CharityAndOrder.the_office_of_a_relationship_can_change_which_claim_is_prior priorIn relative companion necessities undertakings kinship choice asymmetry

/-- II-II.26.8, ad 2. Aquinas locates Ambrose’s priority in moral instruction of his spiritual children. The corresponding bodily responsibility supplies a second comparison. -/
theorem ambroses_pastoral_instruction_and_material_provision_for_ones_children_are_distinct_offices
    {P O : Type}
    (priorIn : O → P → P → Prop)
    (child disciple : P)
    (provision instruction : O)
    (bodily : priorIn provision child disciple)
    (pastoral : priorIn instruction disciple child)
    (direction : ∀ o p q, priorIn o p q → ¬ priorIn o q p) :
    provision ≠ instruction := Aquinas.CharityAndOrder.the_office_of_a_relationship_can_change_which_claim_is_prior priorIn child disciple provision instruction bodily pastoral direction

/-- II-II.26.8, ad 3. The reply limits its institutional example to the particular association that founds the duty of obedience. -/
theorem a_priority_of_obedience_in_an_office_does_not_extend_to_every_relation
    {P O : Type}
    (beforeIn : O → P → P → Prop)
    (officer parent : P)
    (official family : O)
    (office : beforeIn official officer parent)
    (household : ¬ beforeIn family officer parent) :
    beforeIn official officer parent ∧ ¬ (∀ o, beforeIn o officer parent) := ⟨office, fun h => household (h family)⟩

/-- II-II.26.9, arg. 1. The objection takes Second Corinthians 12 on parents providing for children and infers a general priority from the direction of that provision. -/
theorem pauls_direction_about_laying_up_for_children_yields_the_objections_priority_only_if_provision_is_the_measure
    {P : Type}
    (priorInProvision priorInLove : P → P → Prop)
    (child parent : P)
    (paul : priorInProvision child parent)
    (proposedMeasure : ∀ x y, priorInProvision x y → priorInLove x y) :
    priorInLove child parent := proposedMeasure child parent paul

/-- II-II.26.9, arg. 2. The objection attributes a natural asymmetry of attachment to Aristotle and assumes it is preserved in the relevant comparison of charity. -/
theorem the_objection_from_grace_perfecting_nature_applies_its_preservation_rule_to_parental_affection
    {L : Type}
    (naturallyStronger strongerByCharity : L → L → Prop)
    (parental filial : L)
    (aristotle : naturallyStronger parental filial)
    (perfection : ∀ x y, naturallyStronger x y → strongerByCharity x y) :
    strongerByCharity parental filial := perfection parental filial aristotle

/-- II-II.26.9, arg. 3. The objection says divine love for children exceeds the children’s love in return and asks for the same pattern between two human persons. -/
theorem the_objection_from_divine_parenthood_transfers_a_comparison_of_two_directions_of_love
    {P : Type}
    (lovesMoreThanIsLoved : P → P → Prop)
    (imitates : P → P → P → P → Prop)
    (divine human parent child : P)
    (divineCase : lovesMoreThanIsLoved divine human)
    (parentalAnalogy : imitates parent child divine human)
    (conformity : ∀ a b x y, imitates a b x y → lovesMoreThanIsLoved x y → lovesMoreThanIsLoved a b) :
    lovesMoreThanIsLoved parent child := conformity parent child divine human parentalAnalogy divineCase

/-- II-II.26.9, s. c.. Ambrose gives a sequence from God through parents and children to other members of the household. Adjacent positions imply the stated transitive comparison. -/
theorem ambroses_sequence_places_parents_between_god_and_their_children
    {P : Type}
    (prior : P → P → Prop)
    (god parent child : P)
    (first : prior god parent)
    (second : prior parent child)
    (transitivity : ∀ a b c, prior a b → prior b c → prior a c) :
    prior god child ∧ prior parent child := ⟨transitivity god parent child first second, second⟩

/-- II-II.26.9, ad 1. The reply separates the honor children owe parents as their origin from the provision parents owe children. -/
theorem honor_due_to_an_origin_and_provision_due_to_its_recipient_run_in_opposite_directions
    {P : Type}
    (owesHonor owesProvision : P → P → Prop)
    (isParent : P → P → Prop)
    (adult child : P)
    (origin : isParent adult child)
    (reverence : ∀ p c, isParent p c → owesHonor c p)
    (care : ∀ p c, isParent p c → owesProvision p c) :
    owesHonor child adult ∧ owesProvision adult child := ⟨reverence adult child origin, care adult child origin⟩

/-- II-II.26.9, ad 2. The reply grants the parent’s nearer union with the child while assigning the child’s love for the parent a different ground in excellence as origin. -/
theorem natural_affection_in_a_parent_and_recognition_of_an_origin_in_a_child_have_different_grounds
    {P : Type}
    (childOf closerAsOwn honoredAsOrigin : P → P → Prop)
    (child parent : P)
    (kinship : childOf child parent)
    (parentAttachment : ∀ c p, childOf c p → closerAsOwn p c)
    (childReverence : ∀ c p, childOf c p → honoredAsOrigin c p) :
    closerAsOwn parent child ∧ honoredAsOrigin child parent := ⟨parentAttachment child parent kinship, childReverence child parent kinship⟩

/-- II-II.26.9, ad 3. After commenting on Augustine’s directions of benefit and honor, Aquinas names a case in which filial benefit becomes due. -/
theorem urgent_need_and_a_received_benefit_can_make_provision_by_a_child_due_to_a_parent
    {P : Type}
    (receivedFrom mustProvide : P → P → Prop)
    (inNeed : P → Prop)
    (child parent : P)
    (benefit : receivedFrom child parent)
    (urgency : inNeed parent)
    (debt : ∀ c p, receivedFrom c p → inNeed p → mustProvide c p) :
    mustProvide child parent := debt child parent benefit urgency

/-- II-II.26.10, arg. 1. The objection combines an Aristotelian attribution of body to the mother with divine creation of the rational soul. The conclusion depends on treating those assignments as exhausting the relevant contributions. -/
theorem the_objection_from_bodily_origin_needs_an_account_of_what_either_parent_contributes
    {P : Type}
    (suppliesBody createsSoul isFatherOf contributesMore owedMore : P → P → Prop)
    (mother father god child : P)
    (body : suppliesBody mother child)
    (creation : createsSoul god child)
    (fatherhood : isFatherOf father child)
    (accounting : ∀ m f g c, suppliesBody m c → isFatherOf f c → createsSoul g c → contributesMore m f)
    (comparison : ∀ p q, contributesMore p q → owedMore p q) :
    owedMore mother father := comparison mother father (accounting mother father god child body fatherhood creation)

/-- II-II.26.10, arg. 2. The objection appeals to Aristotle on the mother’s effort and certainty concerning her child, and then appeals to reciprocity. -/
theorem the_objection_from_maternal_attachment_presupposes_that_love_should_track_received_love
    {P : Type}
    (greaterAttachment owedGreaterReturn : P → P → Prop)
    (mother father : P)
    (aristotle : greaterAttachment mother father)
    (reciprocity : ∀ p q, greaterAttachment p q → owedGreaterReturn p q) :
    owedGreaterReturn mother father := reciprocity mother father aristotle

/-- II-II.26.10, arg. 3. Romans 16 honors Mary’s work, and Sirach 7 recalls the mother’s pangs. The objection uses labor for another as a ground for gratitude. -/
theorem the_objection_from_maternal_labor_uses_gratitude_as_its_measure_of_love
    {P : Type}
    (laboredMore greaterClaimInGratitude : P → P → Prop)
    (mother father : P)
    (labor : laboredMore mother father)
    (gratitude : ∀ p q, laboredMore p q → greaterClaimInGratitude p q) :
    greaterClaimInGratitude mother father := gratitude mother father labor

/-- II-II.26.10, s. c.. Jerome’s comment on Ezekiel refers first to the father and then to the mother. The inference from sequence to rank requires an interpretation of the list. -/
theorem jeromes_order_of_mention_for_the_two_parents_yields_a_ranking_under_the_argumentative_reading
    {P : Type}
    (mentionedBefore rankedBefore : P → P → Prop)
    (father mother : P)
    (jerome : mentionedBefore father mother)
    (interpretation : ∀ x y, mentionedBefore x y → rankedBefore x y) :
    rankedBefore father mother := interpretation father mother jerome

/-- II-II.26.10, ad 1. Aquinas invokes a historical Aristotelian embryology that assigns formative power to the father. He distinguishes the disposition of matter from divine creation of a rational soul. -/
theorem preparing_matter_to_receive_a_rational_soul_is_distinct_from_creating_the_soul_in_aquinass_historical_account
    {P : Type}
    (disposesMatter createsRationalSoul : P → Prop)
    (paternalPower : P)
    (historicalFormativeRole : disposesMatter paternalPower)
    (creationReserved : ¬ createsRationalSoul paternalPower) :
    ¬ (∀ p, disposesMatter p → createsRationalSoul p) := fun h => creationReserved (h paternalPower historicalFormativeRole)

/-- II-II.26.10, ad 2. The reply distinguishes the love owed for a parent’s loving from love owed for generation under the historical account. This also bears on the objection from labor. -/
theorem being_loved_and_being_generated_supply_two_different_reasons_for_friendship
    {R P : Type}
    (rankedBy : R → P → P → Prop)
    (gratitude generation : R)
    (mother father : P)
    (returnOfLove : rankedBy gratitude mother father)
    (historicalOrigin : rankedBy generation father mother)
    (asymmetry : ∀ r a b, rankedBy r a b → ¬ rankedBy r b a) :
    gratitude ≠ generation := fun e => asymmetry generation father mother historicalOrigin (e ▸ returnOfLove)

end Aquinas.OfficesKinshipAndGenerationDisputed
