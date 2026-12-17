import Scholasticism.Aquinas.InstrumentalOperationAndThePresenceOfGrace

namespace Aquinas.SacramentalPowerFromThePassionAndTheFaithOfTheFathers

/-- III.62.4, arg. 1. The objection rules out an innate spiritual power in a body by its essence and a received one by the mode of the recipient. Its division leaves Aquinas to explain how a body can possess an incomplete power in its use. -/
theorem eliminating_own_and_received_power_excludes_a_spiritual_power_only_on_an_exhaustive_account_of_power
    {E : Type}
    (element : E)
    (ownSpiritual receivedSpiritual hasSpiritualPower : E → Prop)
    (division : ∀ x, hasSpiritualPower x → ownSpiritual x ∨ receivedSpiritual x)
    (essence : ¬ ownSpiritual element)
    (reception : ¬ receivedSpiritual element) :
    ¬ hasSpiritualPower element := fun h => (division _ h).elim essence reception

/-- III.62.4, ad 1. The human voice provides Aquinas’s example of a physical occurrence with an intellectual effect under the direction of a mind. Reuse the article’s distinction of a transient power from a permanent form, taking the spoken word as the instrument. -/
theorem an_audible_utterance_can_move_the_understanding_through_its_origin_in_thought
    {E : Type}
    (voice : E)
    (expressesThought awakensUnderstanding permanentIntellectualForm : E → Prop)
    (speech : expressesThought voice)
    (communication : ∀ x, expressesThought x → awakensUnderstanding x)
    (bodily : ¬ permanentIntellectualForm voice) :
    awakensUnderstanding voice ∧ ¬ permanentIntellectualForm voice := Aquinas.Tertia.an_instrumental_power_can_be_exercised_without_being_a_permanent_natural_form E voice expressesThought awakensUnderstanding permanentIntellectualForm speech communication bodily

/-- III.62.4, arg. 2. The objector rules out the lowest, middle and highest classes of good. Sacraments are necessary for salvation, the power is no natural power of the soul, and it differs from grace and virtue. The elimination depends on taking the offered classification as exhaustive. -/
theorem exclusion_from_each_rank_would_eliminate_a_power_on_a_division_exhaustive_of_all_its_modes
    {E : Type}
    (power : E)
    (least middle highest existsAsGood : E → Prop)
    (division : ∀ x, existsAsGood x → least x ∨ middle x ∨ highest x)
    (comparisons : ¬ least power ∧ ¬ middle power ∧ ¬ highest power) :
    ¬ existsAsGood power := fun h => (division _ h).elim comparisons.1 (fun rest => rest.elim comparisons.2.1 comparisons.2.2)

/-- III.62.4, ad 2. The analogy is Aristotle’s treatment of motion as imperfect act. Alteration is referred to the genus of its completed term, quality. Thus refusal of direct membership need not leave the motion unclassifiable in every respect. -/
theorem the_reduction_of_alteration_to_quality_distinguishes_referred_membership_from_proper_membership_in_a_genus
    {E G : Type}
    (alteration : E)
    (quality : G)
    (referred properlyIn : E → G → Prop)
    (termRule : referred alteration quality)
    (incomplete : ¬ properlyIn alteration quality) :
    ¬ (∀ x g, referred x g → properlyIn x g) := fun all => incomplete (all _ _ termRule)

/-- III.62.4, arg. 3. The objection construes a noble power as a creature separately brought into existence. If such a power must endure, its proposed end with the rite becomes a contradiction. -/
theorem immediate_cessation_of_the_rite_tells_against_a_separately_created_and_enduring_power
    {E : Type}
    (power : E)
    (separatelyCreated persists : E → Prop)
    (duration : ∀ x, separatelyCreated x → persists x)
    (terminus : ¬ persists power) :
    ¬ separatelyCreated power := fun h => terminus (duration _ h)

/-- III.62.4, ad 3. The move from Christ’s blessing and the minister’s application to operation explains why cessation with the use is intelligible. The Epiphany sermon compares this effect with water reaching the hidden places of conscience. -/
theorem the_ministers_use_under_christs_blessing_supplies_the_occasion_of_an_instruments_power
    {U : Type}
    (use finished : U)
    (blessing applied acting : U → Prop)
    (occasion : blessing use ∧ applied use)
    (efficacy : ∀ x, blessing x → applied x → acting x)
    (completion : ¬ applied finished)
    (requirement : ∀ x, acting x → applied x) :
    acting use ∧ ¬ acting finished := ⟨efficacy _ occasion.1 occasion.2,fun h => completion (requirement _ h)⟩

/-- III.62.4, arg. 4. The objection considers words and matter as numerically distinct and assigns a unique bearer to the rite’s one power. Under this account they could not each contain that power as an independently possessed form. -/
theorem assigning_a_unique_subject_to_a_single_power_would_preclude_locating_it_separately_in_two_distinct_elements
    {E : Type}
    (words matter : E)
    (hasPower : E → Prop)
    (distinct : words ≠ matter)
    (separateBearer : ∀ x y, hasPower x → hasPower y → x = y) :
    ¬ (hasPower words ∧ hasPower matter) := fun both => distinct (separateBearer _ _ both.1 both.2)

/-- III.62.4, ad 4. Words and things constitute one sacrament in an ordered operation. Assign efficacy through that whole to its elements. The operation common to both leaves the constituents distinct. -/
theorem two_constituents_of_one_rite_can_exercise_the_same_power_by_sharing_the_order_of_the_whole
    {E R : Type}
    (words matter : E)
    (rite : R)
    (belongs : E → R → Prop)
    (empowered : R → Prop)
    (shares : E → R → Prop)
    (parts : belongs words rite ∧ belongs matter rite)
    (power : empowered rite)
    (ordering : ∀ e r, belongs e r → empowered r → shares e r)
    (distinct : words ≠ matter) :
    (shares words rite ∧ shares matter rite) ∧ words ≠ matter := ⟨⟨ordering _ _ parts.1 power,ordering _ _ parts.2 power⟩,distinct⟩

/-- III.62.4, s. c.. Augustine associates touching the body with washing the heart. The Bede text assigns to the contact of Christ’s flesh the regenerative force in water. Taking the latter as the source of the sacramental use accounts for how the outward and inward effects are joined. -/
theorem the_patristic_witnesses_supply_a_derivative_regenerative_power_of_the_baptismal_water
    {U : Type}
    (washing : U)
    (institutedByChrist regenerative cleansesHeart : U → Prop)
    (contact : institutedByChrist washing)
    (bede : ∀ u, institutedByChrist u → regenerative u)
    (augustine : ∀ u, regenerative u → cleansesHeart u) :
    regenerative washing ∧ cleansesHeart washing := ⟨bede _ contact,augustine _ (bede _ contact)⟩

/-- III.62.5, arg. 1. The objection reads Augustine’s reference to the Word with God and the Word made flesh as an exclusive allocation of their effects. That exclusivity, joined with the human suffering, would exclude the effect in question. -/
theorem an_exclusive_allocation_of_bodily_and_spiritual_life_would_rule_out_a_role_for_the_incarnate_word_in_the_latter
    {E : Type}
    (passion : E)
    (belongsToFlesh givesSpiritualLife : E → Prop)
    (incarnation : belongsToFlesh passion)
    (exclusive : ∀ x, belongsToFlesh x → ¬ givesSpiritualLife x) :
    ¬ givesSpiritualLife passion := exclusive _ incarnation

/-- III.62.5, ad 1. The Word is principal in giving life to the soul. The operations of his humanity can be instrumental in that effect. Reusing the article’s distinction of instruments gives the intermediate link by which a separate rite participates in the action. -/
theorem joining_and_separating_the_instruments_preserves_a_route_from_the_divinity_through_the_humanity_to_the_exterior_rite
    {E : Type}
    (divinity humanity rite : E)
    (moves : E → E → Prop)
    (principalOfSpiritualLife : E → Prop)
    (divine : principalOfSpiritualLife divinity)
    (union : moves divinity humanity)
    (institution : moves humanity rite) :
    principalOfSpiritualLife divinity ∧ (∃ x, moves divinity x ∧ moves x rite) := ⟨divine,Aquinas.Tertia.a_joined_instrument_mediates_action_on_a_separate_instrument E divinity humanity rite moves union institution⟩

/-- III.62.5, arg. 2. The objection appeals to the belief involved in the sacramental word. Faith concerns the Passion, other mysteries of the humanity and the divinity. Taken by itself, mere membership in the objects of faith is shared by more than one such object. -/
theorem the_extension_of_faith_to_several_mysteries_does_not_single_out_one_object_by_membership_alone
    {E : Type}
    (passion other : E)
    (believed : E → Prop)
    (faith : believed passion ∧ believed other)
    (distinction : other ≠ passion) :
    ¬ (∀ e, believed e → e = passion) := fun all => distinction (all _ faith.2)

/-- III.62.5, ad 2. Ephesians 3 grounds the union through faith. Romans 3 identifies faith in the blood for propitiation. The special relation therefore depends on the end of remission as well as on the mystery being believed. -/
theorem faith_can_unite_a_believer_to_many_mysteries_while_remission_has_a_specific_relation_to_the_passion
    {E : Type}
    (passion : E)
    (believed speciallyOrderedToRemission availableForRemission : E → Prop)
    (faith : believed passion)
    (propitiation : speciallyOrderedToRemission passion)
    (application : ∀ e, believed e → speciallyOrderedToRemission e → availableForRemission e) :
    ∃ e, believed e ∧ speciallyOrderedToRemission e ∧ availableForRemission e := ⟨passion,faith,propitiation,application _ faith propitiation⟩

/-- III.62.5, arg. 3. Romans 4:25 names the Resurrection and 1 Corinthians 6 links washing to justification. The objection requires an exclusivity rule to use the first attribution to discount a second such attribution. -/
theorem the_attribution_of_justification_to_the_resurrection_excludes_the_passion_only_if_its_source_is_unique_in_all_respects
    {E : Type}
    (passion rising : E)
    (bearsOnJustification : E → Prop)
    (paul : bearsOnJustification rising)
    (different : passion ≠ rising)
    (uniqueness : ∀ x y, bearsOnJustification x → bearsOnJustification y → x = y) :
    ¬ bearsOnJustification passion := fun h => different (uniqueness _ _ h paul)

/-- III.62.5, ad 3. Aquinas refers justification to a terminus left behind and a terminus attained. III.56.2 ad 4 supplies the corresponding deduction on exemplarity and efficiency. Reuse the result to exhibit common efficient operation and these distinct explanatory appropriations. -/
theorem distinguishing_the_termini_of_justification_preserves_remission_through_the_passion_and_renewal_through_the_resurrection
    {E : Type}
    (passion rising remission newLife : E)
    (causes models : E → E → Prop)
    (efficacy : ∀ e, e = passion ∨ e = rising → causes e remission ∧ causes e newLife)
    (departure : models passion remission)
    (arrival : models rising newLife) :
    (causes passion newLife ∧ causes rising remission) ∧ models passion remission ∧ models rising newLife := Aquinas.TheTwoOrdersOfResurrectionAndTheirCause.remission_and_newness_of_life_have_distinct_exemplars_within_one_justification passion rising remission newLife causes models efficacy departure arrival

/-- III.62.5, s. c.. The gloss at Romans 5 reads the sleeping figure through Christ in death and the origin of the Church’s sacraments. The article identifies two sacramental referents of the sign of water and blood in John 19. -/
theorem the_gloss_on_the_sleeping_adam_reads_the_flow_from_christs_side_in_relation_to_the_church
    {S R : Type}
    (water blood : S)
    (baptism eucharist : R)
    (evokes : S → R → Prop)
    (first : evokes water baptism)
    (second : evokes blood eucharist)
    (distinct : baptism ≠ eucharist) :
    ∃ r s, r ≠ s ∧ evokes water r ∧ evokes blood s := ⟨baptism,eucharist,distinct,first,second⟩

/-- III.62.6, arg. 1. The objection cites the same spirit of faith in 2 Corinthians 4. The transfer from New Law to Old Law needs a premise making identity of the object sufficient to identify the exterior rites’ causal mode. -/
theorem identity_of_the_object_of_faith_would_transfer_sacramental_efficacy_if_that_efficacy_depended_on_the_object_alone
    {S E : Type}
    (old newState : S)
    (faithObject : S → E)
    (riteCauses : S → Prop)
    (spirit : faithObject old = faithObject newState)
    (later : riteCauses newState)
    (transfer : ∀ s t, faithObject s = faithObject t → (riteCauses s ↔ riteCauses t)) :
    riteCauses old := (transfer _ _ spirit).mpr later

/-- III.62.6, ad 1. The reply compares future and accomplished as modes under which faith regards one Passion. Earlier faith can apprehend what will come. The external instrumental relation is subject to the distinct temporal constraint argued in the determination. -/
theorem the_future_passion_can_be_present_to_faith_before_an_exterior_instrument_can_draw_on_its_accomplishment
    {R : Type}
    (earlier : R)
    (signifiesFuture drawsOnAccomplished professesFaith : R → Prop)
    (sign : signifiesFuture earlier)
    (chronology : ∀ r, signifiesFuture r → ¬ drawsOnAccomplished r)
    (profession : ∀ r, signifiesFuture r → professesFaith r) :
    professesFaith earlier ∧ ¬ drawsOnAccomplished earlier := ⟨profession _ sign,Aquinas.Tertia.faith_can_reach_a_future_event_without_an_earlier_external_rite_being_its_instrument R earlier signifiesFuture drawsOnAccomplished sign chronology⟩

/-- III.62.6, arg. 2. Leviticus 8 speaks of Moses sanctifying Aaron and his sons in their vestments. If every such use reported inward justification, the inference to grace would follow. The reply distinguishes the consecration to worship. -/
theorem applying_one_sense_of_sanctification_to_leviticus_would_infer_grace_from_the_consecration_of_aaron
    {P : Type}
    (aaron : P)
    (describedAsSanctified justified : P → Prop)
    (leviticus : describedAsSanctified aaron)
    (uniform : ∀ p, describedAsSanctified p → justified p) :
    justified aaron := uniform _ leviticus

/-- III.62.6, ad 2. Aquinas explains the use of sanctification by the assignment to divine worship, itself ordered to prefigure the Passion. The passage thus yields a figural relation through the priestly office. Inward justification is a distinct question. -/
theorem aarons_consecration_in_vestments_can_signify_the_passion_through_its_order_to_worship
    {P : Type}
    (aaron : P)
    (invested servesCult figuresPassion : P → Prop)
    (vestment : invested aaron)
    (dedication : ∀ p, invested p → servesCult p)
    (figure : ∀ p, servesCult p → figuresPassion p) :
    servesCult aaron ∧ figuresPassion aaron := ⟨dedication _ vestment,figure _ (dedication _ vestment)⟩

/-- III.62.6, arg. 3. Aquinas’s objection quotes the same comparison of healing as Lombard IV.1 c.7. Bede’s fuller wording there assigns rest in Abraham’s bosom while entrance was awaited. The Master’s paired argument bounds the equality cited by the objection before the further analogy of two gateways can be considered. -/
theorem bedes_equality_of_healing_in_the_two_rites_leaves_open_the_period_of_waiting_for_entrance
    {P : Type}
    (ancestor : P)
    (remedy cleansed rested awaiting entered : P → Prop)
    (witness : remedy ancestor ∧ rested ancestor)
    (healing : ∀ p, remedy p → cleansed p)
    (bosom : ∀ p, rested p → awaiting p)
    (hope : ∀ p, awaiting p → ¬ entered p) :
    (cleansed ancestor ∧ rested ancestor ∧ awaiting ancestor ∧ ¬ entered ancestor) ∧ ¬ (∀ p, cleansed p → entered p) := Lombard.bedes_expectant_rest_distinguishes_remission_from_immediate_entrance_into_heaven ancestor remedy cleansed rested awaiting entered witness healing bosom hope

/-- III.62.6, ad 3. Romans 4 supplies an earlier justification and a later seal, as in Lombard IV.1. Aquinas additionally retracts the hypothesis that grace could make a person worthy of life yet lack the power to resist temptation. This is a capacity claim. The article never promises that every such person will actually resist. -/
theorem abrahams_seal_and_the_positive_power_of_grace_exclude_the_proposed_split_between_merit_and_resistance
    {S P : Type}
    (before after : S)
    (child : P)
    (justByFaith circumcised sealed : S → Prop)
    (hasGrace canResist canMerit : P → Prop)
    (abraham : justByFaith before ∧ ¬ circumcised before)
    (rite : circumcised after)
    (sealRule : ∀ s, circumcised s → justByFaith before → sealed s)
    (gift : hasGrace child)
    (leastGrace : ∀ p, hasGrace p → canResist p ∧ canMerit p) :
    (sealed after ∧ ¬ (∀ s, justByFaith s → circumcised s)) ∧ (canMerit child ∧ canResist child) := by
  have faithSeal := Lombard.abrahams_earlier_justification_makes_his_later_circumcision_a_seal_of_a_faith_he_already_had before after justByFaith circumcised sealed abraham rite sealRule
  have powers := leastGrace child gift
  exact ⟨⟨faithSeal.2.1.2,faithSeal.2.2⟩,powers.2,powers.1⟩

/-- III.62.6, s. c.. The gloss reads Galatians 4 as describing the Law’s incapacity for complete justification. Aquinas takes that complete justification as an effect of conferring grace. This argument concerns the efficacy assigned to the rites themselves. -/
theorem the_gloss_on_pauls_weak_elements_opposes_their_justificatory_power_to_the_effect_of_grace
    {R : Type}
    (earlier : R)
    (confersGrace fullyJustifies : R → Prop)
    (gloss : ¬ fullyJustifies earlier)
    (grace : ∀ r, confersGrace r → fullyJustifies r) :
    ¬ confersGrace earlier := fun h => gloss (grace _ h)

/-- III.62.6, co.. The distinction turns on two orders. The Passion falls after the earlier profession in time. It can be present to intention then, while an exterior effect from a cause requires that cause to exist by the time of the effect. The two date inequalities make these modes demonstrably distinct. -/
theorem a_future_event_can_be_intended_while_its_date_precludes_efficient_action_through_an_earlier_exterior_rite
    {E : Type}
    (earlierRite passion : E)
    (date : E → Nat)
    (intended efficientSource : E → E → Prop)
    (orderInTime : date earlierRite < date passion)
    (faith : intended earlierRite passion)
    (efficiency : ∀ x y, efficientSource x y → date x ≤ date y) :
    (intended earlierRite passion ∧ ¬ efficientSource passion earlierRite) ∧ ¬ (∀ x y, intended x y → efficientSource y x) := by
  have excluded : ¬ efficientSource passion earlierRite := fun h => Nat.not_le_of_gt orderInTime (efficiency _ _ h)
  exact ⟨⟨faith,excluded⟩,fun conflates => excluded (conflates _ _ faith)⟩

end Aquinas.SacramentalPowerFromThePassionAndTheFaithOfTheFathers
