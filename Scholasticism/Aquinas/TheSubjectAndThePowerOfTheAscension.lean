import Scholasticism.Lombard.DeathAndPersonalUnionArguments
import Scholasticism.Aquinas.TertiaAscension
import Scholasticism.Aquinas.TheTwoOrdersOfResurrectionAndTheirCause

namespace Aquinas.TheSubjectAndThePowerOfTheAscension

/-- III.57.1, arg. 1. The objection applies Aristotle’s account of subjects possessing their good perfectly to the glorified humanity. Adding the claim that every such subject is immobile would exclude local movement. -/
theorem an_unqualified_rule_identifying_optimal_possession_of_good_with_immobility_would_exclude_ascent
    {S : Type}
    (christ : S)
    (perfect moves : S → Prop)
    (glory : perfect christ)
    (aristotle : ∀ s, perfect s → ¬ moves s) :
    ¬ moves christ := aristotle _ glory

/-- III.57.1, ad 1. Aquinas ascribes absolute immutability to God and recalls that the nature assumed by the Son remains created. Augustine’s condition on creatures therefore leaves susceptibility to some change in the humanity. -/
theorem the_created_nature_retains_susceptibility_to_change_after_its_assumption
    {N : Type}
    (humanity deity : N)
    (created mutable : N → Prop)
    (assumption : created humanity)
    (creatures : ∀ n, created n → mutable n)
    (malachi : ¬ mutable deity) :
    mutable humanity ∧ humanity ≠ deity := ⟨creatures _ assumption,fun same => malachi (same ▸ creatures _ assumption)⟩

/-- III.57.1, arg. 2. The objection assigns every motion an improved intrinsic condition and finds neither soul nor body newly perfected. Its conclusion needs the restriction of gain to essential perfection. -/
theorem absence_of_gain_in_essential_glory_would_exclude_motion_if_every_fitting_motion_increased_essential_glory
    {E : Type}
    (ascent : E)
    (fitting increasesGlory : E → Prop)
    (complete : ¬ increasesGlory ascent)
    (demand : ∀ e, fitting e → increasesGlory e) :
    ¬ fitting ascent := fun h => complete (demand _ h)

/-- III.57.1, ad 2. The risen Christ already possesses the fullness of glory. Aquinas assigns the gain to fitting location and to joy in an event now accomplished. If essential glory is constant and the place newly fitting, the latter need not increase the former. -/
theorem a_change_in_the_fittingness_of_location_can_accompany_unchanged_essential_glory
    {T : Type}
    (before after : T)
    (essential : T → Nat)
    (fittingPlace : T → Prop)
    (full : essential before = essential after)
    (arrival : fittingPlace after)
    (previous : ¬ fittingPlace before) :
    essential before = essential after ∧ before ≠ after := ⟨full,fun same => previous (same ▸ arrival)⟩

/-- III.57.1, arg. 3. The desire of Luke 17 points to an evident benefit of Christ’s bodily company. The objection supposes that the other benefits of departure could not outweigh it. -/
theorem the_desire_to_see_christ_again_supports_continued_presence_only_under_a_rule_of_exclusive_benefit
    {M : Type}
    (company : M)
    (desired mostBeneficial : M → Prop)
    (luke : desired company)
    (valuation : ∀ m, desired m → mostBeneficial m) :
    mostBeneficial company := valuation _ luke

/-- III.57.1, ad 3. The reply associates withdrawal with faith, the head’s entry with hope and the heavenly treasure with charity. The proof takes the promised continuity of divine presence from Matthew and applies the rule connecting a member to the head who enters. -/
theorem divine_presence_and_the_heads_entry_leave_the_members_a_ground_for_hope_after_the_withdrawal_of_bodily_presence
    {P : Type}
    (head disciple : P)
    (enters bodilyPresent divinePresent : P → Prop)
    (united hopes : P → P → Prop)
    (arrival : enters head)
    (member : united disciple head)
    (john : ∀ x y, united x y → enters y → hopes x y)
    (withdrawal : ¬ bodilyPresent head)
    (matthew : divinePresent head) :
    (hopes disciple head ∧ divinePresent head) ∧ ¬ bodilyPresent head := ⟨⟨Aquinas.Tertia.the_heads_entry_gives_the_members_a_reason_for_hope P head disciple enters united hopes arrival member john,matthew⟩,withdrawal⟩

/-- III.57.1, arg. 4. Aquinas’s objector cites Gregory on the unchanged condition of the risen body. That would fix the timing of departure only if equal bodily states always gave the same decision about departure. -/
theorem the_lack_of_a_new_bodily_change_would_exclude_a_later_ascent_only_if_the_time_of_departure_depended_on_bodily_state_alone
    {T S : Type}
    (easter fortieth : T)
    (state : T → S)
    (fitting : T → Prop)
    (same : state easter = state fortieth)
    (rule : ∀ t u, state t = state u → (fitting t ↔ fitting u))
    (earlier : ¬ fitting easter) :
    ¬ fitting fortieth := fun h => earlier ((rule _ _ same).mpr h)

/-- III.57.1, ad 4. Acts 1 relates the forty-day interval to manifestations of life. Aquinas treats confirmation of resurrection as a further purpose determining the time of ascent. The proof distinguishes the pedagogical function of the interval from a change in bodily glory. -/
theorem the_interval_for_evidence_can_explain_a_delay_while_the_glorified_condition_remains_the_same
    {T S : Type}
    (early later : T)
    (state : T → S)
    (completeWitness : T → Prop)
    (same : state early = state later)
    (evidence : completeWitness later)
    (initial : ¬ completeWitness early) :
    state early = state later ∧ ¬ (∀ t u, state t = state u → (completeWitness t ↔ completeWitness u)) := ⟨same,fun all => initial ((all _ _ same).mpr evidence)⟩

/-- III.57.1, s. c.. John 20:17 has Jesus tell Mary to announce his ascent to the Father. The object of this directional language is supplied by the text. -/
theorem the_announcement_to_mary_names_the_father_as_the_goal_of_ascent
    {P : Type}
    (son father : P)
    (announcesAscentTo : P → P → Prop)
    (john : announcesAscentTo son father) :
    ∃ p, announcesAscentTo son p := ⟨father,john⟩

/-- III.57.2, arg. 1. The objection cites the Psalm and Deuteronomy, both earlier than the Incarnation. Treating all such uses as proper local motion would yield the proposed conclusion. -/
theorem earlier_predications_of_ascent_would_entail_literal_divine_motion_if_every_predication_were_literal
    {P : Type}
    (god : P)
    (describedAsAscending movedLocally : P → Prop)
    (psalm : describedAsAscending god)
    (literal : ∀ p, describedAsAscending p → movedLocally p) :
    movedLocally god := literal _ psalm

/-- III.57.2, ad 1. Aquinas offers both prophetic reference to God incarnate and figurative reference to the subjection of creatures. A reading in which God rises in a humbled heart supplies an instance with a nonlocal sense. -/
theorem a_prophetic_or_figurative_predication_of_ascent_does_not_imply_spatial_displacement_of_the_divine_nature
    {E : Type}
    (humanHeart : E)
    (figuresAscent localMovement : E → Prop)
    (subjection : figuresAscent humanHeart)
    (immobility : ¬ localMovement humanHeart) :
    ¬ (∀ e, figuresAscent e → localMovement e) := fun all => immobility (all _ subjection)

/-- III.57.2, arg. 2. The objection cites John 3 and Ephesians 4 on the same person descending and ascending. Its conclusion requires transferring the relevant nature from one predicate of that person to the other. -/
theorem the_same_subject_of_ascent_and_descent_would_require_the_same_respect_only_under_an_extra_identity_principle
    {R : Type}
    (descent ascent divine : R)
    (first : descent = divine)
    (sameRespect : ascent = descent) :
    ascent = divine := sameRespect.trans first

/-- III.57.2, ad 2. Lombard III.22.4 uses John 3:13 to distinguish a single personal referent from the nature according to which a predicate is true. The same rule applies to bodily ascent. Aquinas further distinguishes the Incarnation as a descent by assumption from the local descent below the earth. -/
theorem the_same_divine_and_human_subject_of_ascent_and_descent_does_not_make_bodily_motion_proper_to_divinity
    {P R : Type}
    (sonOfMan sonOfGod : P)
    (human divine : R)
    (locallyAscends : P → R → Prop)
    (one : sonOfMan = sonOfGod)
    (localAscent : locallyAscends sonOfMan human)
    (immobility : ¬ locallyAscends sonOfGod divine) :
    locallyAscends sonOfGod human ∧ ¬ locallyAscends sonOfMan divine := Lombard.one_personal_referent_allows_either_title_without_assigning_crucifixion_to_divinity sonOfMan sonOfGod human divine locallyAscends one localAscent immobility

/-- III.57.2, arg. 3. The objection invokes John 14 on the Father being greater under the human qualification. Its further premise makes natural equality the only possible interpretation of reaching the Father. -/
theorem ascending_to_the_father_would_exclude_reference_to_the_humanity_if_it_meant_reaching_equality_of_nature
    {R : Type}
    (human : R)
    (reaches equalsByNature : R → Prop)
    (john : ¬ equalsByNature human)
    (reading : ∀ r, reaches r → equalsByNature r) :
    ¬ reaches human := fun h => john (reading _ h)

/-- III.57.2, ad 3. The reply points ahead to the two accounts of session in III.58. Equality of nature and the bestowed exaltation of the humanity give two grounds for the one personal attribution. -/
theorem sitting_at_the_fathers_right_can_be_referred_to_each_nature_with_distinct_meanings
    {R : Type}
    (human divine : R)
    (naturalEquality exalted saidToSit : R → Prop)
    (equality : naturalEquality divine)
    (gift : exalted human)
    (first : ∀ r, naturalEquality r → saidToSit r)
    (second : ∀ r, exalted r → saidToSit r) :
    saidToSit divine ∧ saidToSit human := ⟨first _ equality,second _ gift⟩

/-- III.57.2, s. c.. The gloss on Ephesians 4:9 gives the human qualification to both local movements. It supplies an instance of one respect applying to both, leaving open other senses of descent. -/
theorem the_gloss_on_ephesians_predicates_ascent_and_descent_of_the_humanity
    {R : Type}
    (human : R)
    (ascends descends : R → Prop)
    (gloss : ascends human ∧ descends human) :
    ∃ r, ascends r ∧ descends r := ⟨human,gloss⟩

/-- III.57.3, arg. 1. Mark 16 and Acts 1 use passive forms. Inferring that Christ lacked the power of ascent requires an additional exclusion of every instance of self-agency where the act is attributed to another. -/
theorem the_passive_language_of_being_taken_up_excludes_self_agency_only_on_an_exclusive_reading_of_agency
    {P : Type}
    (christ : P)
    (takenUp ownPower : P → Prop)
    (acts : takenUp christ)
    (exclusive : ∀ p, takenUp p → ¬ ownPower p) :
    ¬ ownPower christ := exclusive _ acts

/-- III.57.3, ad 1. Aquinas explicitly reapplies the account of resurrection in III.53.4. On the identity of divine power, the Son’s own ascent and the Father’s raising him can both be affirmed while the personal distinction remains. -/
theorem the_ascent_can_be_attributed_to_the_father_and_to_the_son_by_the_same_divine_power
    {P A : Type}
    (father son : P)
    (power : P → A)
    (lifts : A → P → Prop)
    (acts : lifts (power father) son)
    (common : power father = power son)
    (persons : father ≠ son) :
    (lifts (power father) son ∧ lifts (power son) son) ∧ father ≠ son := Aquinas.TheSensesOfRisingItsDateAndItsAgent.the_fathers_and_the_sons_shared_divine_power_allows_both_attributions_of_the_rising father son power lifts acts common persons

/-- III.57.3, arg. 2. The objection starts from the Aristotelian tendency of earthy bodies to move downward. It presupposes that every own power of Christ’s body is exhausted by this tendency. -/
theorem treating_the_tendency_of_an_earthly_body_as_an_exhaustive_account_of_its_power_would_exclude_unaided_ascent
    {B : Type}
    (body : B)
    (earthy ownAscent : B → Prop)
    (material : earthy body)
    (exhaustive : ∀ b, earthy b → ¬ ownAscent b) :
    ¬ ownAscent body := exhaustive _ material

/-- III.57.3, ad 2. Aquinas adopts the account of complete obedience to the blessed soul, alongside divine power as the first origin. The body can ascend through that obedience while elemental bodily power alone does not suffice. -/
theorem the_glorified_souls_ability_to_move_the_body_is_distinct_from_elemental_bodily_tendency
    {B : Type}
    (body : B)
    (obeys wills ascent elementalAscent : B → Prop)
    (glory : obeys body)
    (volition : wills body)
    (agility : ∀ b, obeys b → wills b → ascent b)
    (nature : ¬ elementalAscent body) :
    ascent body ∧ ¬ elementalAscent body := ⟨Aquinas.Tertia.the_power_of_the_glorified_soul_provides_an_intrinsic_cause_of_bodily_ascent B body obeys wills ascent glory volition agility,nature⟩

/-- III.57.3, arg. 3. The objection compares infinite power with the duration of the disciples’ sight. It can exclude divine power only if an effect’s duration measures the acting power without regard to the recipient. -/
theorem the_visible_duration_of_ascent_would_rule_out_divine_power_if_every_divine_effect_were_instantaneous
    {E : Type}
    (ascent : E)
    (instantaneous fromGod : E → Prop)
    (acts : ¬ instantaneous ascent)
    (inference : ∀ e, fromGod e → instantaneous e) :
    ¬ fromGod ascent := fun h => acts (inference _ h)

/-- III.57.3, ad 3. Thomas invokes Physics VI on spatial parts of bodily motion and the corresponding parts of time. Given that a bodily ascent traverses spatial parts and the transmitted physical account, divine causation need not result in an instantaneous displacement. -/
theorem divisible_spatial_motion_can_have_duration_under_divine_power
    {E : Type}
    (ascent : E)
    (spatialParts temporalParts fromGod : E → Prop)
    (distance : spatialParts ascent)
    (physics : ∀ e, spatialParts e → temporalParts e)
    (cause : fromGod ascent) :
    temporalParts ascent ∧ ¬ (∀ e, fromGod e → ¬ temporalParts e) := ⟨physics _ distance,fun all => all _ cause (physics _ distance)⟩

/-- III.57.3, s. c.. Gregory uses the chariot of Elijah as an indication of external assistance. His complementary identification of Christ as creator grounds the attribution of power to Christ. The absence of a chariot alone does not establish this positive conclusion. -/
theorem gregory_distinguishes_elijahs_chariot_from_the_power_attributed_to_christs_ascent
    {P : Type}
    (elijah christ : P)
    (helped creator hasPower : P → Prop)
    (chariot : helped elijah)
    (christology : creator christ)
    (source : ∀ p, creator p → hasPower p) :
    helped elijah ∧ hasPower christ := ⟨chariot,source _ christology⟩

end Aquinas.TheSubjectAndThePowerOfTheAscension
