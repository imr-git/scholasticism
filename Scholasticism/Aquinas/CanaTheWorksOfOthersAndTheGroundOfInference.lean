import Scholasticism.Aquinas.MoralJustification
import Scholasticism.Aquinas.MiraclesAsSignsAndTheScopeOfCreatedPower

namespace Aquinas.CanaTheWorksOfOthersAndTheGroundOfInference

/-- III.43.3, arg. 1. The objection appeals to a book of the Savior’s infancy against the priority of Cana. The comparison is chronological and conditional upon treating the infancy narrative as accurate. The article rejects that basis in its answer. -/
theorem an_authentic_earlier_childhood_sign_would_contradict_a_strict_first_sign_at_cana
    {E : Type}
    (childhood cana : E)
    (earlier : E → E → Prop)
    (sign firstSign : E → Prop)
    (report : sign childhood)
    (ages : earlier childhood cana)
    (firstCondition : ∀ x y, firstSign y → earlier x y → ¬ sign x) :
    ¬ firstSign cana := fun first => firstCondition _ _ first ages report

/-- III.43.3, ad 1. Chrysostom infers from John 1:31 that the public had needed a witness to identify Christ. If signs from childhood of the kind alleged would already have removed that need, the earlier series is incompatible with the narrated office. The conditional does not amount to an archaeological proof about every childhood event. -/
theorem johns_statement_of_the_baptists_manifesting_office_counts_against_a_public_series_of_prior_infant_signs_on_chrysostoms_assumption
    {P : Type}
    (christ : P)
    (priorPublicSigns needsIdentification : P → Prop)
    (baptist : needsIdentification christ)
    (publicity : ∀ p, priorPublicSigns p → ¬ needsIdentification p) :
    ¬ priorPublicSigns christ := fun early => publicity _ early baptist

/-- III.43.3, arg. 2. The objector grants divine power from conception and treats its possession as sufficient for an actual sign at each time. It is the passage from power to its exercise that requires a further premise. -/
theorem divine_power_present_from_conception_implies_signs_in_infancy_only_if_possession_and_exercise_are_simultaneous
    {T : Type}
    (first : T)
    (hasPower exercisesInSigns : T → Prop)
    (union : hasPower first)
    (actualization : ∀ t, hasPower t → exercisesInSigns t) :
    exercisesInSigns first := actualization _ union

/-- III.43.3, ad 2. Aquinas makes the timing of signs serve faith both in Christ’s power and in his true flesh. The earlier argument from the ordinary interval of growth in III.39.3 explains its evidential purpose. Full power can precede public teaching and the exercise of public signs. -/
theorem a_period_of_ordinary_human_growth_can_support_faith_in_the_incarnation_while_the_power_for_signs_is_already_present
    {T : Type}
    (early mature : T)
    (grows displaysHumanity teaches hasPower publicSigns : T → Prop)
    (childhood : grows early ∧ ¬ teaches early)
    (evidence : ∀ t, grows t → displaysHumanity t)
    (adulthood : teaches mature)
    (power : hasPower early)
    (connection : ∀ t, publicSigns t → teaches t) :
    (displaysHumanity early ∧ teaches mature) ∧ (hasPower early ∧ ¬ publicSigns early) := by
  have proofOfFlesh := Aquinas.AgeExceptionsAndTheTwoCrossings.an_ordinary_interval_of_bodily_growth_can_itself_serve_the_evidence_for_true_humanity early mature grows displaysHumanity teaches childhood evidence adulthood
  exact ⟨proofOfFlesh.1,⟨power,fun publicly => childhood.2 (connection early publicly)⟩⟩

/-- III.43.3, arg. 3. Luke 5 supplies the work of the extraordinary catch, and the objector sees disciples already gathered before Cana. Inferring prior signs for every earlier disciple generalizes the particular case of Peter. -/
theorem a_miracle_in_peters_call_proves_no_universal_requirement_of_prior_signs_without_a_rule_covering_every_call
    {P : Type}
    (peter earlierDisciple : P)
    (follows seesSign : P → Prop)
    (luke : follows peter ∧ seesSign peter)
    (earlier : follows earlierDisciple)
    (requires : ∀ p, follows p → seesSign p) :
    seesSign peter ∧ seesSign earlierDisciple := ⟨luke.2,requires _ earlier⟩

/-- III.43.3, ad 3. Aquinas cites Chrysostom on John 2:11 to distinguish fuller belief from belief beginning then. Augustine also allows the designation disciples to be proleptic. The first interpretation is modeled by a positive prior degree and a subsequent increase. -/
theorem belief_after_cana_can_deepen_existing_faith_without_marking_its_first_instant
    (prior later : Nat)
    (initial : 0 < prior)
    (increase : prior < later) :
    0 < later ∧ prior ≠ 0 := by omega

/-- III.43.3, s. c.. John 2:11 calls the event a beginning of signs. Reading this as first within the same series rules out an earlier member of that series. The scope matters to the later argument against the infancy narratives. -/
theorem johns_description_of_cana_as_the_beginning_of_signs_excludes_an_earlier_sign_in_the_same_series
    {E : Type}
    (cana : E)
    (signOfSeries : E → Prop)
    (earlier : E → E → Prop)
    (john : signOfSeries cana)
    (beginning : ∀ e, earlier e cana → ¬ signOfSeries e) :
    signOfSeries cana ∧ ¬ (∃ e, earlier e cana ∧ signOfSeries e) := ⟨john,fun ⟨e,before,sign⟩ => beginning e before sign⟩

/-- III.43.4, arg. 1. The objection compares healings or restorations to life performed by prophets and by Christ. The shared class prevents identifying the person solely from that class. It leaves open the authority by which the person performs it. -/
theorem a_work_of_the_same_visible_kind_in_a_prophet_defeats_uniqueness_of_its_outward_kind
    {P K : Type}
    (christ prophet : P)
    (kind : K)
    (works : P → K → Prop)
    (both : works christ kind ∧ works prophet kind)
    (distinct : prophet ≠ christ) :
    (works christ kind ∧ works prophet kind) ∧ ¬ (∀ p, works p kind → p = christ) := ⟨both,fun only => distinct (only _ both.2)⟩

/-- III.43.4, ad 1. The reply cites Augustine’s letter to Volusian concerning both the continuity of the prophetic signs and features proper to Christ. The same kind of event can be witnessed in two ministries while the alleged mode of agency distinguishes them. -/
theorem outward_resemblance_to_a_prophetic_sign_leaves_room_for_a_difference_in_the_authority_by_which_it_is_performed
    {P K : Type}
    (christ prophet : P)
    (kind : K)
    (works ownsPower : P → K → Prop)
    (shared : works christ kind ∧ works prophet kind)
    (distinction : ownsPower christ kind ∧ ¬ ownsPower prophet kind) :
    (works prophet kind ∧ ¬ ownsPower prophet kind) ∧ ¬ (∀ p q k, works p k → works q k → (ownsPower p k ↔ ownsPower q k)) := ⟨⟨shared.2,distinction.2⟩,fun uniform => distinction.2 ((uniform _ _ _ shared.1 shared.2).mp distinction.1)⟩

/-- III.43.4, arg. 2. The objection extends John 14:12 to a comparison of originating powers. The inference requires assigning the later works to believers as independent agents, a premise questioned by Augustine’s account of Christ acting in them. -/
theorem greater_effects_in_believers_would_outrank_christs_power_only_if_greater_effects_were_independent_of_his_agency
    {P : Type}
    (believer christ : P)
    (greaterEffect independentPower : P → P → Prop)
    (john : greaterEffect believer christ)
    (independence : ∀ p q, greaterEffect p q → independentPower p q) :
    independentPower believer christ := independence _ _ john

/-- III.43.4, ad 2. In Augustine’s reading of John 14 the work done through believers still depends on Christ. He also distinguishes the mercy shown in justifying the ungodly from the power needed to create the just. The earlier comparison of gift and desert in I–II.113.9 establishes the possible ranking by mercy while an equal-power comparison is retained. -/
theorem justifying_a_sinner_can_show_greater_mercy_without_demanding_a_greater_degree_of_divine_power
    {G : Type}
    (restoration creation : G)
    (exceedsDesert greaterMercy : G → G → Prop)
    (rankPower : G → Nat)
    (gift : exceedsDesert restoration creation)
    (rule : ∀ x y, exceedsDesert x y → greaterMercy x y)
    (power : rankPower restoration = rankPower creation) :
    (greaterMercy restoration creation ∧ rankPower restoration = rankPower creation) ∧ ¬ (∀ x y, greaterMercy x y → rankPower y < rankPower x) := by
  have mercy := Aquinas.MoralJustification.the_measure_of_mercy_depends_on_the_gift_relative_to_the_recipient exceedsDesert greaterMercy restoration creation gift rule
  refine ⟨⟨mercy,power⟩,fun uniform => ?_⟩
  have unequal := uniform restoration creation mercy
  omega

/-- III.43.4, arg. 3. The objection rejects induction from one instance to an unrestricted power concerning all effects. Two agents which agree on one possible effect but differ on another defeat that proposed generalization. -/
theorem a_single_particular_work_does_not_establish_universal_power_on_the_basis_of_an_unrestricted_generalization
    {P E : Type}
    (first other : P)
    (sign further : E)
    (canDo : P → E → Prop)
    (shared : canDo first sign ∧ canDo other sign)
    (difference : canDo first further ∧ ¬ canDo other further) :
    ¬ (∀ p q e, canDo p e → canDo q e → ∀ f, canDo p f ↔ canDo q f) := fun all => difference.2 ((all _ _ _ shared.1 shared.2 further).mp difference.1)

/-- III.43.4, ad 3. Aquinas compares reasoning from a particular exercise of rationality and from a strict miracle performed by one’s own power. Applying the I.110 argument through III.43.2 excludes a merely created agent as such, and a stated exhaustive distinction gives the positive conclusion. The exclusivity premise bears the weight of the inference. -/
theorem one_proper_work_can_identify_the_kind_of_agent_under_an_exclusivity_principle_without_enumerating_every_effect
    {P E : Type}
    (christ : P)
    (work : E)
    (own : P → E → Prop)
    (merelyCreated divine : P → Prop)
    (within strict : E → Prop)
    (act : own christ work)
    (miracle : strict work)
    (scope : ∀ p e, merelyCreated p → own p e → within e)
    (proper : ∀ e, strict e → ¬ within e)
    (alternatives : merelyCreated christ ∨ divine christ) :
    divine christ := by
  rcases alternatives with created | divinity
  · have excluded := Aquinas.MiraclesAsSignsAndTheScopeOfCreatedPower.a_work_beyond_the_created_order_cannot_be_produced_by_a_creatures_own_power_under_the_definition_of_miracle christ work own merelyCreated within strict created scope proper miracle
    exact False.elim (excluded act)
  · exact divinity

/-- III.43.4, s. c.. John 5:36 represents the works as given by the Father and as witnesses concerning Christ. The pairing identifies the relation Aquinas seeks to explain, before the argument assigns conditions of sufficiency. -/
theorem john_ascribes_a_testimonial_role_to_the_works_received_from_the_father
    {W : Type}
    (work : W)
    (givenByFather testifies : W → Prop)
    (john : givenByFather work ∧ testifies work) :
    ∃ w, givenByFather w ∧ testifies w := ⟨work,john⟩

end Aquinas.CanaTheWorksOfOthersAndTheGroundOfInference
