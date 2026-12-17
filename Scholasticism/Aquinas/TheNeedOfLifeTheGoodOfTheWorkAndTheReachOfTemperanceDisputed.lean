import Scholasticism.Aquinas.MoralGoodness
import Scholasticism.Aquinas.TheObjectOfTouchTheDiscernmentOfFlavorAndTheEnjoymentOfHarmonyDisputed

namespace Aquinas.TheNeedOfLifeTheGoodOfTheWorkAndTheReachOfTemperanceDisputed

/-- II-II.141.6, arg. 1. The objection argues from the soul’s superiority to bodily need. Its negative conclusion about any measure presupposes that the rule of a subordinate use must also be the ultimate rule of the virtue directing it. -/
theorem the_superiority_of_virtue_to_bodily_need_excludes_only_a_lower_good_as_the_virtues_ultimate_measure
    {G : Type}
    (ultimateRule governsUse : G → Prop)
    (bodilyNeed : G)
    (hierarchy : ¬ ultimateRule bodilyNeed)
    (identification : ∀ g, governsUse g → ultimateRule g) :
    ¬ governsUse bodilyNeed := fun h => hierarchy (identification bodilyNeed h)

/-- II-II.141.6, arg. 2. The objection understands necessity as the bare minimum for existence. An interval strictly above that minimum and no higher than a fitting allowance illustrates the additional sense of need that the reply employs. -/
theorem an_amount_exceeding_minimal_subsistence_can_still_fall_within_a_measure_for_living_suitably
    (minimum amount fittingAllowance : Nat)
    (beyondBare : minimum < amount)
    (within : amount ≤ fittingAllowance) :
    ¬ (∀ n, minimum < n → fittingAllowance < n) := fun h => (Nat.not_lt.mpr within) (h amount beyondBare)

/-- II-II.141.6, arg. 3. The objector infers the absence of fault from the presence of a bodily need. An instance meeting that need while violating a duty refutes the proposed sufficiency if a fitting choice must be compatible with the duty. -/
theorem a_health_related_purpose_would_guarantee_an_ordered_choice_only_if_other_requirements_never_applied
    {A : Type}
    (servesHealth meetsDuty fitting : A → Prop)
    (useOfGood : A)
    (health : servesHealth useOfGood)
    (failure : ¬ meetsDuty useOfGood)
    (fullMeasure : ∀ a, fitting a → meetsDuty a) :
    ¬ (∀ a, servesHealth a → fitting a) := fun h => failure (fullMeasure useOfGood (h useOfGood health))

/-- II-II.141.6, s. c.. The contrary cites Augustine’s reading of both Testaments about using temporal goods for necessary ends and offices. The prior argument on proportion shows the negative consequence for a particular disordered use. -/
theorem augustines_measure_of_use_for_life_and_office_excludes_an_outlay_failing_the_due_relation_to_its_end
    {A : Type}
    (exceedsDueNeed proportionate temperate : A → Prop)
    (useOfGood : A)
    (excess : exceedsDueNeed useOfGood)
    (measure : ∀ a, exceedsDueNeed a → ¬ proportionate a)
    (virtue : ∀ a, temperate a → proportionate a) :
    ¬ temperate useOfGood := Aquinas.TemperanceAndMeasure.what_is_for_a_need_is_measured_by_the_end_it_serves exceedsDueNeed proportionate temperate useOfGood excess measure virtue

/-- II-II.141.6, ad 1. Aquinas distinguishes the end of the work from the acting person’s end by the example of construction and a fee. The earlier account of material object and inner intention shows that outward equivalence survives a difference of formal purposes. Human need measures use of an item; beatitude measures the virtue. -/
theorem the_house_as_an_end_of_building_can_remain_the_same_while_the_builders_further_intentions_differ
    {A G S : Type}
    (workOf endOf : A → G)
    (material formal : G → S)
    (firstBuilder secondBuilder : A)
    (sameWork : workOf firstBuilder = workOf secondBuilder)
    (motives : formal (endOf firstBuilder) ≠ formal (endOf secondBuilder)) :
    material (workOf firstBuilder) = material (workOf secondBuilder) ∧ formal (endOf firstBuilder) ≠ formal (endOf secondBuilder) := Aquinas.MoralGoodness.inner_and_outer_specification workOf endOf material formal firstBuilder secondBuilder sameWork motives

inductive RelationToNeed where
  | necessaryForLife | necessaryForLivingWell | harmlessExtra | harmful
  deriving DecidableEq

def permittedUse (r : RelationToNeed) (fitsOccasion : Bool) : Bool :=
  match r with
  | .necessaryForLife | .necessaryForLivingWell => true
  | .harmlessExtra => fitsOccasion
  | .harmful => false

theorem strict_necessity_fitting_use_and_harm_are_distinct_cases_in_aquinas_account_of_pleasure (occasion : Bool) :
    permittedUse .harmlessExtra occasion = occasion ∧
    permittedUse .harmful occasion = false ∧
    permittedUse .necessaryForLivingWell occasion = true := by cases occasion <;> decide

/-- II-II.141.6, ad 3. The reply adds available resources, duties and moral fittingness to bodily suitability. The selected case satisfies the bodily criterion and fails a financial limit, so it cannot warrant unqualified permission on the rule given. -/
theorem an_expenditure_fitting_for_health_can_exceed_a_persons_means_or_conflict_with_an_obligation
    {A : Type}
    (suitableForHealth withinMeans fullyFitting : A → Prop)
    (expenditure : A)
    (health : suitableForHealth expenditure)
    (limit : ¬ withinMeans expenditure)
    (rule : ∀ a, fullyFitting a → withinMeans a) :
    ∃ a, suitableForHealth a ∧ ¬ fullyFitting a := ⟨expenditure,health,fun h => limit (rule expenditure h)⟩

/-- II-II.141.7, arg. 1. The objector points to pleasures humans share with other animals. Its inference needs the principal office of reason to be confined to what is naturally nearest to reason, precisely the point disputed in the reply. -/
theorem a_distance_between_sensible_pleasures_and_reason_excludes_cardinal_status_only_if_principal_virtue_must_address_the_nearest_matter
    {V : Type}
    (remoteMatter cardinal : V → Prop)
    (temperance : V)
    (matter : remoteMatter temperance)
    (restriction : ∀ v, cardinal v → ¬ remoteMatter v) :
    ¬ cardinal temperance := fun h => restriction temperance h matter

/-- II-II.141.7, arg. 2. The objection cites Proverbs 27 and infers that meekness is more principal. Here the inference requires classification by a passion’s immediate intensity without taking the frequency and duration of desire into account. -/
theorem the_impetuosity_of_anger_in_proverbs_settles_priority_only_if_peak_impetus_alone_determines_difficulty
    {V : Type}
    (greatestPeak highestRank : V → Prop)
    (meekness : V)
    (proverbs : greatestPeak meekness)
    (criterion : ∀ v, greatestPeak v → highestRank v) :
    highestRank meekness := criterion meekness proverbs

/-- II-II.141.7, arg. 3. The objection reasons from hope’s rank in the irascible to humility’s rank. It needs the height of the hoped-for good to fix the priority of the office of restraint relative to bodily desire. -/
theorem a_higher_object_of_hope_establishes_priority_over_temperance_only_if_elevation_of_object_fixes_strength_of_appetitive_pull
    {V : Type}
    (higherObject higherOffice : V → V → Prop)
    (humility temperance : V)
    (objects : higherObject humility temperance)
    (ranking : ∀ v w, higherObject v w → higherOffice v w) :
    higherOffice humility temperance := ranking humility temperance objects

/-- II-II.141.7, s. c.. The contrary cites Gregory’s enumeration. The earlier proof instantiates the principle of a cardinal office with the especially difficult work of moderating recurrent natural pleasures. -/
theorem gregorys_list_of_principal_virtues_can_be_explained_by_the_preeminent_exercise_of_moderation_in_temperance
    {V : Type}
    (governsStrongPleasures preeminentModeration cardinal : V → Prop)
    (temperance : V)
    (matter : governsStrongPleasures temperance)
    (characteristic : ∀ v, governsStrongPleasures v → preeminentModeration v)
    (ranking : ∀ v, preeminentModeration v → cardinal v) :
    cardinal temperance := Aquinas.TemperanceAndMeasure.temperance_is_cardinal_by_moderation_in_a_preeminently_difficult_matter governsStrongPleasures preeminentModeration cardinal temperance matter characteristic ranking

/-- II-II.141.7, ad 1. The reply reverses the objector’s evaluation of distance. Moderating a strong sensible impulse can show reason effective where its influence is demanding. The judgment of excellence is made under this proper condition. -/
theorem the_reach_of_reason_into_a_distant_appetite_can_exhibit_an_excellence_of_its_power
    {A : Type}
    (remoteFromReason moderatedByReason showsReach exhibitsExcellence : A → Prop)
    (desire : A)
    (distance : remoteFromReason desire)
    (rule : moderatedByReason desire)
    (reach : ∀ a, remoteFromReason a → moderatedByReason a → showsReach a)
    (assessment : ∀ a, showsReach a → exhibitsExcellence a) :
    exhibitsExcellence desire := assessment desire (reach desire distance rule)

theorem a_short_outburst_can_have_greater_peak_intensity_while_the_competing_desire_is_more_prolonged : ∃ angerPeak desirePeak angerDuration desireDuration : Nat, desirePeak < angerPeak ∧ angerDuration < desireDuration := ⟨5,3,1,4,by decide⟩

/-- II-II.141.7, ad 3. The reply affirms hope’s special rank in its own faculty. Height of the object and strength of attraction are independent. The model excludes a rule always taking the former comparison over into the latter. -/
theorem hope_may_be_directed_to_a_higher_good_while_tactile_desire_moves_the_sensory_appetite_more_strongly
    {P : Type}
    (higherObject strongerAttraction : P → P → Prop)
    (hope desire : P)
    (height : higherObject hope desire)
    (strength : strongerAttraction desire hope)
    (asymmetry : ∀ p q, strongerAttraction p q → ¬ strongerAttraction q p) :
    ¬ (∀ p q, higherObject p q → strongerAttraction p q) := fun h => asymmetry desire hope strength (h hope desire height)

/-- II-II.141.8, arg. 1. The objection uses Ambrose on honor and becomingness. Its conclusion requires praise under this description to indicate unqualified priority, independent of whether the attribution arises from the disorder avoided. -/
theorem ambroses_attribution_of_beauty_to_temperance_implies_absolute_supremacy_only_if_every_eminent_attribution_tracks_the_good_produced
    {V : Type}
    (eminentByBeauty greatest : V → Prop)
    (temperance : V)
    (ambrose : eminentByBeauty temperance)
    (transfer : ∀ v, eminentByBeauty v → greatest v) :
    greatest temperance := transfer temperance ambrose

/-- II-II.141.8, arg. 2. The objection infers a higher rank for temperance from the difficulty of restraining desire. The earlier objection for courage makes explicit the general rule required to rank virtues by difficulty alone. -/
theorem the_comparison_with_justice_by_difficulty_requires_the_same_extra_ordering_rule_as_the_earlier_argument_for_fortitude
    {V : Type}
    (harderMatter greaterVirtue : V → V → Prop)
    (temperance justice : V)
    (difficulty : harderMatter temperance justice)
    (criterion : ∀ v w, harderMatter v w → greaterVirtue v w) :
    greaterVirtue temperance justice := Aquinas.AngerAsPassionAndTheRankOfFortitudeAmongTheCardinalVirtuesDisputed.the_greatest_difficulty_selects_the_greatest_virtue_only_under_a_difficulty_based_ranking harderMatter greaterVirtue temperance justice difficulty criterion

/-- II-II.141.8, arg. 3. The objection calls temperance more common on account of daily use. Inferring superiority from this frequency would require that the virtue with the more frequent occasions serve a more common good. -/
theorem a_more_frequent_occasion_for_moderation_yields_a_higher_rank_only_if_frequency_tracks_common_benefit
    {V : Type}
    (moreFrequent servesWiderGood rankedHigher : V → V → Prop)
    (temperance fortitude : V)
    (daily : moreFrequent temperance fortitude)
    (assimilation : ∀ v w, moreFrequent v w → servesWiderGood v w)
    (principle : ∀ v w, servesWiderGood v w → rankedHigher v w) :
    rankedHigher temperance fortitude := principle temperance fortitude (assimilation temperance fortitude daily)

/-- II-II.141.8, s. c.. The contrary cites the Rhetoric on the honor paid to justice and courage. Aquinas’s answer combines the common good as a standard with the more immediate reference of justice to others. The criterion is stated explicitly. -/
theorem aristotles_public_usefulness_standard_gives_justice_priority_in_the_respect_by_which_it_serves_others
    {V : Type}
    (moreImmediatelyCommon priorByGood : V → V → Prop)
    (justice temperance : V)
    (reach : moreImmediatelyCommon justice temperance)
    (aristotelianStandard : ∀ v w, moreImmediatelyCommon v w → priorByGood v w) :
    priorByGood justice temperance := Aquinas.TemperanceAndMeasure.the_more_immediate_relation_to_common_good_supplies_a_priority_of_justice moreImmediatelyCommon priorByGood justice temperance reach aristotelianStandard

/-- II-II.141.8, ad 1. The reply grounds temperance’s special association with honor in what it prevents. The positive good produced by another virtue can still have priority. Distinct comparisons make the inference from the former to the latter underdetermined. -/
theorem the_great_disorder_a_virtue_wards_off_cannot_by_itself_rank_its_positive_good_above_every_other
    {V : Type}
    (removesGreaterDisorder producesGreaterGood : V → V → Prop)
    (temperance justice : V)
    (avoidance : removesGreaterDisorder temperance justice)
    (greater : producesGreaterGood justice temperance)
    (order : ∀ v w, producesGreaterGood v w → ¬ producesGreaterGood w v) :
    ¬ (∀ v w, removesGreaterDisorder v w → producesGreaterGood v w) := fun h => order justice temperance greater (h temperance justice avoidance)

/-- II-II.141.8, ad 2. Aquinas grants the comparative difficulty and retains the priority of justice by good. The corresponding result for courage in II–II.123 applies to this pair of virtues as well. -/
theorem difficulty_and_the_dignity_of_the_good_can_rank_temperance_and_justice_in_different_orders
    {V : Type}
    (harder better : V → V → Prop)
    (temperance justice : V)
    (difficulty : harder temperance justice)
    (good : better justice temperance)
    (asymmetric : ∀ v w, better v w → ¬ better w v) :
    ¬ (∀ v w, harder v w → better v w) := Aquinas.AngerAsPassionAndTheRankOfFortitudeAmongTheCardinalVirtuesDisputed.different_rankings_by_good_and_by_difficulty_make_difficulty_alone_insufficient_to_order_the_virtues harder better temperance justice difficulty good asymmetric

theorem the_number_of_occasions_and_the_number_of_people_served_can_order_two_acts_differently : ∃ firstFrequency secondFrequency firstReach secondReach : Nat, secondFrequency < firstFrequency ∧ firstReach < secondReach := ⟨7,1,1,8,by decide⟩

end Aquinas.TheNeedOfLifeTheGoodOfTheWorkAndTheReachOfTemperanceDisputed
