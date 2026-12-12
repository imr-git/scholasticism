import Scholasticism.Aquinas.TheEndOfCourageItsDelightAndTheEvidenceOfHabitDisputed

namespace Aquinas.AngerAsPassionAndTheRankOfFortitudeAmongTheCardinalVirtuesDisputed

/-- II-II.123.10, arg. 1. The objector invokes Aristotle on the persistence of bodily passion. If every suitable instrument must be immediately subject to dismissal, a passion that persists at that moment fails the test. -/
theorem the_objection_to_anger_as_an_instrument_relies_on_the_inability_to_set_a_passion_aside_at_will
    {A : Type}
    (immediatelyDismissible suitableInstrument : A → Prop)
    (movement : A)
    (persistence : ¬ immediatelyDismissible movement)
    (toolCondition : ∀ a, suitableInstrument a → immediatelyDismissible a) :
    ¬ suitableInstrument movement := fun h => persistence (toolCondition movement h)

/-- II-II.123.10, arg. 2. The objection cites Seneca in opposing unstable anger to reason. The inference from the sufficiency of reason to a ban on any cooperation by a less perfect instrument requires the stated exclusion principle. -/
theorem senecas_claim_about_the_sufficiency_of_reason_excludes_supplementation_only_with_a_further_premise
    {A : Type}
    (reasonSuffices mayUsePassion : A → Prop)
    (act : A)
    (independence : reasonSuffices act)
    (excludes : ∀ a, reasonSuffices a → ¬ mayUsePassion a) :
    ¬ mayUsePassion act := excludes act independence

/-- II-II.123.10, arg. 3. The objector compares passions that can make acts more vehement. Its inference against anger requires that equal application of the description implies equal suitability. The reply distinguishes a passion’s direct object from its incidental contribution. -/
theorem the_objection_from_sorrow_and_desire_requires_all_sources_of_intensity_to_be_equally_fitting
    {P : Type}
    (intensifies suitable : P → Prop)
    (anger sorrow : P)
    (shared : intensifies anger ∧ intensifies sorrow)
    (unsuitable : ¬ suitable sorrow)
    (parity : ∀ a b, intensifies a → intensifies b → suitable a → suitable b) :
    ¬ suitable anger := fun h => unsuitable (parity anger sorrow shared.1 shared.2 h)

/-- II-II.123.10, s. c.. Aquinas reads Aristotle as allowing cooperation by a moderated sensitive movement. His earlier comparison of Stoic and Peripatetic vocabulary exhibits an instance of sensitive appetite that does not meet the definition of disorder. -/
theorem a_reasonably_ordered_movement_can_count_as_passion_in_aristotles_sense_without_counting_as_disorder
    {A : Type}
    (sensitive ordered disordered : A → Prop)
    (movement : A)
    (passion : sensitive movement)
    (measured : ordered movement)
    (opposed : ∀ a, ordered a → ¬ disordered a) :
    ∃ a, sensitive a ∧ ¬ disordered a := Aquinas.MoralVirtuePassion.ordered_sensitive_movement_remains_a_passion sensitive ordered disordered movement passion measured opposed

/-- II-II.123.10, ad 1. Aquinas restricts his account of cooperation to a passion ordered by reason. A case of anger under rational measure refutes the premise that anger as such must mean disorder. -/
theorem the_difference_between_moderate_anger_and_disorder_limits_the_objection_from_loss_of_control
    {A : Type}
    (angerPresent measuredByReason angerAsDisorder : A → Prop)
    (response : A)
    (passion : angerPresent response)
    (measure : measuredByReason response)
    (disorder : ∀ a, angerAsDisorder a → ¬ measuredByReason a) :
    ∃ a, angerPresent a ∧ ¬ angerAsDisorder a := Aquinas.CourageAndReason.reasoned_moderation_and_the_presence_of_anger_are_compatible angerPresent measuredByReason angerAsDisorder response passion measure disorder

/-- II-II.123.10, ad 2. Aquinas compares the role of sensitive appetite in a reason-governed act to the role of a tool in a craft. The comparison provides a counterexample to the universal claim that an instrument must be as perfect as its principal. -/
theorem an_instrument_can_be_less_perfect_than_its_principal_without_supplanting_it_as_director
    {P : Type}
    (instrumentsFor lessPerfectThan : P → P → Prop)
    (tool artisan : P)
    (instrument : instrumentsFor tool artisan)
    (inequality : lessPerfectThan tool artisan) :
    ¬ (∀ i p, instrumentsFor i p → ¬ lessPerfectThan i p) := fun h => h tool artisan instrument inequality

/-- II-II.123.10, ad 3. Aquinas distinguishes endurance from initiative and relates passions to their own objects. The incidental contribution a desire for pleasure may make to initiative does not alter what it directly seeks. The proof isolates this logical distinction. -/
theorem the_object_of_a_passion_distinguishes_direct_cooperation_from_an_incidental_effect
    {P G : Type}
    (directlySeeks indirectlyHelps : P → G → Prop)
    (desire : P)
    (pleasure initiative : G)
    (object : directlySeeks desire pleasure)
    (incidental : indirectlyHelps desire initiative)
    (difference : ¬ directlySeeks desire initiative) :
    directlySeeks desire pleasure ∧ ¬ (∀ p e, indirectlyHelps p e → directlySeeks p e) := ⟨object,fun h => difference (h desire initiative incidental)⟩

/-- II-II.123.11, arg. 1. The objector notes that daring and anger are not counted as principal passions, then uses their association with fortitude to dispute its cardinality. This needs a premise connecting any associated passion to the rank of a virtue. -/
theorem the_objection_from_nonprincipal_passions_requires_cardinal_virtues_to_take_only_principal_passions_as_associates
    {V P : Type}
    (associated : V → P → Prop)
    (cardinal : V → Prop)
    (principalPassion : P → Prop)
    (courage : V)
    (daring : P)
    (connection : associated courage daring)
    (secondary : ¬ principalPassion daring)
    (ruleOfRank : ∀ v p, cardinal v → associated v p → principalPassion p) :
    ¬ cardinal courage := fun h => secondary (ruleOfRank courage daring h connection)

/-- II-II.123.11, arg. 2. The objection reads Cicero’s account of hardships borne by courage as identifying what courage aims at. The conclusion follows from this additional identification of adverse matter with the final object. -/
theorem a_virtue_appears_directed_away_from_good_if_its_contrary_and_its_end_are_mistaken_for_the_same_object
    {V : Type}
    (bearsAdversity aimedAtGood cardinal : V → Prop)
    (courage : V)
    (hardship : bearsAdversity courage)
    (confusion : ∀ v, bearsAdversity v → ¬ aimedAtGood v)
    (ruleOfVirtue : ∀ v, cardinal v → aimedAtGood v) :
    ¬ cardinal courage := fun h => confusion courage hardship (ruleOfVirtue courage h)

/-- II-II.123.11, arg. 3. The objection compares the hinge metaphor with the relative rarity of immediate mortal danger. It relies on frequent occurrence of the specific extreme circumstance as a condition for the rank of the habit. -/
theorem the_rarity_of_the_extreme_trial_excludes_cardinality_only_if_cardinality_is_measured_by_frequency
    {V : Type}
    (cardinal hasFrequentExtremeMatter : V → Prop)
    (courage : V)
    (rare : ¬ hasFrequentExtremeMatter courage)
    (ruleOfFrequency : ∀ v, cardinal v → hasFrequentExtremeMatter v) :
    ¬ cardinal courage := fun h => rare (ruleOfFrequency courage h)

/-- II-II.123.11, s. c.. The contrary attributes the cardinal enumeration to Gregory, Ambrose and Augustine. The answer draws on the earlier definition of a cardinal virtue as embodying a general condition in an especially demanding matter. -/
theorem fortitude_exemplifies_the_common_condition_of_firmness_in_its_gravest_case
    {V : Type}
    (holdsFirmInGravest exemplifiesCondition cardinal : V → Prop)
    (courage : V)
    (hardship : holdsFirmInGravest courage)
    (excellence : ∀ v, holdsFirmInGravest v → exemplifiesCondition v)
    (rank : ∀ v, exemplifiesCondition v → cardinal v) :
    cardinal courage := Aquinas.CourageAndReason.fortitude_is_cardinal_through_a_characteristic_perfection_of_firmness holdsFirmInGravest exemplifiesCondition cardinal courage hardship excellence rank

/-- II-II.123.11, ad 1. Fear, the passion restrained by endurance, is principal in the classification of the passions. -/
theorem the_principal_act_of_endurance_checks_fear_which_belongs_to_the_four_principal_passions :
    ∃ v t, Aquinas.MoralPassionOrder.principal v t = .fear :=
  (Aquinas.MoralPassionOrder.principal_four .fear).mpr (Or.inr (Or.inr (Or.inr rfl)))

/-- II-II.123.11, ad 2. The reply treats bodily evil as what is resisted and the rational good as the end preserved. In an instance with different objects, the fact that something is opposed gives no reason to count it as the end chosen. -/
theorem the_adversity_opposed_and_the_good_preserved_have_distinct_roles_in_the_act_of_courage
    {A G : Type}
    (opposes aimsAt : A → G → Prop)
    (act : A)
    (adversity reasonedGood : G)
    (contrary : opposes act adversity)
    (purpose : aimsAt act reasonedGood)
    (evilNotEnd : ¬ aimsAt act adversity) :
    opposes act adversity ∧ aimsAt act reasonedGood ∧ adversity ≠ reasonedGood := ⟨contrary,purpose,fun h => evilNotEnd (h ▸ purpose)⟩

/-- II-II.123.11, ad 3. Aquinas distinguishes situations in which commitment to justice could bring opposition from occasions of actual extreme danger. If every immediate danger is an occasion and there is an occasion without it, the two classes are properly nested. -/
theorem occasions_of_possible_adversity_can_be_more_frequent_than_immediate_extreme_dangers
    {A : Type}
    (occasion imminent : A → Prop)
    (civicAct : A)
    (inclusion : ∀ a, imminent a → occasion a)
    (exposure : occasion civicAct)
    (peaceful : ¬ imminent civicAct) :
    (∀ a, imminent a → occasion a) ∧ ¬ (∀ a, occasion a → imminent a) := ⟨inclusion,fun h => peaceful (h civicAct exposure)⟩

/-- II-II.123.12, arg. 1. The objector invokes Ambrose’s language of excellence. The reply explains it by breadth across civil and public affairs. To infer an unqualified ranking requires treating that particular comparison as decisive. -/
theorem ambroses_superiority_claim_requires_identifying_breadth_of_application_with_unqualified_rank
    {V : Type}
    (widerUse outranks : V → V → Prop)
    (courage other : V)
    (breadth : widerUse courage other)
    (transfer : ∀ v w, widerUse v w → outranks v w) :
    outranks courage other := transfer courage other breadth

/-- II-II.123.12, arg. 2. The objection infers superiority from the gravity of fortitude’s matter. That comparison follows from a ranking by difficulty, which Aquinas distinguishes from ranking by the character of the good. -/
theorem the_greatest_difficulty_selects_the_greatest_virtue_only_under_a_difficulty_based_ranking
    {V : Type}
    (harderMatter greaterVirtue : V → V → Prop)
    (courage other : V)
    (difficulty : harderMatter courage other)
    (criterion : ∀ v w, harderMatter v w → greaterVirtue v w) :
    greaterVirtue courage other := criterion courage other difficulty

/-- II-II.123.12, arg. 3. The objector compares the person and external possessions, then ranks virtues by what is involved in the act. The proof records the bridge needed for this argument without identifying the immediate matter with the end. -/
theorem the_higher_dignity_of_the_person_transfers_to_a_ranking_of_virtues_only_with_a_premise_about_their_matter
    {V G : Type}
    (concerns : V → G → Prop)
    (worthier : G → G → Prop)
    (outranks : V → V → Prop)
    (courage justice : V)
    (person possessions : G)
    (matter : concerns courage person ∧ concerns justice possessions)
    (dignity : worthier person possessions)
    (rank : ∀ v w g h, concerns v g → concerns w h → worthier g h → outranks v w) :
    outranks courage justice := rank courage justice person possessions matter.1 matter.2 dignity

/-- II-II.123.12, s. c. 1. The first contrary cites Cicero on the preeminence of justice. Aquinas explains that justice establishes the rational order in acts while fortitude preserves it against impediments. The proof uses that difference in causal role. -/
theorem ciceros_precedence_of_justice_is_supported_by_the_difference_between_constituting_order_and_preserving_it
    {V : Type}
    (producesOrder preservesOrder : V → Prop)
    (prior : V → V → Prop)
    (justice fortitude : V)
    (productive : producesOrder justice)
    (protective : preservesOrder fortitude)
    (order : ∀ v w, producesOrder v → preservesOrder w → prior v w) :
    prior justice fortitude := Aquinas.CourageAndReason.producing_the_good_of_order_and_preserving_it_have_different_priority producesOrder preservesOrder prior justice fortitude productive protective order

/-- II-II.123.12, s. c. 2. The second contrary cites Aristotle’s Rhetoric and takes liberality to be more useful to other persons. Its conclusion depends on that comparison being made under the same measure of benefit as the ranking premise. -/
theorem the_case_for_the_precedence_of_liberality_depends_on_the_measure_of_its_benefit_to_others
    {V : Type}
    (moreUseful greater : V → V → Prop)
    (liberality fortitude : V)
    (assessment : moreUseful liberality fortitude)
    (criterion : ∀ a b, moreUseful a b → greater a b) :
    greater liberality fortitude := criterion liberality fortitude assessment

/-- II-II.123.12, ad 1. Aquinas confines Ambrose’s ranking to a certain general usefulness. A common excellence can have instances in two fields; that establishes a breadth of application, leaving the causal comparison with justice undisturbed. -/
theorem benefit_in_both_civic_and_public_affairs_establishes_a_breadth_of_application_of_fortitude
    {A : Type}
    (civic publicAffair courageous : A → Prop)
    (first second : A)
    (domestic : civic first ∧ courageous first)
    (publicCase : publicAffair second ∧ courageous second) :
    (∃ a, civic a ∧ courageous a) ∧ (∃ a, publicAffair a ∧ courageous a) := ⟨⟨first,domestic⟩,⟨second,publicCase⟩⟩

/-- II-II.123.12, ad 2. Aquinas measures virtue primarily by the good and secondarily by the difficult. The model lets two virtues differ in opposite directions on these two comparisons, showing that the order by difficulty does not determine the order by good. -/
theorem different_rankings_by_good_and_by_difficulty_make_difficulty_alone_insufficient_to_order_the_virtues
    {V : Type}
    (harder better : V → V → Prop)
    (courage justice : V)
    (difficulty : harder courage justice)
    (good : better justice courage)
    (asymmetry : ∀ v w, better v w → ¬ better w v) :
    ¬ (∀ v w, harder v w → better v w) := fun h => asymmetry justice courage good (h courage justice difficulty)

/-- II-II.123.12, ad 3. Aquinas refers to Ambrose’s warning about strength apart from justice. Bare capacity to withstand difficulty gives no normative warrant for what a person pursues. On the premises that praise requires a just good and that a given end lacks it, the conclusion follows even where strength is present. -/
theorem steadfastness_at_the_service_of_injustice_lacks_the_ground_on_which_fortitude_is_praised
    {A : Type}
    (steadfast preservesJustGood praiseworthy : A → Prop)
    (act : A)
    (firmness : steadfast act)
    (injustice : ¬ preservesJustGood act)
    (ground : ∀ a, praiseworthy a → preservesJustGood a) :
    steadfast act ∧ ¬ praiseworthy act := ⟨firmness,fun h => injustice (ground act h)⟩

/-- II-II.123.12, ad 4. The local Latin says that the fourth argument is conceded. Counting the first three objections identifies the fourth as Cicero’s argument for justice. The proof supplies the preceding result that supports the conceded ordering. -/
theorem the_reply_accepting_the_fourth_argument_refers_to_the_first_contrary_on_justice
    {V : Type}
    (producesOrder preservesOrder : V → Prop)
    (prior : V → V → Prop)
    (justice fortitude : V)
    (productive : producesOrder justice)
    (protective : preservesOrder fortitude)
    (order : ∀ v w, producesOrder v → preservesOrder w → prior v w) :
    prior justice fortitude := ciceros_precedence_of_justice_is_supported_by_the_difference_between_constituting_order_and_preserving_it producesOrder preservesOrder prior justice fortitude productive protective order

/-- II-II.123.12, ad 5. Aquinas distinguishes giving particular benefits from preserving the general order of justice on which civic life depends. A virtue can excel by the first comparison while another excels by the second. This is his answer to Aristotle’s criterion of usefulness. -/
theorem particular_benefits_of_liberality_and_the_general_order_preserved_by_fortitude_allow_different_comparisons_of_use
    {V : Type}
    (givesMoreParticularBenefits moreUsefulToOrder : V → V → Prop)
    (liberality fortitude : V)
    (particular : givesMoreParticularBenefits liberality fortitude)
    (general : moreUsefulToOrder fortitude liberality)
    (asymmetric : ∀ a b, moreUsefulToOrder a b → ¬ moreUsefulToOrder b a) :
    givesMoreParticularBenefits liberality fortitude ∧ ¬ moreUsefulToOrder liberality fortitude := ⟨particular,asymmetric fortitude liberality general⟩

end Aquinas.AngerAsPassionAndTheRankOfFortitudeAmongTheCardinalVirtuesDisputed
