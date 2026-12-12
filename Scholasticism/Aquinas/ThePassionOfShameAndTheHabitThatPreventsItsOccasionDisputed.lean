import Scholasticism.Aquinas.MoralVirtuePassion
import Scholasticism.Aquinas.VoluntarinessOfParticularChoicesAndTheDistinctionFromPublicReproachDisputed

namespace Aquinas.ThePassionOfShameAndTheHabitThatPreventsItsOccasionDisputed

/-- II-II.144.1, arg. 1. The objection infers a virtue from the intermediate given by reason in Ethics 2. This reverses a necessary condition in Aristotle’s definition. An intermediate movement lacking an abiding habit refutes the reversal. -/
theorem the_rational_intermediate_entails_a_virtue_only_if_that_clause_of_the_definition_is_sufficient
    {A : Type}
    (mean abiding virtue : A → Prop)
    (movement : A)
    (measure : mean movement)
    (event : ¬ abiding movement)
    (definition : ∀ a, virtue a → abiding a) :
    ¬ (∀ a, mean a → virtue a) := fun h => event (definition movement (h movement measure))

/-- II-II.144.1, arg. 2. The objection examines prudence, justice, fortitude and temperance by their subjects and objects. Its elimination works only if connection to those virtues is exhausted by the relations it excludes. -/
theorem excluding_every_connection_to_an_existing_virtue_would_turn_the_praiseworthiness_of_shame_into_an_argument_for_an_independent_virtue
    {A : Type}
    (praised virtue connected : A → Prop)
    (shame : A)
    (praise : praised shame)
    (division : ∀ a, praised a → virtue a ∨ connected a)
    (exclusion : ¬ connected shame) :
    virtue shame := (division shame praise).resolve_right exclusion

/-- II-II.144.1, arg. 3. The objection joins Ambrose’s praise of shame to Cicero’s treatment of virtue and moral beauty. The inference would follow if supporting moral beauty entailed possessing it perfectly in oneself. -/
theorem ambroses_description_of_shame_as_cherishing_moral_beauty_requires_a_further_step_to_identify_it_as_a_virtue
    {A : Type}
    (supportsBeauty possessesBeauty virtue : A → Prop)
    (shame : A)
    (ambrose : supportsBeauty shame)
    (transition : ∀ a, supportsBeauty a → possessesBeauty a)
    (cicero : ∀ a, possessesBeauty a → virtue a) :
    virtue shame := cicero shame (transition shame ambrose)

/-- II-II.144.1, arg. 4. The objector cites shamelessness and excessive bashfulness. A vice’s having a virtuous contrary does not establish that any quality it directly impedes must itself be that contrary. Uniqueness would support that identification. -/
theorem opposition_to_a_vice_establishes_virtue_only_if_the_specific_opposite_is_the_virtue_to_which_that_vice_is_contrary
    {A : Type}
    (opposed : A → A → Prop)
    (virtue : A → Prop)
    (vice shame : A)
    (directOpposite : opposed vice shame)
    (principle : ∃ v, opposed vice v ∧ virtue v)
    (uniqueness : ∀ x y, opposed vice x → opposed vice y → x = y) :
    virtue shame := by
  obtain ⟨v, hv, good⟩ := principle
  exact uniqueness v shame hv directOpposite ▸ good

/-- II-II.144.1, arg. 5. The objection appeals to habituation in Ethics 2. The earlier account gives a stable habit in a recipient who is repeatedly moved and disposed in the relevant way, leaving the object of the acquired habit to be specified. -/
theorem the_acquisition_of_a_habit_by_repetition_does_not_identify_the_habit_with_the_passion_preceding_it
    {A : Type}
    (moved repeated disposed acquiredDisposition : A → Prop)
    (appetite : A)
    (movement : moved appetite)
    (recurrence : repeated appetite)
    (prepares : ∀ a, moved a → repeated a → disposed a)
    (stabilizes : ∀ a, disposed a → repeated a → acquiredDisposition a) :
    acquiredDisposition appetite := Aquinas.MoralHabitCauses.repeated_acts_dispose_the_recipient moved repeated disposed acquiredDisposition appetite movement recurrence prepares stabilizes

/-- II-II.144.1, s. c.. The contrary cites Ethics 2 and 4. The body’s distinction explains how praise can accompany a condition that still presupposes the possibility of falling into a disgraceful act one finds hard to avoid. -/
theorem the_aristotelian_denial_of_strict_virtue_is_compatible_with_praising_shame_under_conditions_of_moral_development
    {A : Type}
    (praised unsettled perfectedVirtue : A → Prop)
    (shame : A)
    (praise : praised shame)
    (difficulty : unsettled shame)
    (perfection : ∀ a, perfectedVirtue a → ¬ unsettled a) :
    ∃ a, praised a ∧ ¬ perfectedVirtue a := Aquinas.ShameAndReproach.a_praiseworthy_fear_need_not_be_a_perfected_virtue praised unsettled perfectedVirtue shame praise difficulty perfection

/-- II-II.144.1, ad 1. Aquinas restores the requirement of an elective habit to the definition. Shame names a movement aroused by the apprehended disgrace. The argument applies the previous distinction between the event and the abiding principle of deliberate choice. -/
theorem the_earlier_distinction_between_an_episodic_passion_and_an_abiding_habit_excludes_this_fear_from_virtue_strictly_so_called
    {A : Type}
    (passion episode abiding electiveVirtue : A → Prop)
    (shame : A)
    (movement : passion shame)
    (nature : ∀ a, passion a → episode a)
    (habit : ∀ a, electiveVirtue a → abiding a)
    (contrast : ∀ a, episode a → ¬ abiding a) :
    ¬ electiveVirtue shame := Aquinas.MoralVirtuePassion.passion_as_movement_differs_from_the_habit passion episode abiding electiveVirtue shame movement nature habit contrast

/-- II-II.144.1, ad 2. The reply distinguishes passion in species from what incites it. The previous reproach argument supplies a motive of shame in intemperance. It can belong to other virtues insofar as their opposites also give occasion for reproach. -/
theorem the_motive_of_avoiding_reproach_explains_why_shame_relates_especially_to_temperance_despite_being_a_fear
    {A : Type}
    (obscuresMeasure lacksBeauty reproachable motiveOfShame : A → Prop)
    (intemperance : A)
    (excess : obscuresMeasure intemperance)
    (beauty : ∀ a, obscuresMeasure a → lacksBeauty a)
    (judgment : ∀ a, lacksBeauty a → reproachable a)
    (motive : ∀ a, reproachable a → motiveOfShame a) :
    motiveOfShame intemperance := motive intemperance (Aquinas.FailuresOfTemperance.the_loss_of_rational_measure_explains_a_ground_of_reproach obscuresMeasure lacksBeauty reproachable intemperance excess beauty judgment)

/-- II-II.144.1, ad 3. The reply gives Ambrose’s word cherishes a privative sense. A disposition can help remove an impediment while still falling short of the perfection that would identify it as a virtue. -/
theorem removing_obstacles_to_moral_beauty_affords_support_without_itself_establishing_perfect_beauty
    {A : Type}
    (removesObstacle supportsBeauty possessesPerfectBeauty : A → Prop)
    (shame : A)
    (deterrence : removesObstacle shame)
    (service : ∀ a, removesObstacle a → supportsBeauty a)
    (incomplete : ¬ possessesPerfectBeauty shame) :
    ∃ a, supportsBeauty a ∧ ¬ possessesPerfectBeauty a := ⟨shame,service shame deterrence,incomplete⟩

/-- II-II.144.1, ad 4. The reply identifies excessive love of base acts as the root of shamelessness. It distinguishes the quality directly opposed from the virtue opposed by reason of the vice’s origin. -/
theorem a_vice_can_impede_one_disposition_directly_while_its_root_opposes_the_virtue_of_temperance
    {A : Type}
    (directlyImpedes rootedIn contraryTo : A → A → Prop)
    (shamelessness shame excessiveLove temperance : A)
    (direct : directlyImpedes shamelessness shame)
    (root : rootedIn shamelessness excessiveLove)
    (contrary : contraryTo excessiveLove temperance) :
    directlyImpedes shamelessness shame ∧ (∃ r, rootedIn shamelessness r ∧ contraryTo r temperance) := ⟨direct,excessiveLove,root,contrary⟩

/-- II-II.144.1, ad 5. The reply says that repeated shame can produce a habit of avoiding the conduct. Someone can thereafter have no present occasion to be ashamed while remaining disposed to feel it if the relevant occasion arises. -/
theorem acquired_avoidance_can_reduce_the_occasions_for_felt_shame_while_preserving_the_conditional_response
    {P : Type}
    (avoidsOccasion liableNow wouldFeelOnOccasion : P → Prop)
    (formed : P)
    (acquired : avoidsOccasion formed)
    (consequence : ∀ p, avoidsOccasion p → ¬ liableNow p)
    (conditional : wouldFeelOnOccasion formed) :
    wouldFeelOnOccasion formed ∧ ¬ liableNow formed := ⟨conditional,consequence formed acquired⟩

end Aquinas.ThePassionOfShameAndTheHabitThatPreventsItsOccasionDisputed
