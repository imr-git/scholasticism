import Scholasticism.Aquinas.MoralCapitalVices
import Scholasticism.Aquinas.PerfectConsentTheDifficultyOfDetectionAndTwoOrdersOfGravityDisputed

namespace Aquinas.FirstInAversionLastInReturnAndGregorysQueenOfVicesDisputed

/-- II-II.162.7, arg. 1. The objection invokes Augustine’s wrong act without pride and treats the first as retained in everything subsequent. Under the latter assumption a counterexample disproves the proposed universal priority. -/
theorem an_occasion_without_pride_defeats_priority_if_priority_means_presence_in_every_later_fault
    {A : Type}
    (fault hasPride : A → Prop)
    (firstOnEveryOccasion : Prop)
    (lapse : A)
    (wrong : fault lapse)
    (weakness : ¬ hasPride lapse)
    (necessary : firstOnEveryOccasion → ∀ a, fault a → hasPride a) :
    ¬ firstOnEveryOccasion := fun h => weakness (necessary h lapse wrong)

/-- II-II.162.7, arg. 2. Sirach names departure from God as a beginning of pride. The objection assumes that the beginning is another act before the pride it begins. A first component can instead belong to that very fault. -/
theorem calling_apostasy_the_beginning_of_pride_implies_an_earlier_distinct_offense_only_if_the_beginning_is_external
    {A : Type}
    (begins externalTo : A → A → Prop)
    (departure pride : A)
    (text : begins departure pride)
    (component : ¬ externalTo departure pride) :
    ¬ (∀ a b, begins a b → externalTo a b) := fun h => component (h departure pride text)

/-- II-II.162.7, arg. 3. The objector would map the sequence of virtues to that of their opposed faults. The conclusion needs that order-preserving premise. Aquinas answers with the opposition between generation and corruption. -/
theorem faiths_priority_among_virtues_transfers_to_its_opposite_only_if_generation_and_corruption_follow_one_order
    {V : Type}
    (firstVirtue firstFault : V → Prop)
    (opposite : V → V)
    (faith : V)
    (foundation : firstVirtue faith) :
    (∀ v, firstVirtue v → firstFault (opposite v)) → firstFault (opposite faith) := fun h => h faith foundation

/-- II-II.162.7, arg. 4. The objector cites Second Timothy 3 on going from bad to worse and starts with a lighter fault. The earlier article distinguishes priority in the form of aversion from being the first event in the person’s history. -/
theorem a_history_of_worsening_excludes_firstness_only_when_the_principle_is_taken_as_chronologically_first
    {A : Type}
    (firstByForm firstInTime : A → Prop)
    (pride : A)
    (principle : firstByForm pride)
    (history : ¬ firstInTime pride) :
    ¬ (∀ a, firstByForm a → firstInTime a) := Aquinas.PrideAndItsCausality.priority_in_the_order_of_aversion_is_distinct_from_priority_in_time firstByForm firstInTime pride principle history

/-- II-II.162.7, arg. 5. The Aristotelian example concerns feigned courage and boldness. Pride can seek an appearance of courage in one case and seek excellence by another object in a second case. -/
theorem imitating_courage_in_a_display_of_pride_does_not_make_that_display_identical_to_every_act_of_pride
    {A : Type}
    (proud mimicsCourage : A → Prop)
    (display other : A)
    (imitation : proud display ∧ mimicsCourage display)
    (otherAim : proud other ∧ ¬ mimicsCourage other) :
    (∃ a, proud a ∧ mimicsCourage a) ∧ ¬ (∀ a, proud a → mimicsCourage a) := ⟨⟨display,imitation⟩,fun h => otherAim.2 (h other otherAim.1)⟩

/-- II-II.162.7, s. c.. The contrary cites the Latin of Sirach 10. The earlier disputed starting point in I–II distinguished pride’s end in intention from acquisitiveness as a root in execution. The present article adds priority under aversion. -/
theorem sirachs_beginning_of_sin_remains_compatible_with_a_different_root_in_execution
    {V : Type}
    (sought facilitates firstIntention rootExecution : V → Prop)
    (pride avarice : V)
    (endWanted : sought pride)
    (meansProvided : facilitates avarice)
    (intention : ∀ v, sought v → firstIntention v)
    (execution : ∀ v, facilitates v → rootExecution v) :
    firstIntention pride ∧ rootExecution avarice := Aquinas.MoralCapitalVices.the_root_in_execution_differs_from_the_beginning_in_intention sought facilitates firstIntention rootExecution pride avarice endWanted meansProvided intention execution

theorem a_kind_by_kind_possible_origin_preserves_occasions_in_which_the_fault_did_not_arise_from_pride :
    ∃ prideIn : Bool → Bool → Prop,
      (∀ kind, ∃ occasion, prideIn kind occasion) ∧ ¬ (∀ kind occasion, prideIn kind occasion) :=
  Aquinas.PrideAndItsCausality.possible_pride_in_every_kind_does_not_make_every_instance_proud

/-- II-II.162.7, ad 2. The reply explicitly identifies departure from divine subjection as the first part of pride. The consequent refusal of a due human subjection is explained through the former. Having a first part does not imply a separate whole fault before pride. -/
theorem a_first_constituent_under_the_description_of_aversion_can_belong_to_pride_itself
    {P V : Type}
    (firstPart : P → V → Prop)
    (belongs : P → V → Prop)
    (rejection : P)
    (pride : V)
    (beginning : firstPart rejection pride)
    (inclusion : ∀ p v, firstPart p v → belongs p v) :
    ∃ p, firstPart p pride ∧ belongs p pride := ⟨rejection,beginning,inclusion rejection pride beginning⟩

theorem the_first_element_in_an_order_of_formation_can_be_the_last_element_in_its_reverse {Stage : Type} (faith : Stage) (remaining : List Stage) :
    (faith :: remaining).reverse = remaining.reverse ++ [faith] := by simp

/-- II-II.162.7, ad 4. Aquinas allows lesser faults before pride in time and assigns pride priority by causing later gravity. The reply’s gloss about return concerns removal of a cause and is compatible with that temporal qualification. -/
theorem a_fault_from_weakness_can_precede_the_pride_that_aggravates_a_later_fault
    {A : Type}
    (earlier aggravates : A → A → Prop)
    (weakness pride later : A)
    (sequence : earlier weakness pride)
    (influence : aggravates pride later)
    (noReturn : ∀ a b, earlier a b → ¬ earlier b a) :
    aggravates pride later ∧ ¬ earlier pride weakness := ⟨influence,noReturn weakness pride sequence⟩

/-- II-II.162.7, ad 5. The reply explains feigned boldness by the end of gaining esteem. The outward object imitated and the agent’s end distinguish two explanatory orders. The order of imitation therefore cannot by itself decide priority as a motive. -/
theorem the_appearance_of_courage_can_serve_a_prior_purpose_of_gaining_esteem
    {A G : Type}
    (imitates aimsAt : A → G → Prop)
    (display : A)
    (courage esteem : G)
    (appearance : imitates display courage)
    (purpose : aimsAt display esteem)
    (difference : courage ≠ esteem) :
    ∃ a g h, imitates a g ∧ aimsAt a h ∧ g ≠ h := ⟨display,courage,esteem,appearance,purpose,difference⟩

/-- II-II.162.8, arg. 1. Aquinas reports the lists invoked by the objector and interprets the inclusion through pride’s particular object. The same vice can have a special heading under that policy and a wider role under Gregory’s policy. -/
theorem isidore_and_cassian_may_include_pride_among_coordinate_heads_when_it_is_considered_as_a_special_fault
    {V : Type}
    (cassian gregory : V → Prop)
    (pride : V)
    (inList : cassian pride)
    (excluded : ¬ gregory pride) :
    ¬ (∀ v, cassian v ↔ gregory v) := fun h => excluded ((h pride).mp inList)

/-- II-II.162.8, arg. 2. The objection would identify pride and vainglory by pursuit of excellence. Vainglory as a particular capital vice can direct boasting and disobedience through a shared end of recognition, as the earlier question showed. -/
theorem seeking_excellence_and_seeking_the_manifestation_of_excellence_requires_two_descriptions_of_the_goal
    {A : Type}
    (seeksRenown servesVainglory : A → Prop)
    (boast disobedience : A)
    (display : seeksRenown boast)
    (refusal : seeksRenown disobedience)
    (endRule : ∀ a, seeksRenown a → servesVainglory a) :
    servesVainglory boast ∧ servesVainglory disobedience := Aquinas.VaingloryAndManifestation.manifested_excellence_can_become_an_end_organizing_many_other_faults seeksRenown servesVainglory boast disobedience display refusal endRule

/-- II-II.162.8, arg. 3. Augustine describes envy as pride’s offspring. The objector’s inference needs a closure rule about all causes of listed vices. The fact of generation alone supplies one premise of that inference. -/
theorem envys_capital_status_transfers_to_its_cause_only_if_every_cause_of_a_capital_vice_is_also_listed
    {V : Type}
    (causes : V → V → Prop)
    (listed : V → Prop)
    (pride envy : V)
    (generation : causes pride envy)
    (enumeration : listed envy) :
    (∀ a b, causes a b → listed b → listed a) → listed pride := fun closure => closure pride envy generation enumeration

/-- II-II.162.8, s. c.. Gregory places pride over the seven. The earlier model supplies a generally influential vice outside the list of subordinate heads. Its omission from the seven does not deny its causal role. -/
theorem gregorys_exclusion_from_the_subordinate_list_agrees_with_his_assignment_of_universal_influence
    {V : Type}
    (generallyInfluential listed : V → Prop)
    (pride : V)
    (scope : generallyInfluential pride)
    (catalogue : ¬ listed pride) :
    ∃ v, generallyInfluential v ∧ ¬ listed v := Aquinas.PrideAndItsCausality.a_common_influence_can_be_classified_outside_the_list_of_particular_capital_vices generallyInfluential listed pride scope catalogue

/-- II-II.162.8, ad 2. The reply makes pride a possible cause of vainglory while distinguishing the objects sought. An aspiration to excel that seeks no audience shows why the two attitudes need not coincide. -/
theorem a_person_can_seek_private_preeminence_without_seeking_its_public_manifestation
    {A : Type}
    (seeksExcellence seeksRecognition : A → Prop)
    (privateAspiration : A)
    (motive : seeksExcellence privateAspiration)
    (secrecy : ¬ seeksRecognition privateAspiration) :
    ¬ (∀ a, seeksExcellence a → seeksRecognition a) := fun h => secrecy (h privateAspiration motive)

/-- II-II.162.8, ad 3. Aquinas distinguishes producing envy from occupying the same rank as envy. Under Gregory’s ordering, taking a single generating pair outside and inside the list refutes closure of that list under the taking of causes. -/
theorem a_cause_of_a_subordinate_head_can_stand_above_its_position_in_the_hierarchy
    {V : Type}
    (generates : V → V → Prop)
    (listed : V → Prop)
    (pride envy : V)
    (offspring : generates pride envy)
    (capital : listed envy)
    (higher : ¬ listed pride) :
    ¬ (∀ a b, generates a b → listed b → listed a) := fun h => higher (h pride envy offspring capital)

end Aquinas.FirstInAversionLastInReturnAndGregorysQueenOfVicesDisputed
