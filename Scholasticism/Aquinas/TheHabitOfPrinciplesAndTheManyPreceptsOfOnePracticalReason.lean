import Scholasticism.Aquinas.MoralNaturalLaw
import Scholasticism.Aquinas.IntellectualFaculty
import Scholasticism.Aquinas.CreatedNecessityNaturalAgencyAndWillingObedience

namespace Aquinas.TheHabitOfPrinciplesAndTheManyPreceptsOfOnePracticalReason

/-- I-II.94.1, arg. 1. The objector assigns the law to a trichotomy drawn from the inquiry into virtue. Elimination supplies the remaining possibility within that domain. -/
theorem eliminating_power_and_passion_leaves_habit_only_within_aristotles_threefold_classification
    {X : Type}
    (law : X)
    (power habit passion : X → Prop)
    (exhaustion : power law ∨ habit law ∨ passion law)
    (categories : ¬ power law ∧ ¬ passion law) :
    habit law := exhaustion.elim (fun p => (categories.1 p).elim) (fun rest => rest.elim id (fun p => (categories.2 p).elim))

/-- I-II.94.1, ad 1. In Ethics II the trichotomy is introduced to seek the genus of virtue, a principle of action. Aquinas offers acts, cognitive contents and natural properties of the soul as further ways of belonging to it. The proof uses a known object. -/
theorem an_object_known_in_the_soul_tests_the_extension_of_aristotles_list_of_principles_to_everything_in_the_soul
    {X : Type}
    (content : X)
    (inSoul power habit passion actPrinciple : X → Prop)
    (known : inSoul content)
    (distinction : ¬ actPrinciple content)
    (scope : ∀ x, power x ∨ habit x ∨ passion x → actPrinciple x) :
    (inSoul content ∧ ¬ (power content ∨ habit content ∨ passion content)) ∧ ¬ (∀ x, inSoul x → actPrinciple x) := ⟨⟨known,fun h => distinction (scope content h)⟩,fun all => distinction (all content known)⟩

/-- I-II.94.1, arg. 2. The objector takes the traditional term law of our mind to identify the naturally habitual synderesis with natural law itself. The inference tests the strength of that identity. -/
theorem identifying_the_law_of_the_mind_with_the_habit_that_bears_it_would_transfer_habit_to_the_precept
    {X : Type}
    (synderesis naturalLaw : X)
    (habit : X → Prop)
    (prior : habit synderesis)
    (identification : synderesis = naturalLaw) :
    habit naturalLaw := identification ▸ prior

/-- I-II.94.1, ad 2. Aquinas explicitly recalls the Prima on synderesis. The natural law’s precept is its content. Two earlier results establish the status of the habit and the numerical distinction from what it retains. -/
theorem synderesis_can_be_a_habit_of_first_practical_principles_while_its_precept_is_distinct_from_the_habit_that_holds_it
    {E : Type}
    (synderesis precept : E)
    (graspedBy : E → E)
    (naturalHabit power : E → Prop)
    (retainedBy : E → E → Prop)
    (principles : graspedBy precept = synderesis)
    (natural : naturalHabit (graspedBy precept))
    (category : ∀ h, naturalHabit h → ¬ power h)
    (held : retainedBy precept synderesis)
    (distinction : ∀ x, ¬ retainedBy x x) :
    (naturalHabit synderesis ∧ ¬ power synderesis) ∧ retainedBy precept synderesis ∧ precept ≠ synderesis := by
  have habit := Aquinas.Prima.synderesis_is_the_habit_of_practical_first_principles E synderesis precept graspedBy naturalHabit power principles natural category
  have contents := Aquinas.MoralNaturalLaw.a_precept_held_habitually_differs_from_the_habit retainedBy precept synderesis held distinction
  exact ⟨habit,held,contents⟩

/-- I-II.94.1, arg. 3. The objector observes that the natural law remains while it is not presently being thought about. This distinguishes abiding presence from continuously active thought. Calling the law itself a habit requires an additional step. -/
theorem continued_possession_during_an_interval_without_attention_excludes_identification_with_a_continuous_act_of_thought
    {T : Type}
    (interval : T)
    (present considered : T → Prop)
    (abiding : ∀ t, present t)
    (intervalWithoutThought : ¬ considered interval) :
    ¬ (∀ t, present t → considered t) := fun all => intervalWithoutThought (all interval (abiding interval))

/-- I-II.94.1, ad 3. Aquinas concedes the objector’s conclusion about habitual possession. The distinction between something retained and its disposition determines the limited scope of that concession. -/
theorem the_observation_about_inattention_establishes_habitual_retention_without_identifying_the_retained_content_with_its_disposition
    {X : Type}
    (law habit : X)
    (retainedBy : X → X → Prop)
    (considered : X → Prop)
    (abides : retainedBy law habit)
    (quiet : ¬ considered law)
    (distinction : ∀ x, ¬ retainedBy x x) :
    (retainedBy law habit ∧ ¬ considered law) ∧ law ≠ habit := ⟨⟨abides,quiet⟩,Aquinas.MoralNaturalLaw.a_precept_held_habitually_differs_from_the_habit retainedBy law habit abides distinction⟩

/-- I-II.94.1, s. c.. Augustine calls a habit that by which one acts when needed. The instance of a child with the law but presently unable to act by it pressures an unrestricted reading of that criterion. -/
theorem the_counterauthority_excludes_a_habit_if_its_presence_always_implies_an_immediately_exercisable_capacity
    {P : Type}
    (child : P)
    (hasLaw presentlyAble : P → Prop)
    (childhood : hasLaw child ∧ ¬ presentlyAble child) :
    ¬ (∀ p, hasLaw p → presentlyAble p) := fun all => childhood.2 (all child childhood.1)

/-- I-II.94.1, ad 4. The extra reply answers the counterauthority rather than a fourth opening objection. Sleep can impede exercise of knowledge. Immaturity can impede the child’s use of a principle. A common requirement on exercise connects the two cases. -/
theorem a_sleepers_knowledge_and_a_childs_possession_of_a_principle_distinguish_having_a_habit_from_current_exercise
    {P : Type}
    (sleeper child : P)
    (hasHabit impeded exercises : P → Prop)
    (sleep : hasHabit sleeper ∧ impeded sleeper)
    (youth : hasHabit child ∧ impeded child)
    (condition : ∀ p, exercises p → ¬ impeded p) :
    (hasHabit sleeper ∧ ¬ exercises sleeper) ∧ (hasHabit child ∧ ¬ exercises child) ∧ ¬ (∀ p, hasHabit p → exercises p) := by
  have s := fun h => condition sleeper h sleep.2
  have c := fun h => condition child h youth.2
  exact ⟨⟨sleep.1,s⟩,⟨youth.1,c⟩,fun all => c (all child youth.1)⟩

/-- I-II.94.2, arg. 1. The objector treats the description of law as precept as if each individual precept required a law of its own. -/
theorem distinct_precepts_would_imply_distinct_laws_if_the_map_from_precepts_to_their_law_were_injective
    {P L : Type}
    (first second : P)
    (lawOf : P → L)
    (different : first ≠ second)
    (injective : ∀ p q, lawOf p = lawOf q → p = q) :
    lawOf first ≠ lawOf second := fun h => different (injective first second h)

/-- I-II.94.2, ad 1. Aquinas grounds unity in reference of more determinate precepts to one first principle. Distinct contents and a common rule can therefore coexist. -/
theorem two_practical_precepts_can_be_distinct_while_sharing_one_law_through_their_reference_to_the_first_precept
    {P L : Type}
    (first second root : P)
    (lawOf : P → L)
    (foundedOn : P → P → Prop)
    (different : first ≠ second)
    (dependence : foundedOn first root ∧ foundedOn second root)
    (orderOfLaw : ∀ p r, foundedOn p r → lawOf p = lawOf r) :
    (first ≠ second ∧ lawOf first = lawOf second) ∧ ¬ (∀ p q, lawOf p = lawOf q → p = q) := by
  have h := (orderOfLaw first root dependence.1).trans (orderOfLaw second root dependence.2).symm
  exact ⟨⟨different,h⟩,fun all => different (all first second h)⟩

/-- I-II.94.2, arg. 2. The objection sets unity of the whole against multiplicity of the parts. Its difficulty for admitting the latter is that mere membership in an appetitive part would suffice for a precept. -/
theorem counting_every_inclination_of_a_part_as_an_immediate_natural_precept_would_admit_an_unregulated_appetite
    {I : Type}
    (desire : I)
    (belongsToPart regulated suppliesPrecept : I → Prop)
    (appetite : belongsToPart desire ∧ ¬ regulated desire)
    (automatic : ∀ i, belongsToPart i → suppliesPrecept i) :
    ∃ i, suppliesPrecept i ∧ ¬ regulated i := ⟨desire,automatic desire appetite.1,appetite.2⟩

/-- I-II.94.2, ad 2. Aquinas includes the irascible and concupiscible inclinations insofar as reason regulates them. A regulated inclination can thus have the common root while an unregulated impulse fails the same qualification. -/
theorem the_appetites_enter_the_account_of_natural_precepts_through_rational_regulation_which_filters_their_diverse_objects
    {I : Type}
    (ordered unruled : I)
    (appetite regulated admitted sharesRoot : I → Prop)
    (cases : appetite ordered ∧ regulated ordered ∧ appetite unruled ∧ ¬ regulated unruled)
    (criterion : ∀ i, admitted i ↔ appetite i ∧ regulated i)
    (origin : ∀ i, admitted i → sharesRoot i) :
    (admitted ordered ∧ sharesRoot ordered) ∧ ¬ admitted unruled ∧ ¬ (∀ i, appetite i → admitted i) := by
  have a := (criterion ordered).2 ⟨cases.1,cases.2.1⟩
  have n := fun h => cases.2.2.2 ((criterion unruled).1 h).2
  exact ⟨⟨a,origin ordered a⟩,n,fun all => n (all unruled cases.2.2.1)⟩

/-- I-II.94.2, arg. 3. The objection infers numerical unity of the precept from the unity of human reason. This requires a uniqueness condition on the contents furnished by one rational principle. -/
theorem a_single_rational_power_yields_one_precept_only_if_a_power_cannot_direct_more_than_one_content
    {P R : Type}
    (first second : P)
    (reason : R)
    (directedBy : P → R → Prop)
    (source : directedBy first reason ∧ directedBy second reason)
    (limit : ∀ p q r, directedBy p r → directedBy q r → p = q) :
    first = second := limit first second reason source.1 source.2

/-- I-II.94.2, ad 3. The reply specifies the scope of an ordering power by regulability of its objects. Two distinct regulable objects therefore suffice to disprove the proposed uniqueness constraint. -/
theorem one_reason_can_direct_more_than_one_human_matter_by_extending_to_each_matter_that_can_be_rationally_regulated
    {P R : Type}
    (first second : P)
    (reason : R)
    (regulable : P → Prop)
    (directedBy : P → R → Prop)
    (distinct : first ≠ second)
    (matters : regulable first ∧ regulable second)
    (scope : ∀ p, regulable p → directedBy p reason) :
    (directedBy first reason ∧ directedBy second reason) ∧ ¬ (∀ p q, directedBy p reason → directedBy q reason → p = q) := by
  have f := scope first matters.1
  have s := scope second matters.2
  exact ⟨⟨f,s⟩,fun all => distinct (all first second f s)⟩

/-- I-II.94.2, s. c.. The counterauthority transfers the pattern of distinct indemonstrable principles in demonstration to the plurality of precepts in action. A distinction-preserving correspondence expresses the premise required by this local analogy. -/
theorem the_plurality_of_speculative_first_principles_supports_practical_plurality_through_the_stated_analogy
    {S P : Type}
    (first second : S)
    (practicalCounterpart : S → P)
    (anAxiom : S → Prop)
    (precept : P → Prop)
    (distinct : first ≠ second)
    (principles : anAxiom first ∧ anAxiom second)
    (analogy : ∀ s, anAxiom s → precept (practicalCounterpart s))
    (preserves : practicalCounterpart first = practicalCounterpart second → first = second) :
    ∃ p q, precept p ∧ precept q ∧ p ≠ q := ⟨practicalCounterpart first,practicalCounterpart second,analogy first principles.1,analogy second principles.2,fun e => distinct (preserves e)⟩

/-- I-II.94.3, arg. 1. Aquinas’s objector refers to temperance as apparently directed to private welfare. The exclusion of any common end supplies the premise needed to place it outside law. -/
theorem a_temperate_act_ordered_to_a_private_good_would_escape_law_if_a_private_good_excluded_every_common_good
    {A : Type}
    (deed : A)
    (virtuous privatelyGood commonEnd legal : A → Prop)
    (temperance : virtuous deed ∧ privatelyGood deed)
    (exclusive : ∀ a, privatelyGood a → ¬ commonEnd a)
    (definitionOfLaw : ∀ a, legal a → commonEnd a) :
    ¬ (∀ a, virtuous a → legal a) := fun all => exclusive deed temperance.2 (definitionOfLaw deed (all deed temperance.1))

/-- I-II.94.3, ad 1. Aquinas observes that food, drink and sexual relations concern a common good of nature. The distinction between natural and civic common goods gives a counterexample to identifying private benefit with the absence of any common end. -/
theorem the_natural_appetites_governed_by_temperance_can_concern_both_an_individual_good_and_a_good_common_to_nature
    {A : Type}
    (deed : A)
    (privateBenefit preservesLife commonNaturalGood : A → Prop)
    (temperance : privateBenefit deed ∧ preservesLife deed)
    (endOfPreservation : ∀ a, preservesLife a → commonNaturalGood a) :
    (privateBenefit deed ∧ commonNaturalGood deed) ∧ ¬ (∀ a, privateBenefit a → ¬ commonNaturalGood a) := by
  have h := endOfPreservation deed temperance.2
  exact ⟨⟨temperance.1,h⟩,fun all => all deed temperance.1 h⟩

/-- I-II.94.3, arg. 2. The objection assumes that opposition to a virtuous act prescribed by nature suffices for the special designation. A fault outside that special class tests that assumption. -/
theorem identifying_every_violation_of_natural_reason_with_the_special_class_called_against_nature_would_collapse_a_distinction_in_usage
    {A : Type}
    (fault : A)
    (opposesVirtue technicalVice : A → Prop)
    (countercase : opposesVirtue fault ∧ ¬ technicalVice fault) :
    ¬ (∀ a, opposesVirtue a → technicalVice a) := fun all => countercase.2 (all fault countercase.1)

/-- I-II.94.3, ad 2. In this historical classification Aquinas distinguishes human nature specifically as rational from features shared with other animals. The formal difference of extensions represents his two senses. It establishes no further biological or moral judgment. -/
theorem contrariety_to_reason_has_a_wider_scope_than_a_designation_grounded_in_nature_shared_with_other_animals
    {A : Type}
    (fault : A)
    (contraryToReason broadlyUnnatural opposedToSharedNature speciallyNamed : A → Prop)
    (case : contraryToReason fault ∧ ¬ opposedToSharedNature fault)
    (rationalNature : ∀ a, contraryToReason a → broadlyUnnatural a)
    (specialUsage : ∀ a, speciallyNamed a → opposedToSharedNature a) :
    (broadlyUnnatural fault ∧ ¬ speciallyNamed fault) ∧ ¬ (∀ a, broadlyUnnatural a → speciallyNamed a) := by
  have b := rationalNature fault case.1
  have n := fun h => case.2 (specialUsage fault h)
  exact ⟨⟨b,n⟩,fun all => n (all fault b)⟩

/-- I-II.94.3, arg. 3. The objection takes a particular act regarded as good for one person and bad for another as evidence against the universality of virtue under natural law. -/
theorem opposite_verdicts_for_two_persons_challenge_a_natural_precept_only_if_every_act_in_its_specific_form_has_uniform_fitness
    {P A : Type}
    (first second : P)
    (practice : A)
    (goodFor : A → P → Prop)
    (cases : goodFor practice first ∧ ¬ goodFor practice second) :
    ¬ (∀ a p q, goodFor a p → goodFor a q) := fun all => cases.2 (all practice first second cases.1)

/-- I-II.94.3, ad 3. Aquinas explains the different verdict by the conditions of the people in question. Both verdicts can follow a single requirement of fitness to the particular person. -/
theorem one_general_standard_of_proportion_can_classify_a_specific_practice_differently_for_two_subjects
    {P A : Type}
    (first second : P)
    (practice : A)
    (proportionate goodFor : A → P → Prop)
    (differentConditions : proportionate practice first ∧ ¬ proportionate practice second)
    (rule : ∀ p, goodFor practice p ↔ proportionate practice p) :
    (goodFor practice first ∧ ¬ goodFor practice second) ∧ first ≠ second := by
  have f := (rule first).2 differentConditions.1
  have s := fun h => differentConditions.2 ((rule second).1 h)
  exact ⟨⟨f,s⟩,fun e => s (e ▸ f)⟩

/-- I-II.94.3, s. c.. The Damascene is cited for the naturalness of virtues. The inference from a virtue to its acts requires considering the acts precisely as exercises of that virtue. -/
theorem the_damascenes_natural_virtues_support_the_natural_direction_of_acts_specifically_as_expressions_of_virtue
    {V A : Type}
    (virtue : V)
    (deed : A)
    (natural : V → Prop)
    (exercises : A → V → Prop)
    (naturallyDirected : A → Prop)
    (damascene : natural virtue)
    (action : exercises deed virtue)
    (connection : ∀ a v, exercises a v → natural v → naturallyDirected a) :
    naturallyDirected deed := connection deed virtue action damascene

end Aquinas.TheHabitOfPrinciplesAndTheManyPreceptsOfOnePracticalReason
