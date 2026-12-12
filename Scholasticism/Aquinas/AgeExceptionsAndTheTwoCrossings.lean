import Scholasticism.Aquinas.TheRecipientTheSanctifierAndTheDifferentRites

namespace Aquinas.AgeExceptionsAndTheTwoCrossings

/-- III.39.3, arg. 1. The objection notes that faithful recipients may be baptized as infants while Christ is about thirty. If conformity required identity of age, the existing approval of an infant recipient would contradict his role as exemplar. -/
theorem an_example_given_to_recipients_of_many_ages_would_require_the_same_age_only_if_every_detail_of_the_example_were_binding
    {P : Type}
    (christ infant : P)
    (age : P → Nat)
    (appropriate : P → Prop)
    (younger : age infant < age christ)
    (licit : appropriate infant) :
    ¬ (∀ p, appropriate p → age p = age christ) := fun uniform => (Nat.ne_of_lt younger) (uniform _ licit)

/-- III.39.3, ad 1. Gregory distinguishes Christ’s absence of need for cleansing and of danger in the delay from the condition of someone still in need of grace. Delay in the one case supplies no rule that it is without danger for the other. -/
theorem gregorys_distinction_between_christs_sinlessness_and_another_recipients_need_blocks_a_uniform_rule_of_deferral
    {P : Type}
    (christ other : P)
    (needsGrace delayRisk : P → Prop)
    (full : ¬ needsGrace christ ∧ ¬ delayRisk christ)
    (need : needsGrace other)
    (exposure : ∀ p, needsGrace p → delayRisk p) :
    (¬ delayRisk christ ∧ delayRisk other) ∧ ¬ (∀ p, ¬ delayRisk p) := ⟨⟨full.2,exposure _ need⟩,fun none => none _ (exposure _ need)⟩

/-- III.39.3, arg. 2. Given the same final time, starting earlier yields a longer potential public ministry. Moving from length to greater benefit requires the separate rule that longer public teaching is invariably more useful. -/
theorem an_earlier_start_would_make_the_ministry_strictly_more_useful_if_its_benefit_were_strictly_increasing_with_duration
    (early mature ending : Nat)
    (benefit : Nat → Nat)
    (order : early < mature)
    (time : mature ≤ ending)
    (more : ∀ a b, a < b → benefit a < benefit b) :
    benefit (ending - mature) < benefit (ending - early) := by
  apply more
  omega

/-- III.39.3, ad 2. Aquinas denies that extra years of public teaching exhaust the relevant benefits. Observed bodily growth through ordinary stages can serve faith in real humanity. He also draws a lesson about waiting before assuming public office. The proof reconstructs the former reason. -/
theorem an_ordinary_interval_of_bodily_growth_can_itself_serve_the_evidence_for_true_humanity
    {T : Type}
    (early mature : T)
    (grows displaysHumanity publiclyTeaches : T → Prop)
    (childhood : grows early ∧ ¬ publiclyTeaches early)
    (evidence : ∀ t, grows t → displaysHumanity t)
    (later : publiclyTeaches mature) :
    (displaysHumanity early ∧ publiclyTeaches mature) ∧ ¬ (∀ t, displaysHumanity t → publiclyTeaches t) := ⟨⟨evidence _ childhood.1,later⟩,fun all => childhood.2 (all _ (evidence _ childhood.1))⟩

/-- III.39.3, arg. 3. The objection recalls the young Daniel judging in the Susanna narrative. To demand an analogous timing for Christ it treats precedence in wisdom as decisive for the timing of public manifestation. -/
theorem an_exceptional_childhood_manifestation_in_daniel_would_impose_an_earlier_manifestation_on_christ_only_if_greater_wisdom_always_meant_earlier_public_display
    {P : Type}
    (daniel christ : P)
    (greaterWisdom : P → P → Prop)
    (manifestWhenYoung : P → Prop)
    (susanna : manifestWhenYoung daniel)
    (priority : greaterWisdom christ daniel)
    (inference : ∀ a b, greaterWisdom a b → manifestWhenYoung b → manifestWhenYoung a) :
    manifestWhenYoung christ := inference _ _ priority susanna

/-- III.39.3, ad 3. Aquinas distinguishes what is granted specially to figures such as Daniel, Solomon and Jeremiah from a norm proposed in Christ for general imitation. The existence of someone permitted to teach early is compatible with another person required to wait. -/
theorem an_exception_by_special_dispensation_does_not_make_early_teaching_the_unqualified_rule_for_all
    {P : Type}
    (daniel ordinary : P)
    (dispensed mayTeachEarly waits : P → Prop)
    (special : dispensed daniel)
    (license : ∀ p, dispensed p → mayTeachEarly p)
    (normal : waits ordinary)
    (restriction : ∀ p, waits p → ¬ mayTeachEarly p) :
    (∃ p, mayTeachEarly p) ∧ ¬ (∀ p, mayTeachEarly p) := ⟨⟨daniel,license _ special⟩,fun all => restriction _ normal (all _)⟩

/-- III.39.3, arg. 4. The objection takes end as first in intention and last in execution, and tries to derive Christ’s position among recipients. Equating his place with one of the two extreme positions needs an extra comparison of those orders. -/
theorem priority_of_an_end_in_intention_or_its_lateness_in_execution_would_select_an_extreme_position_only_if_either_order_were_the_recipients_sequence
    {N : Type}
    (intendedFirst executedLast firstRecipient lastRecipient : N → Prop)
    (christ : N)
    (endOrder : intendedFirst christ ∧ executedLast christ)
    (transfer : ∀ p, intendedFirst p → executedLast p → firstRecipient p ∨ lastRecipient p) :
    firstRecipient christ ∨ lastRecipient christ := transfer _ endOrder.1 endOrder.2

/-- III.39.3, ad 4. Aquinas needs the people who came earlier for John’s public testimony and John’s subsequent work to avoid making Christ the last. Given one earlier and one later recipient in a time order, Christ occupies neither extreme. -/
theorem having_both_prior_and_subsequent_recipients_excludes_being_either_first_or_last
    {P : Type}
    (earlier christ later : P)
    (time : P → Nat)
    (prior : time earlier < time christ)
    (following : time christ < time later) :
    ¬ (∀ p, time christ ≤ time p) ∧ ¬ (∀ p, time p ≤ time christ) := ⟨fun first => Nat.not_le_of_gt prior (first _),fun last => Nat.not_le_of_gt following (last _)⟩

/-- III.39.3, s. c.. Luke 3:21–23 joins the baptism and prayer to the description of Jesus as about thirty at his beginning. The wording is kept as an approximate age report, distinct from an exact chronological equality. -/
theorem luke_places_the_baptism_and_the_description_about_thirty_in_the_same_opening_of_the_ministry
    {P : Type}
    (jesus : P)
    (baptized aboutThirty begins : P → Prop)
    (jordan : baptized jesus)
    (luke : aboutThirty jesus ∧ begins jesus) :
    ∃ p, baptized p ∧ aboutThirty p ∧ begins p := ⟨jesus,jordan,luke⟩

/-- III.39.4, arg. 1. The objector identifies the crossing of the Red Sea as a figure of baptism’s washing away of sin. To exclude the Jordan it also needs that feature to determine the only admissible place. -/
theorem the_red_sea_figure_would_select_the_sea_exclusively_only_if_one_figural_feature_fixed_the_only_fitting_place
    {L : Type}
    (sea jordan : L)
    (figuresRemission fittingPlace : L → Prop)
    (exodus : figuresRemission sea)
    (exclusive : ∀ p, fittingPlace p → p = sea)
    (distinct : jordan ≠ sea) :
    figuresRemission sea ∧ ¬ fittingPlace jordan := ⟨exodus,fun fit => distinct (exclusive _ fit)⟩

/-- III.39.4, ad 1. The reply assigns remission to the sea and entry into the heavenly kingdom to the Jordan, ranked here as the more principal effect. Distinct effects need not be represented by the same crossing. -/
theorem two_crossings_can_figure_two_effects_of_one_baptism_without_competing_over_an_identical_signification
    {L E : Type}
    (sea jordan : L)
    (remission entry : E)
    (figures : L → E → Prop)
    (preferred : E → E → Prop)
    (exodus : figures sea remission)
    (joshua : figures jordan entry)
    (priority : preferred entry remission)
    (asymmetry : ∀ a b, preferred a b → ¬ preferred b a) :
    (figures sea remission ∧ figures jordan entry) ∧ entry ≠ remission := ⟨⟨exodus,joshua⟩,fun eq => asymmetry _ _ priority (eq ▸ (eq.symm ▸ priority))⟩

/-- III.39.4, arg. 2. The objection gives Jordan the meaning descent and takes baptism as spiritual ascent. Incompatibility requires that the motion signified by the name exclude the other predicate under precisely the same description. -/
theorem reading_jordans_name_as_descent_conflicts_with_ascent_only_if_the_name_and_the_effect_measure_the_same_transition
    {E : Type}
    (act : E)
    (descends ascends : E → Prop)
    (name : descends act)
    (contrary : ∀ e, descends e → ¬ ascends e) :
    ¬ ascends act := contrary _ name

/-- III.39.4, ad 2. James 4 links grace to humility. Aquinas interprets Jordan’s descent with respect to humility and the ascent with respect to growth in grace. A single witness bearing both predicates blocks a universal opposition between them. -/
theorem growth_in_grace_and_descent_in_humility_can_belong_to_a_single_person_in_different_respects
    {P : Type}
    (person : P)
    (humility graceGrowth : P → Prop)
    (growth : graceGrowth person)
    (dependence : ∀ p, graceGrowth p → humility p) :
    (humility person ∧ graceGrowth person) ∧ ¬ (∀ p, humility p → ¬ graceGrowth p) := ⟨⟨dependence _ growth,growth⟩,fun oppose => oppose _ (dependence _ growth) growth⟩

/-- III.39.4, arg. 3. The objection applies the movement of the river in Joshua and the Psalm to the progress of a baptized person. It presupposes that the physical direction must be predicated of that person’s life. -/
theorem the_jordans_turning_back_would_imply_regression_in_the_baptized_only_if_the_same_direction_transferred_to_the_person
    {E P : Type}
    (river : E)
    (recipient : P)
    (movesBack : E → Prop)
    (regresses : P → Prop)
    (signifies : E → P → Prop)
    (joshua : movesBack river)
    (figure : signifies river recipient)
    (transfer : ∀ e p, movesBack e → signifies e p → regresses p) :
    regresses recipient := transfer _ _ joshua figure

/-- III.39.4, ad 3. The reply assigns the backward movement to sins turned away and offers a second reading about blessings rising against the current. With movement and subject correctly distinguished the first figure does not entail the person’s own regression. -/
theorem the_returning_waters_can_figure_the_turning_away_of_sins_while_the_person_continues_to_advance
    {E : Type}
    (jordan : E)
    (sinsTurnBack personAdvances personRegresses : E → Prop)
    (figure : sinsTurnBack jordan)
    (growth : personAdvances jordan)
    (contrary : ∀ e, personAdvances e → ¬ personRegresses e) :
    (sinsTurnBack jordan ∧ ¬ personRegresses jordan) ∧ ¬ (∀ e, sinsTurnBack e → personRegresses e) := ⟨⟨figure,contrary _ growth⟩,fun all => contrary _ growth (all _ figure)⟩

/-- III.39.4, s. c.. The counterauthority locates Jesus’s baptism by John in the Jordan. The single event supplies witnesses to the person and place asserted before assigning any typological meaning. -/
theorem mark_identifies_the_jordan_as_the_place_and_john_as_the_baptizer
    {P L : Type}
    (jesus john : P)
    (jordan : L)
    (baptizesAt : P → P → L → Prop)
    (mark : baptizesAt john jesus jordan) :
    (∃ p, baptizesAt p jesus jordan) ∧ (∃ place, baptizesAt john jesus place) := ⟨⟨john,mark⟩,⟨jordan,mark⟩⟩

end Aquinas.AgeExceptionsAndTheTwoCrossings
