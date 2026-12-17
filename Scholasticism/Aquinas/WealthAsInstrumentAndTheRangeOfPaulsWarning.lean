import Scholasticism.Lombard.CountingFaultsAndFinalImpenitenceArguments
import Scholasticism.Aquinas.MoralCapitalVices
import Scholasticism.Aquinas.ThePowersOfTransmissionAndTheSenseOfTouch

namespace Aquinas.WealthAsInstrumentAndTheRangeOfPaulsWarning

/-- I-II.84.1, arg. 1. The first objection requires a rule transferring root status between opposed habits. Without that rule the limited scope of liberality supplies no conclusion about wealth as an instrument. -/
theorem the_argument_from_liberality_depends_on_transferring_the_rank_of_a_virtue_to_its_opposite
    {H : Type}
    (greed liberality : H)
    (opposite : H → H → Prop)
    (rootVirtue rootVice : H → Prop)
    (opposition : opposite greed liberality)
    (ranking : ∀ x y, opposite x y → rootVice x → rootVirtue y)
    (liberal : ¬ rootVirtue liberality) :
    ¬ rootVice greed := fun root => liberal (ranking _ _ opposition root)

/-- I-II.84.1, ad 1. Ephesians 3:17 identifies charity with the love of an immutable good. The facilitating goods are mutable. The relation to the desired object supplies a different explanatory principle in each order. -/
theorem different_objects_of_the_two_appetites_allow_charity_to_root_virtues_and_wealth_to_facilitate_faults_without_making_liberality_the_root_of_virtues
    {H : Type}
    (charity liberality greed : H)
    (lovesImmutable disposesToVirtue commandsResources facilitatesFault : H → Prop)
    (love : lovesImmutable charity)
    (order : ∀ h, lovesImmutable h → disposesToVirtue h)
    (money : commandsResources greed)
    (use : ∀ h, commandsResources h → facilitatesFault h)
    (limit : ¬ disposesToVirtue liberality) :
    (disposesToVirtue charity ∧ facilitatesFault greed) ∧ ¬ disposesToVirtue liberality := ⟨⟨order _ love,use _ money⟩,limit⟩

/-- I-II.84.1, arg. 2. The objection follows Aristotle’s restriction of wealth to what is useful. An end desired for itself explains the desire for the means. -/
theorem desire_for_money_can_have_a_prior_explanation_in_the_end_for_which_the_person_expects_to_use_it
    {G : Type}
    (wealth endGood : G)
    (forSake explainedBy : G → G → Prop)
    (finalEnd : G → Prop)
    (use : forSake wealth endGood)
    (priority : ∀ x y, forSake x y → explainedBy x y)
    (restricted : ∀ x y, forSake x y → ¬ finalEnd x) :
    explainedBy wealth endGood ∧ ¬ finalEnd wealth := ⟨priority _ _ use,restricted _ _ use⟩

/-- I-II.84.1, ad 2. One particular good serves one end only in the example. Money can serve that end and another. The resulting strict inclusion compares the ranges of the means. -/
theorem two_different_ends_can_make_money_a_more_versatile_means_than_a_single_good_while_it_remains_wanted_for_something_further
    {G E : Type}
    (money particular : G)
    (first second : E)
    (serves : G → E → Prop)
    (soughtAsLast : G → Prop)
    (common : serves particular first ∧ serves money first)
    (further : serves money second ∧ ¬ serves particular second)
    (range : ∀ e, serves particular e → serves money e)
    (instrumental : ¬ soughtAsLast money) :
    (∀ e, serves particular e → serves money e) ∧ (∃ e, serves money e ∧ ¬ serves particular e) ∧ first ≠ second ∧ ¬ soughtAsLast money := ⟨range,⟨second,further⟩,fun h => further.2 (h ▸ common.1),instrumental⟩

/-- I-II.84.1, arg. 3. The objection offers two ends for which money may be desired. It refutes an exceptionless priority claim, a distinct claim from a frequent direction of causation. -/
theorem the_cases_of_ambition_and_gluttony_refute_a_claim_that_in_no_person_could_another_vice_explain_the_desire_for_money
    {P V : Type}
    (ambitious glutton : P)
    (status excess money : V)
    (explains : P → V → V → Prop)
    (rank : explains ambitious status money)
    (feast : explains glutton excess money)
    (special : status ≠ money ∧ excess ≠ money) :
    (∃ p v, explains p v money ∧ v ≠ money) ∧ ¬ (∀ p v, explains p v money → v = money) := ⟨⟨glutton,excess,feast,special.2⟩,fun all => special.1 (all _ _ rank)⟩

/-- I-II.84.1, ad 3. Lombard’s paired examples distinguish desire for wealth for rank and desire for rank for wealth. Aquinas adds a claim about what happens frequently. The examples cannot establish that frequency. -/
theorem opposed_motives_in_different_people_allow_an_exception_to_the_usual_order_without_reversing_the_usual_order_for_everyone
    {P V : Type}
    (ambitious acquisitive : P)
    (pride greed : V)
    (origin : P → V → V → Prop)
    (frequent : V → V → Prop)
    (rank : origin ambitious pride greed)
    (wealth : origin acquisitive greed pride)
    (opposed : ¬ origin ambitious greed pride)
    (usually : frequent greed pride) :
    ((∃ p, origin p pride greed) ∧ (∃ p, origin p greed pride) ∧ ambitious ≠ acquisitive) ∧ frequent greed pride ∧ ¬ (∀ p, origin p greed pride) := by
  have r := Lombard.opposite_motivations_supply_distinct_witnesses_to_each_root_claim ambitious acquisitive pride greed origin rank wealth opposed
  exact ⟨r,usually,fun all => opposed (all _)⟩

/-- I-II.84.1, s. c.. Paul’s two clauses have distinct scopes. The link from the group who want to be rich to the monetary appetite gives the immediate instance of Paul’s warning. -/
theorem pauls_warning_to_those_who_want_to_be_rich_supplies_a_monetary_instance_of_the_root_named_in_the_following_verse
    {P : Type}
    (seeker : P)
    (wantsRiches lovesMoney entersTemptation : P → Prop)
    (group : wantsRiches seeker)
    (context : ∀ p, wantsRiches p → lovesMoney p)
    (warning : ∀ p, wantsRiches p → entersTemptation p) :
    (lovesMoney seeker ∧ entersTemptation seeker) ∧ (∃ p, lovesMoney p ∧ entersTemptation p) := by
  have h := And.intro (context _ group) (warning _ group)
  exact ⟨h,⟨seeker,h⟩⟩

/-- I-II.84.1, co.. The determination accepts the wider psychological descriptions while preferring a monetary reading of Paul. The proof distinguishes the reach of an instrument across kinds from the motive of a particular occurrence. -/
theorem the_object_which_money_can_procure_for_each_kind_of_fault_explains_instrumental_generality_without_making_the_desire_for_money_the_genus_of_every_fault
    {K G A : Type}
    (otherAct : A)
    (objectOf : K → G)
    (accessible : G → Prop)
    (facilitated : K → Prop)
    (disordered lovesMoney : A → Prop)
    (exchange : ∀ k, accessible (objectOf k))
    (facilitation : ∀ k, accessible (objectOf k) → facilitated k)
    (motive : disordered otherAct ∧ ¬ lovesMoney otherAct) :
    (∀ k, facilitated k) ∧ ¬ (∀ a, disordered a → lovesMoney a) := by
  have h := Aquinas.MoralCapitalVices.wealth_can_be_a_general_enabling_condition objectOf accessible facilitated exchange facilitation
  exact ⟨h,fun all => motive.2 (all _ motive.1)⟩

end Aquinas.WealthAsInstrumentAndTheRangeOfPaulsWarning
