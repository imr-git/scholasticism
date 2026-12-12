import Scholasticism.Aquinas.MoralJudicialLaw
import Scholasticism.Aquinas.FulfilledSignsAndTheApostolicDisputeOverObservance

namespace Aquinas.TheTwoConditionsOfJudicialLawAndTheSensesOfExodus

/-- I-II.104.1, arg. 1. If the derivation from judgment restricts judicial rules to disputed causes, a matter ordering neighbors outside litigation challenges an extension to all interpersonal acts. -/
theorem a_peaceful_transaction_tests_the_restriction_of_judicial_matter_to_a_pending_dispute
    {A : Type}
    (sale : A)
    (betweenNeighbors litigated judicial : A → Prop)
    (voluntary : betweenNeighbors sale ∧ ¬ litigated sale)
    (restriction : ∀ a, judicial a → litigated a) :
    betweenNeighbors sale ∧ ¬ judicial sale ∧ ¬ (∀ a, betweenNeighbors a → judicial a) := by
  have outside := fun (j : judicial sale) => voluntary.2 (restriction sale j)
  exact ⟨voluntary.1,outside,fun all => outside (all sale voluntary.1)⟩

/-- I-II.104.1, ad 1. The office which adjudicates disputes has care of the common ordering of voluntary contracts. The court case and the authority regulating civil transactions have different extensions. -/
theorem voluntary_contracts_fall_under_public_regulation_before_the_parties_bring_any_litigation
    {A : Type}
    (sale : A)
    (voluntaryContract publicMatter withinJurisdiction disputed : A → Prop)
    (parties : voluntaryContract sale ∧ ¬ disputed sale)
    (commerce : ∀ a, voluntaryContract a → publicMatter a)
    (office : ∀ a, publicMatter a → withinJurisdiction a) :
    (withinJurisdiction sale ∧ ¬ disputed sale) ∧ ¬ (∀ a, withinJurisdiction a → disputed a) := by
  have jurisdiction := office sale (commerce sale parties.1)
  exact ⟨⟨jurisdiction,parties.2⟩,fun all => parties.2 (all sale jurisdiction)⟩

/-- I-II.104.1, arg. 2. The second table gives the objection a class of precepts which are acknowledged as moral and concern neighbors. -/
theorem a_commandment_of_the_second_table_orders_neighbors_and_so_defeats_an_unqualified_definition_by_subject_only
    {P : Type}
    (commandment : P)
    (secondTable neighbor moral judicial : P → Prop)
    (text : secondTable commandment)
    (table : ∀ p, secondTable p → neighbor p ∧ moral p)
    (separate : ∀ p, moral p → ¬ judicial p) :
    (neighbor commandment ∧ ¬ judicial commandment) ∧ ¬ (∀ p, neighbor p → judicial p) := by
  have h := table commandment text
  have n := separate commandment h.2
  exact ⟨⟨h.1,n⟩,fun all => n (all commandment h.1)⟩

/-- I-II.104.1, ad 2. Removing an enactment tests whether it supplied the whole ground of a particular obligation. Duties of the second table can bind without that enactment. -/
theorem the_neighborward_precept_binding_by_natural_reason_survives_the_removal_of_a_particular_statute
    {P : Type}
    (duty : P)
    (concernsNeighbor natural bindsWithoutStatute dependsWhollyOnStatute : P → Prop)
    (dutyDatum : concernsNeighbor duty ∧ natural duty)
    (reason : ∀ p, natural p → bindsWithoutStatute p)
    (enacted : ∀ p, dependsWhollyOnStatute p → ¬ bindsWithoutStatute p) :
    (concernsNeighbor duty ∧ bindsWithoutStatute duty) ∧ ¬ dependsWhollyOnStatute duty := by
  have force := reason duty dutyDatum.2
  exact ⟨⟨dutyDatum.1,force⟩,fun h => enacted duty h force⟩

/-- I-II.104.1, arg. 3. Food and dress dispose the worshipper. The objection needs a premise projecting that feature of a ceremonial determination across the analogy of the two divisions. -/
theorem the_self_regarding_food_rule_only_supplies_a_self_regarding_civil_rule_if_the_analogy_transfers_that_feature
    {R : Type}
    (food : R)
    (ceremony selfDirected judicial : R → Prop)
    (diet : ceremony food ∧ selfDirected food)
    (analogy : ∀ r, ceremony r → selfDirected r → (∃ s, judicial s ∧ selfDirected s)) :
    ∃ s, judicial s ∧ selfDirected s := analogy food diet.1 diet.2

/-- I-II.104.1, ad 3. The interlocutor confuses the individual in whom a disposition is formed with the end for which it is formed. Aquinas reserves the end in this comparison to God. -/
theorem an_observance_disposing_the_worshipper_to_the_divine_end_can_be_ceremonial_although_its_immediate_subject_is_the_worshipper
    {P E : Type}
    (observance : P)
    (god neighbor : E)
    (prepares : P → E → Prop)
    (ultimate : E → Prop)
    (instituted selfDirected servesWorship : P → Prop)
    (preparation : prepares observance god ∧ instituted observance ∧ selfDirected observance)
    (endDatum : ultimate god ∧ ¬ ultimate neighbor)
    (fit : ∀ p e, instituted p → prepares p e → ultimate e → servesWorship p) :
    (selfDirected observance ∧ servesWorship observance) ∧ god ≠ neighbor := by
  refine ⟨⟨preparation.2.2,fit observance god preparation.2.1 preparation.1 endDatum.1⟩,?_⟩
  intro eq
  exact endDatum.2 (eq ▸ endDatum.1)

/-- I-II.104.1, s. c.. Ezekiel 18:8 supplies an interpersonal instance of true judgment rather than a universal definition of the judicial class. -/
theorem the_true_judgment_in_ezekiel_has_two_persons_as_its_terms_and_is_among_the_acts_commended_to_the_just
    {D P : Type}
    (decision : D)
    (first second : P)
    (judgesBetween : D → P → P → Prop)
    (trueJudgment interpersonal commended : D → Prop)
    (ezekiel : judgesBetween decision first second ∧ trueJudgment decision)
    (distinct : first ≠ second)
    (relation : ∀ d x y, judgesBetween d x y → x ≠ y → interpersonal d)
    (praise : ∀ d, trueJudgment d → commended d) :
    interpersonal decision ∧ commended decision := ⟨relation decision first second ezekiel.1 distinct,praise decision ezekiel.2⟩

/-- I-II.104.1, co.. Question 99 supplies the relation of the determination to the moral command. Question 104 identifies the interpersonal field and the enacted source of binding force; judicial content is narrower than all neighborward duties. -/
theorem the_moral_duty_and_its_interpersonal_statutory_determination_satisfy_two_different_tests_for_obligation
    {P : Type}
    (general civil : P)
    (natural moral judicial neighbor statutory : P → Prop)
    (determines : P → P → Prop)
    (duty : natural general)
    (relation : determines civil general)
    (common : ∀ p, natural p → moral p)
    (application : ∀ x p, natural p → determines x p → judicial x)
    (direction : neighbor general)
    (conditions : ∀ p, judicial p → neighbor p ∧ statutory p)
    (independent : ∀ p, natural p → ¬ statutory p) :
    (moral general ∧ neighbor general ∧ ¬ statutory general) ∧ (judicial civil ∧ neighbor civil ∧ statutory civil) ∧ general ≠ civil := by
  have kinds := Aquinas.JudicialDeterminationTheLanguageOfCommandsAndTemporalPromises.a_general_duty_of_justice_and_the_rule_that_determines_it_fall_under_distinct_grounds_of_classification general civil natural moral judicial determines duty relation common application
  have present := conditions civil kinds.2.1
  have absent := independent general duty
  exact ⟨⟨kinds.1,direction,absent⟩,⟨kinds.2.1,present⟩,fun eq => absent (eq ▸ present.2)⟩

/-- I-II.104.2, arg. 1. The objection turns an account of the defining purpose of ceremonies into a condition sufficient for membership. The answer distinguishes a further figural sense. -/
theorem if_any_figurative_rule_were_ceremonial_a_single_figurative_judicial_rule_would_overturn_the_proposed_exclusivity
    {P : Type}
    (rule : P)
    (figurative judicial ceremonial : P → Prop)
    (jurisdiction : judicial rule)
    (figure : figurative rule)
    (exclusive : ∀ p, judicial p → ¬ ceremonial p) :
    ¬ (∀ p, figurative p → ceremonial p) := fun all => exclusive rule jurisdiction (all rule figure)

/-- I-II.104.2, arg. 2. The comparison establishes an ordinary practical use among both peoples. Universal exclusion of a second use is the extra premise in the objection. -/
theorem the_inference_from_other_codes_to_the_absence_of_a_figure_in_israels_code_requires_a_common_rule_about_the_purpose_of_all_civil_law
    {P : Type}
    (israel other : P)
    (ordersAction figurative : P → Prop)
    (twoCodes : ordersAction israel ∧ ordersAction other)
    (exemplar : ¬ figurative other)
    (uniform : ∀ p q, ordersAction p → ordersAction q → ¬ figurative p → ¬ figurative q) :
    ¬ figurative israel := uniform other israel twoCodes.2 twoCodes.1 exemplar

/-- I-II.104.2, ad 2. Aquinas distinguishes Israel’s election for Christ’s birth from the greater human celebrity of other ancient states. The earlier Pauline proof preserves historical narration of the figure. -/
theorem the_lower_earthly_renown_of_a_people_does_not_cancel_the_historical_and_prophetic_aspects_of_an_event_in_its_election
    {E : Type}
    (exodus fameOfRome : E)
    (occurred figural historical moreCelebrated : E → Prop)
    (event : occurred exodus)
    (election : figural exodus)
    (telling : ∀ e, occurred e → historical e)
    (comparison : moreCelebrated fameOfRome ∧ ¬ moreCelebrated exodus) :
    (historical exodus ∧ figural exodus ∧ ¬ moreCelebrated exodus) ∧ ¬ (∀ e, figural e → moreCelebrated e) := by
  have both := Aquinas.WhyAnInstitutedSignCanHaveHistoricalAndFiguralReasons.pauls_typological_reading_of_events_presupposes_an_event_that_can_also_be_told_historically exodus occurred figural historical event election telling
  exact ⟨⟨both.1.2,both.1.1,comparison.2⟩,fun all => comparison.2 (all exodus both.1.1)⟩

/-- I-II.104.2, arg. 3. The objection accepts that divine matters transcend us. Its inference concerns the necessity of figures for grasping a civil obligation. -/
theorem the_intelligibility_of_a_neighbors_due_excludes_a_necessary_figure_on_the_objections_account_of_why_figures_are_needed
    {O : Type}
    (neighborsDue worship : O)
    (knowable needsFigure : O → Prop)
    (reach : knowable neighborsDue ∧ ¬ knowable worship)
    (necessity : ∀ obj, needsFigure obj → ¬ knowable obj) :
    ¬ needsFigure neighborsDue ∧ neighborsDue ≠ worship := by
  exact ⟨fun h => necessity neighborsDue h reach.1, fun eq => reach.2 (eq ▸ reach.1)⟩

/-- I-II.104.2, ad 3. Aquinas assigns two objects to the two judgments. An intelligible allocation of justice does not exhaust the rule’s reference under the providential ordering of Israel. -/
theorem one_rule_can_be_intelligible_as_to_its_social_end_and_figural_in_its_reference_to_divine_worship
    {P E : Type}
    (rule : P)
    (equity worship : E)
    (ordered : P → E → Prop)
    (grasped figures : P → E → Prop)
    (references : ordered rule equity ∧ ordered rule worship)
    (practical : ∀ p, ordered p equity → grasped p equity)
    (mystery : ∀ p, ordered p worship → figures p worship ∧ ¬ grasped p worship) :
    (grasped rule equity ∧ figures rule worship) ∧ equity ≠ worship := by
  have knows := practical rule references.1
  have divine := mystery rule references.2
  exact ⟨⟨knows,divine.1⟩,fun eq => divine.2 (eq ▸ knows)⟩

/-- I-II.104.2, s. c.. The marginal gloss under Gregory reads active life and freedom of contemplation. The one under Isidore reads the ages of the world and the eternal sabbath. Each interpretation relates the six and the seventh in an ordered pair. -/
theorem the_release_in_the_seventh_year_has_two_distinct_correspondences_in_the_ordinary_gloss_on_exodus
    {T M : Type}
    (six seventh : T)
    (active contemplation ages sabbath : M)
    (gregory isidore : T → M)
    (sameReading : Prop)
    (firstGloss : gregory six = active ∧ gregory seventh = contemplation)
    (secondGloss : isidore six = ages ∧ isidore seventh = sabbath)
    (senses : contemplation ≠ sabbath)
    (identity : sameReading → gregory seventh = isidore seventh) :
    (gregory six = active ∧ isidore six = ages) ∧ gregory seventh ≠ isidore seventh ∧ ¬ sameReading := by
  have different : gregory seventh ≠ isidore seventh := fun h => senses (firstGloss.2.symm.trans (h.trans secondGloss.2))
  exact ⟨⟨firstGloss.1,secondGloss.1⟩,different,fun h => different (identity h)⟩

/-- I-II.104.2, co.. The law’s immediate purpose concerns equity; the whole community’s providential ordering is the further premise for its figural treatment. The corresponding ceremonial case has a primary signifying purpose. -/
theorem a_law_primarily_ordering_a_polity_to_equity_can_receive_a_figural_sense_from_the_history_of_that_polity
    {P N : Type}
    (civil rite : P)
    (israel : N)
    (ordersPolity : P → N → Prop)
    (typologicalHistory : N → Prop)
    (aimsAtEquity primarilySignifies furtherFigure figural : P → Prop)
    (ordinance : ordersPolity civil israel ∧ aimsAtEquity civil ∧ ¬ primarilySignifies civil)
    (history : typologicalHistory israel)
    (participation : ∀ p n, ordersPolity p n → typologicalHistory n → furtherFigure p)
    (ceremony : primarilySignifies rite)
    (meaning : ∀ p, primarilySignifies p ∨ furtherFigure p → figural p) :
    (aimsAtEquity civil ∧ furtherFigure civil ∧ figural civil) ∧ figural rite ∧ ¬ (∀ p, figural p → primarilySignifies p) := by
  have indirect := participation civil israel ordinance.1 history
  have sense := meaning civil (Or.inr indirect)
  exact ⟨⟨ordinance.2.1,indirect,sense⟩,meaning rite (Or.inl ceremony),fun all => ordinance.2.2 (all civil sense)⟩

end Aquinas.TheTwoConditionsOfJudicialLawAndTheSensesOfExodus
