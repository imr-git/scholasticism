import Scholasticism.Aquinas.MoralForceOfLaw
import Scholasticism.Aquinas.PracticalJudgmentTheMakingOfStatutesAndTheirClassification

namespace Aquinas.TheGeneralityOfCivilRulesPublicCapacityAndTheActsOfVirtue

/-- I-II.96.1, arg. 1. The objection invokes the Philosopher’s description of legally just judgments. Its counterexample requires identifying the sentence on a particular act with a law. -/
theorem a_single_judicial_sentence_counts_as_a_counterexample_to_general_legislation_if_every_legal_judgment_is_itself_a_statute
    {N : Type}
    (sentence : N)
    (legal enactment general : N → Prop)
    (verdict : legal sentence ∧ ¬ general sentence)
    (conversion : ∀ n, legal n → enactment n) :
    ¬ (∀ n, enactment n → general n) := fun all => verdict.2 (all sentence (conversion sentence verdict.1))

/-- I-II.96.1, ad 1. Aquinas distinguishes a common law, a privilege for a person spanning several transactions, and a judgment applying law to a particular fact. The middle case separates two different dimensions of generality. -/
theorem a_privilege_can_be_particular_in_its_beneficiary_and_general_in_the_range_of_matters_it_covers
    {P M : Type}
    (person : P)
    (first second : M)
    (benefits : P → Prop)
    (covers : P → M → Prop)
    (privilege : benefits person)
    (extent : covers person first ∧ covers person second)
    (different : first ≠ second) :
    benefits person ∧ (∃ a b, covers person a ∧ covers person b ∧ a ≠ b) ∧ ¬ (∀ a b, covers person a → covers person b → a = b) := ⟨privilege,⟨first,second,extent.1,extent.2,different⟩,fun all => different (all first second extent.1 extent.2)⟩

/-- I-II.96.1, arg. 2. The objection transfers individuality of the objects governed to the measure directing them. The formal premise for that transfer assigns a different measure to any different acts. -/
theorem the_singularity_of_every_act_would_require_a_separate_rule_only_if_the_rule_had_to_match_its_objects_in_number
    {A R : Type}
    (first second : A)
    (ruleFor : A → R)
    (singular : first ≠ second)
    (requirement : ∀ a b, ruleFor a = ruleFor b → a = b) :
    ruleFor first ≠ ruleFor second := fun e => singular (requirement first second e)

/-- I-II.96.1, ad 2. For Aquinas the usefulness of a measure involves knowing many things by one measure. One standard for two different actions therefore refutes a requirement of a distinct standard for every act. -/
theorem knowing_several_acts_by_the_same_measure_explains_the_point_of_a_common_rule
    {A R : Type}
    (first second : A)
    (standard : R)
    (measureFor : A → R)
    (different : first ≠ second)
    (common : measureFor first = standard ∧ measureFor second = standard) :
    (measureFor first = measureFor second ∧ first ≠ second) ∧ ¬ (∀ a b, measureFor a = measureFor b → a = b) := by
  have h := common.1.trans common.2.symm
  exact ⟨⟨h,different⟩,fun all => different (all first second h)⟩

/-- I-II.96.1, arg. 3. The objection imports the highest demand of certainty into the measure of contingent affairs. Its test case assumes a legitimate rule must fit even the exceptional situation. -/
theorem an_exception_to_a_general_practical_measure_defeats_it_only_if_every_legitimate_measure_must_be_exceptionless
    {R C : Type}
    (rule : R)
    (exception : C)
    (law : R → Prop)
    (fits : R → C → Prop)
    (miss : ¬ fits rule exception)
    (absolute : ∀ r, law r → ∀ c, fits r c) :
    ¬ law rule := fun h => miss (absolute rule h exception)

/-- I-II.96.1, ad 3. Aquinas recalls Aristotle’s demand for a kind of certainty fitted to the matter. The proof distinguishes the explicit premise that the rule holds generally from exceptionless extension. -/
theorem the_certainty_appropriate_to_a_contingent_subject_can_ground_a_general_rule_despite_a_genuine_exception
    {R C : Type}
    (rule : R)
    (exception : C)
    (forMost sufficientlyCertain : R → Prop)
    (fits : R → C → Prop)
    (usual : forMost rule)
    (practicalMeasure : ∀ r, forMost r → sufficientlyCertain r)
    (exceptionExists : ¬ fits rule exception) :
    sufficientlyCertain rule ∧ ¬ (∀ c, fits rule c) := ⟨practicalMeasure rule usual,fun all => exceptionExists (all exception)⟩

/-- I-II.96.1, s. c.. The jurist distinguishes commonly recurring matters and a single fortuitous instance. Testing the latter states the limit on taking an isolated case as the ground of a general enactment. -/
theorem a_case_of_only_isolated_occurrence_fails_the_jurists_usual_occurrence_criterion_for_framing_general_law
    {C : Type}
    (isolated : C)
    (recurs suitableGround : C → Prop)
    (single : ¬ recurs isolated)
    (jurist : ∀ c, suitableGround c → recurs c) :
    ¬ suitableGround isolated := fun h => single (jurist isolated h)

/-- I-II.96.2, arg. 1. Isidore’s stated end concerns public wrongdoing. The objector makes suppression of every vice necessary for reaching that end. -/
theorem isidores_goal_of_restraining_audacity_yields_a_prohibition_of_every_vice_only_under_an_exhaustive_condition_on_restraint
    {A : Type}
    (vice banned : A → Prop)
    (audacityRestrained : Prop)
    (aimAchieved : audacityRestrained)
    (necessity : audacityRestrained → ∀ a, vice a → banned a) :
    ∀ a, vice a → banned a := necessity aimAchieved

/-- I-II.96.2, ad 1. Aquinas interprets audacity in the objection principally through invasion of the neighbor’s rights. The proof distinguishes a prohibition sufficient to cover such injury from a further class of faults beyond public prohibition. -/
theorem the_public_harm_in_audacity_explains_why_a_prohibition_of_injury_does_not_entail_a_prohibition_of_every_vice
    {A : Type}
    (harm other : A)
    (injury fault banned : A → Prop)
    (neighbor : injury harm)
    (protection : ∀ a, injury a → banned a)
    (excluded : fault other ∧ ¬ banned other) :
    banned harm ∧ ¬ (∀ a, fault a → banned a) := ⟨protection harm neighbor,fun all => excluded.2 (all other excluded.1)⟩

/-- I-II.96.2, arg. 2. The objector combines the legislator’s intention and the perfect person’s abstention. The inference requires that every condition of the end be commanded at the first stage. -/
theorem legislating_for_virtue_implies_immediate_prohibition_of_every_fault_only_if_the_whole_end_must_be_required_at_the_outset
    {A : Type}
    (fault : A)
    (avoidedInPerfection requiredNow : A → Prop)
    (virtue : avoidedInPerfection fault)
    (immediate : ∀ a, avoidedInPerfection a → requiredNow a) :
    requiredNow fault := immediate fault virtue

/-- I-II.96.2, ad 2. Aquinas interprets the new wine and old skins of Matthew 9 alongside Proverbs 30. Imposing the more demanding measure on an unprepared group can occasion contempt and worse conduct. The argument states that conditional risk. -/
theorem the_risk_of_contempt_under_an_unbearable_burden_explains_the_gradual_introduction_of_discipline
    {C : Type}
    (audience : C)
    (unprepared immediateDemand contempt worse : C → Prop)
    (capacity : unprepared audience)
    (strain : ∀ c, unprepared c → immediateDemand c → contempt c)
    (escalation : ∀ c, contempt c → worse c) :
    (immediateDemand audience → worse audience) ∧ (¬ worse audience → ¬ immediateDemand audience) := by
  have risk := fun demand => escalation audience (strain audience capacity demand)
  exact ⟨risk,fun avoid demand => avoid (risk demand)⟩

/-- I-II.96.2, arg. 3. The objection assumes full inheritance of the scope of prohibition whenever one law derives from the other. -/
theorem the_civil_law_would_have_to_repress_every_vice_if_its_derivation_preserved_every_prohibition_of_natural_law
    {A : Type}
    (vice naturalBan civilBan : A → Prop)
    (nature : ∀ a, vice a → naturalBan a)
    (inheritance : ∀ a, naturalBan a → civilBan a) :
    ∀ a, vice a → civilBan a := fun a h => inheritance a (nature a h)

/-- I-II.96.2, ad 3. Aquinas repeats Augustine’s distinction between civil toleration and the providential judgment. The earlier result on limited public capacity formally excludes extension to all vices. The competence that it does exercise remains identifiable. -/
theorem a_civil_law_can_rightly_leave_some_faults_unpunished_while_retaining_its_limited_participation_in_eternal_law
    {A : Type}
    (fault offense : A)
    (vice withinCapacity prohibited : A → Prop)
    (nature : vice fault)
    (limit : ¬ withinCapacity fault)
    (measure : ∀ a, prohibited a → withinCapacity a)
    (civicJudgment : prohibited offense) :
    (prohibited offense ∧ withinCapacity offense) ∧ ¬ (∀ a, vice a → prohibited a) := ⟨⟨civicJudgment,measure offense civicJudgment⟩,Aquinas.MoralForceOfLaw.civil_prohibition_need_not_cover_every_vice vice withinCapacity prohibited fault nature limit measure⟩

/-- I-II.96.2, s. c.. The Augustine passage concerns limited civil permission and divine judgment. Aquinas’s accompanying premise makes what providence judges in this sense a vice. -/
theorem a_deed_that_providence_judges_while_civil_law_leaves_it_unpunished_exhibits_a_vice_beyond_civil_prohibition
    {A : Type}
    (deed : A)
    (providentiallyJudged vice civillyPunished : A → Prop)
    (case : providentiallyJudged deed ∧ ¬ civillyPunished deed)
    (fault : ∀ a, providentiallyJudged a → vice a) :
    ∃ a, vice a ∧ ¬ civillyPunished a := ⟨deed,fault deed case.1,case.2⟩

/-- I-II.96.3, arg. 1. The objection transfers the scope of prohibition to the scope of commands about opposite acts. Even with that correspondence the witness defeats exhaustiveness at the level of acts. -/
theorem the_existence_of_some_unprohibited_vices_defeats_an_exhaustive_requirement_for_the_opposite_acts_only_if_each_pair_is_equally_regulated
    {A : Type}
    (vice : A)
    (contrary : A → A)
    (banned required : A → Prop)
    (case : ¬ banned vice)
    (symmetry : ∀ a, required (contrary a) → banned a) :
    ¬ required (contrary vice) := fun h => case (symmetry vice h)

/-- I-II.96.3, ad 1. The distinction concerns quantifier scope. One kind has a public and a private act, the former required and the latter beyond the prescription. The same logical distinction applies to forbidden acts. -/
theorem requiring_an_act_of_each_virtue_and_prohibiting_an_act_of_each_vice_do_not_require_regulation_of_every_act_of_a_kind
    {K A : Type}
    (kind : K)
    (publicAct privateAct : A)
    (ofKind : A → K → Prop)
    (prescribed : A → Prop)
    (members : ofKind publicAct kind ∧ ofKind privateAct kind)
    (law : prescribed publicAct ∧ ¬ prescribed privateAct) :
    (∃ a, ofKind a kind ∧ prescribed a) ∧ ¬ (∀ a, ofKind a kind → prescribed a) := ⟨⟨publicAct,members.1,law.1⟩,fun all => law.2 (all privateAct members.2)⟩

/-- I-II.96.3, arg. 2. The objection takes every virtuous act to have its fully virtuous manner already. It then treats already possessing the end as incompatible with what law prescribes on the way. -/
theorem excluding_acts_proceeding_from_perfect_virtue_from_immediate_command_does_not_settle_the_status_of_the_kind_of_deed
    {A : Type}
    (deed : A)
    (virtuous fromPerfectHabit commanded : A → Prop)
    (good : virtuous deed)
    (formation : ∀ a, virtuous a → fromPerfectHabit a)
    (objection : ∀ a, fromPerfectHabit a → ¬ commanded a) :
    ¬ commanded deed := objection deed (formation deed good)

/-- I-II.96.3, ad 2. Aquinas distinguishes doing a just act and doing it in the manner of a just agent. The first can be prescribed as something leading to the end. The second belongs to the end of the legislator’s formation. -/
theorem a_righteous_deed_can_fall_under_a_precept_before_the_agent_has_the_complete_manner_of_a_virtuous_person
    {A : Type}
    (beginner : A)
    (rightDeed commanded perfectedManner : A → Prop)
    (practice : rightDeed beginner)
    (precept : ∀ a, rightDeed a → commanded a)
    (learning : ¬ perfectedManner beginner) :
    (rightDeed beginner ∧ commanded beginner) ∧ ¬ (∀ a, commanded a → perfectedManner a) := by
  have h := precept beginner practice
  exact ⟨⟨practice,h⟩,fun all => learning (all beginner h)⟩

/-- I-II.96.3, arg. 3. The objector adduces private good. A single deed, assumed to have no relation to common welfare, defeats the universal claim about all deeds, without proving that a whole kind of virtue lies beyond regulation. -/
theorem a_particular_virtuous_deed_wholly_outside_the_common_good_would_escape_civil_command
    {A : Type}
    (deed : A)
    (virtuous concernsCommon commanded : A → Prop)
    (privateCase : virtuous deed ∧ ¬ concernsCommon deed)
    (purpose : ∀ a, commanded a → concernsCommon a) :
    ¬ (∀ a, virtuous a → commanded a) := fun all => privateCase.2 (purpose deed (all deed privateCase.1))

/-- I-II.96.3, ad 3. The reply points to the common good both immediately and through discipline. A virtue supplying even one act by either route fails to be wholly outside legislative reach. -/
theorem an_indirect_contribution_through_civic_formation_can_bring_an_act_of_a_virtue_within_the_laws_scope
    {K A : Type}
    (virtue : K)
    (deed : A)
    (ofKind : A → K → Prop)
    (directlyPublic formsCitizens relevant : A → Prop)
    (classification : ofKind deed virtue)
    (indirectCase : formsCitizens deed)
    (immediate : ∀ a, directlyPublic a → relevant a)
    (formation : ∀ a, formsCitizens a → relevant a) :
    ∃ a, ofKind a virtue ∧ relevant a := ⟨deed,classification,Aquinas.MoralForceOfLaw.human_law_reaches_virtue_through_the_common_good directlyPublic formsCitizens relevant deed (Or.inr indirectCase) immediate formation⟩

/-- I-II.96.3, s. c.. The Ethics V witness names acts belonging to several kinds of virtue. Applying the testimony to any two of the listed kinds makes the extent of the examples precise. -/
theorem aristotles_examples_of_courage_temperance_and_gentleness_supply_prescribed_acts_from_more_than_one_virtue
    {K A : Type}
    (courage gentleness : K)
    (strong mild : A)
    (kind : A → K)
    (prescribed : A → Prop)
    (examplesOfVirtue : kind strong = courage ∧ kind mild = gentleness)
    (different : courage ≠ gentleness)
    (aristotle : prescribed strong ∧ prescribed mild) :
    (prescribed strong ∧ prescribed mild) ∧ strong ≠ mild := ⟨aristotle,fun e => different (examplesOfVirtue.1.symm.trans ((congrArg kind e).trans examplesOfVirtue.2))⟩

end Aquinas.TheGeneralityOfCivilRulesPublicCapacityAndTheActsOfVirtue
