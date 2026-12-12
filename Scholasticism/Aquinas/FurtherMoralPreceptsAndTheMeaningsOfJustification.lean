import Scholasticism.Aquinas.KnowingChoosingAndTheCommandOfCharity

namespace Aquinas.FurtherMoralPreceptsAndTheMeaningsOfJustification

/-- I-II.100.11, arg. 1. Matthew 22 makes the law depend on love. The objection assumes that once the Ten Words expound love, no further precept can add instruction about its particulars. -/
theorem the_dependence_of_the_whole_law_on_love_would_make_further_moral_instruction_superfluous_only_if_the_ten_words_exhausted_every_explanation
    {P : Type}
    (additional : P)
    (servesLove fullyExpressedInTen needsFurtherFormulation : P → Prop)
    (endDatum : servesLove additional)
    (totality : ∀ p, servesLove p → fullyExpressedInTen p)
    (sufficient : ∀ p, fullyExpressedInTen p → ¬ needsFurtherFormulation p) :
    ¬ needsFurtherFormulation additional := sufficient additional (totality additional endDatum)

/-- I-II.100.11, ad 1. The Ten Words reach duties that are manifest. The additions reach less evident debts serving the same ends of loving God and neighbor. -/
theorem different_degrees_of_evidence_can_belong_to_duties_directed_to_the_same_love
    {P : Type}
    (neighbor elder : P)
    (servesLove clearDebt : P → Prop)
    (ends : servesLove neighbor ∧ servesLove elder)
    (evidence : clearDebt neighbor ∧ ¬ clearDebt elder) :
    (servesLove elder ∧ ¬ clearDebt elder) ∧ neighbor ≠ elder ∧ ¬ (∀ p, servesLove p → clearDebt p) := ⟨⟨ends.2,evidence.2⟩,fun e => evidence.2 (e ▸ evidence.1),fun all => evidence.2 (all elder ends.2)⟩

/-- I-II.100.11, arg. 2. The inference rests on the exhaustiveness of a division of determinations. In the reply Aquinas restricts this division to determinations owing their force to positive institution. -/
theorem the_objection_excludes_an_additional_moral_determination_by_assigning_every_determination_to_ceremony_or_judgment
    {P : Type}
    (candidate : P)
    (specific judicial ceremonial moral : P → Prop)
    (particular : specific candidate)
    (exhaustive : ∀ p, specific p → judicial p ∨ ceremonial p)
    (distinction : ∀ p, judicial p ∨ ceremonial p → ¬ moral p) :
    ¬ moral candidate := distinction candidate (exhaustive candidate particular)

/-- I-II.100.11, ad 2. Aquinas distinguishes sources of binding force for determinations. The degree of specificity does not distinguish a further moral duty from a ceremonial or judicial provision. -/
theorem a_specific_duty_can_have_force_by_natural_reason_before_legislation_while_an_instituted_observance_receives_its_force_by_enactment
    {P : Type}
    (naturalCase positiveCase : P)
    (determinate bindsBeforeEnactment : P → Prop)
    (particularity : determinate naturalCase ∧ determinate positiveCase)
    (nature : bindsBeforeEnactment naturalCase)
    (institution : ¬ bindsBeforeEnactment positiveCase) :
    (determinate naturalCase ∧ bindsBeforeEnactment naturalCase) ∧ (determinate positiveCase ∧ ¬ bindsBeforeEnactment positiveCase) ∧ ¬ (∀ p, determinate p → ¬ bindsBeforeEnactment p) := ⟨⟨particularity.1,nature⟩,⟨particularity.2,institution⟩,fun all => all naturalCase particularity.1 nature⟩

/-- I-II.100.11, arg. 3. The objector compares the place of chastity and liberality with the treatment of fortitude and sobriety. Common concern with virtue does not itself settle who should teach the duty. -/
theorem placing_liberality_and_mercy_directly_in_the_law_would_require_identical_treatment_of_every_virtue_only_under_uniform_explicit_treatment
    {V : Type}
    (liberality fortitude sobriety : V)
    (virtue directFormulation : V → Prop)
    (subjects : virtue liberality ∧ virtue fortitude ∧ virtue sobriety)
    (shown : directFormulation liberality)
    (uniform : ∀ x y, virtue x → directFormulation x → virtue y → directFormulation y) :
    directFormulation fortitude ∧ directFormulation sobriety := ⟨uniform liberality fortitude subjects.1 shown subjects.2.1,uniform liberality sobriety subjects.1 shown subjects.2.2⟩

/-- I-II.100.11, ad 3. Aquinas distinguishes virtues closely related to common life from instruction entrusted to an office. The examples give different agents and settings for moral direction. -/
theorem the_priestly_exhortation_in_deuteronomy_twenty_and_the_parental_admonition_in_twenty_one_exemplify_moral_instruction_through_different_offices
    {O D : Type}
    (priest parent : O)
    (courage sobriety : D)
    (teaches : O → D → Prop)
    (publicGathering household : D → Prop)
    (deuteronomyTwenty : teaches priest courage ∧ publicGathering courage)
    (deuteronomyTwentyOne : teaches parent sobriety ∧ household sobriety)
    (distinction : ¬ household courage) :
    (∃ d, teaches priest d ∧ publicGathering d) ∧ (∃ d, teaches parent d ∧ household d) ∧ courage ≠ sobriety := ⟨⟨courage,deuteronomyTwenty⟩,⟨sobriety,deuteronomyTwentyOne⟩,fun e => distinction (e.symm ▸ deuteronomyTwentyOne.2)⟩

/-- I-II.100.11, s. c.. The counterauthority reads Psalm 18:8 in terms of freedom from moral stain and conversion to God. A further precept serving those purposes fits the powers attributed to the law. -/
theorem the_psalms_two_effects_of_the_law_supply_a_reason_for_including_further_purifying_and_converting_precepts
    {P : Type}
    (further : P)
    (preservesFromFault converts fitsLaw : P → Prop)
    (addition : preservesFromFault further ∧ converts further)
    (psalm : ∀ p, preservesFromFault p → converts p → fitsLaw p) :
    fitsLaw further := psalm further addition.1 addition.2

inductive Addition where
  | divination | blasphemy | falseTeaching | ceremonialWorship | respectForElders | benefitingOthers | hatredOfBrother | injuryToNeighbor | sexualMisconduct | usury | unequalWeights | falseVerdict | lying | detraction
  deriving DecidableEq

def belongsUnder : Addition → Aquinas.MoralDecalogue.Command
  | .divination => .oneGod
  | .blasphemy => .divineName
  | .falseTeaching => .divineName
  | .ceremonialWorship => .sabbath
  | .respectForElders => .parents
  | .benefitingOthers => .parents
  | .hatredOfBrother => .life
  | .injuryToNeighbor => .life
  | .sexualMisconduct => .marriage
  | .usury => .property
  | .unequalWeights => .property
  | .falseVerdict => .testimony
  | .lying => .testimony
  | .detraction => .testimony

/-- I-II.100.11, co. Aquinas assigns determinations to the first eight commands and treats the two prohibitions of coveting as already general in their domain. The finite proof checks the stated assignments for the examples represented and their range. -/
theorem the_examples_attached_to_the_first_eight_commands_leave_the_last_two_prohibitions_of_desire_without_a_separate_addition :
    List.map belongsUnder [.divination, .blasphemy, .ceremonialWorship, .respectForElders, .hatredOfBrother, .sexualMisconduct, .usury, .falseVerdict] =
      [.oneGod, .divineName, .sabbath, .parents, .life, .marriage, .property, .testimony] ∧
    (∀ a, belongsUnder a ≠ .covetSpouse ∧ belongsUnder a ≠ .covetGoods) := by
  refine ⟨rfl, ?_⟩
  intro a
  cases a <;> decide

/-- I-II.100.12, arg. 1. The objection takes the doers in Romans 2:13 to be those fulfilling the law and concludes they are justified. A further reading of justified is needed to assign causal power to the law. -/
theorem the_doers_and_hearers_in_romans_give_justification_of_doers_without_yet_specifying_the_efficient_cause_of_their_justice
    {P : Type}
    (obedient : P)
    (fulfills doer calledJustified : P → Prop)
    (conduct : fulfills obedient)
    (meaning : ∀ p, fulfills p → doer p)
    (paul : ∀ p, doer p → calledJustified p) :
    doer obedient ∧ calledJustified obedient := ⟨meaning obedient conduct,paul obedient (meaning obedient conduct)⟩

/-- I-II.100.12, ad 1. Aquinas reads the term in Romans 2 here as the execution of justice. The proof distinguishes that truth from the further claim that the law confers the habit. -/
theorem interpreting_justification_as_doing_justice_in_romans_leaves_the_source_of_the_habit_a_separate_question
    {P : Type}
    (doer : P)
    (performsJust justifiedAsDoing habitFromLetter : P → Prop)
    (act : performsJust doer)
    (interpretation : ∀ p, performsJust p → justifiedAsDoing p)
    (grace : ¬ habitFromLetter doer) :
    justifiedAsDoing doer ∧ ¬ (∀ p, justifiedAsDoing p → habitFromLetter p) := ⟨interpretation doer act,fun all => grace (all doer (interpretation doer act))⟩

/-- I-II.100.12, arg. 2. The objection reads Leviticus 18:5 as promising the life of the spirit. That interpretation forms a separate premise. -/
theorem leviticuss_promise_of_life_proves_spiritual_justice_only_if_life_in_the_ordinances_is_read_as_spiritual_life
    {P : Type}
    (observer : P)
    (keeps livesInThem spiritualLife just : P → Prop)
    (obedience : keeps observer)
    (leviticus : ∀ p, keeps p → livesInThem p)
    (reading : ∀ p, livesInThem p → spiritualLife p)
    (lifeOfJustice : ∀ p, spiritualLife p → just p) :
    just observer := lifeOfJustice observer (reading observer (leviticus observer obedience))

/-- I-II.100.12, ad 2. Aquinas reads the verse through its juridical condition and associates that reading with Galatians 3. The conclusion concerns avoiding a temporal penalty upon observance. -/
theorem the_life_promised_in_leviticus_can_be_read_as_exemption_from_the_laws_penalty_without_inference_to_infused_justice
    {P : Type}
    (observer : P)
    (obeys incursPenalty lifeInThisSense : P → Prop)
    (obedience : obeys observer)
    (sanction : ∀ p, incursPenalty p → ¬ obeys p)
    (reading : ∀ p, ¬ incursPenalty p → lifeInThisSense p) :
    ¬ incursPenalty observer ∧ lifeInThisSense observer := by
  have n := fun h => sanction observer h obedience
  exact ⟨n,reading observer n⟩

/-- I-II.100.12, arg. 3. From the effective production of a kind of justice under human law the objector infers an effect of divine law. A comparison of efficacy carries over only the specified effect. -/
theorem an_a_fortiori_argument_from_the_human_laws_effect_requires_the_same_sense_of_justification_on_both_sides
    {L G : Type}
    (human divine : L)
    (effect : G)
    (stronger : L → L → Prop)
    (produces : L → G → Prop)
    (ordering : stronger divine human)
    (humanEffect : produces human effect)
    (inference : ∀ x y g, stronger x y → produces y g → produces x g) :
    produces divine effect := inference divine human effect ordering humanEffect

/-- I-II.100.12, ad 3. Aquinas restricts the human-law case to acquired justice. A distinct condition concerns infused justice, whose source is divine grace. -/
theorem the_acquired_justice_of_civic_habituation_and_the_infused_justice_at_issue_before_god_do_not_have_the_same_source
    {G : Type}
    (acquired infused : G)
    (proceedsFromPractice giftOfGrace : G → Prop)
    (habit : proceedsFromPractice acquired)
    (infusedSource : giftOfGrace infused)
    (limitation : ¬ proceedsFromPractice infused) :
    (proceedsFromPractice acquired ∧ giftOfGrace infused) ∧ acquired ≠ infused ∧ ¬ (∀ g, giftOfGrace g → proceedsFromPractice g) := ⟨⟨habit,infusedSource⟩,fun e => limitation (e ▸ habit),fun all => limitation (all infused infusedSource)⟩

/-- I-II.100.12, s. c.. Augustine, On the Spirit and the Letter 14.24, compares 2 Corinthians 3 with Romans 7 to include the moral prohibition of coveting. A single such command defeats the restriction of the letter to ceremonial ordinances. -/
theorem the_prohibition_of_coveting_in_the_stone_tables_places_a_moral_command_within_pauls_letter_under_augustines_reading
    {P : Type}
    (coveting : P)
    (inTables letter moral ceremonialOnly : P → Prop)
    (decalogue : inTables coveting ∧ moral coveting)
    (paulineText : ∀ p, inTables p → letter p)
    (distinction : ∀ p, moral p → ¬ ceremonialOnly p) :
    (letter coveting ∧ moral coveting) ∧ ¬ (∀ p, letter p → ceremonialOnly p) := by
  have h := paulineText coveting decalogue.1
  exact ⟨⟨h,decalogue.2⟩,fun all => distinction coveting decalogue.2 (all coveting h)⟩

/-- I-II.100.12, co.. The analogy with healthy signs, preserving causes and the possessor of health separates senses of justification. The proof combines the previously derived limit on causal justification with the two derivative senses of signification and disposition. -/
theorem a_precept_can_anticipate_christs_grace_direct_just_action_and_prepare_its_observer_without_conveying_infused_justice_by_its_own_power
    {P : Type}
    (precept : P)
    (prescribes directs confersGrace causesInfused signifies disposes : P → Prop)
    (content : prescribes precept)
    (justice : ∀ p, prescribes p → directs p)
    (limitation : ¬ confersGrace precept)
    (efficient : ∀ p, causesInfused p → confersGrace p)
    (prophetic : signifies precept)
    (preparation : disposes precept) :
    (directs precept ∧ signifies precept ∧ disposes precept ∧ ¬ causesInfused precept) ∧ ¬ (∀ p, signifies p → disposes p → causesInfused p) := by
  have distinction := Aquinas.MoralDecalogue.doing_what_is_just_differs_from_being_made_just prescribes directs confersGrace causesInfused precept content justice limitation efficient
  exact ⟨⟨distinction.1,prophetic,preparation,distinction.2⟩,fun all => distinction.2 (all precept prophetic preparation)⟩

end Aquinas.FurtherMoralPreceptsAndTheMeaningsOfJustification
