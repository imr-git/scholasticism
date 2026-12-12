import Scholasticism.Aquinas.TheBeneficiariesOfPraiseAndTheEndOfSongDisputed
import Scholasticism.Aquinas.SuperstitionAndMeasure
import Scholasticism.Aquinas.MoralGoodness

namespace Aquinas.EtymologyDueCircumstancesAndMultipleFailuresDisputed

/-- II-II.92.1, arg. 1. The objection takes the occurrence of religion in the gloss’s description of superstition as literal membership in the virtue. Names used by analogy would invalidate that step. -/
theorem the_gloss_on_colossians_excludes_opposition_only_if_its_use_of_religion_is_univocal
    {A : Type}
    (calledReligion virtuousReligion opposedToReligion : A → Prop)
    (improperPractice : A)
    (gloss : calledReligion improperPractice)
    (univocity : ∀ a, calledReligion a → virtuousReligion a)
    (exclusion : ∀ a, virtuousReligion a → ¬ opposedToReligion a) :
    ¬ opposedToReligion improperPractice := exclusion improperPractice (univocity improperPractice gloss)

/-- II-II.92.1, arg. 2. Isidore’s account of Cicero supplies the occasion for a name. If a fitting act can have the same intention, that intention alone cannot identify every act so described as a vice. -/
theorem praying_for_the_survival_of_ones_children_does_not_by_itself_settle_the_moral_kind_of_the_prayer
    {A : Type}
    (seeksSurvivalOfChildren fitting superstitious : A → Prop)
    (prayer : A)
    (etymology : seeksSurvivalOfChildren prayer)
    (dueManner : fitting prayer)
    (distinction : ∀ a, fitting a → ¬ superstitious a) :
    ¬ (∀ a, seeksSurvivalOfChildren a → superstitious a) := fun h => distinction prayer dueManner (h prayer etymology)

/-- II-II.92.1, arg. 3. Aquinas grants the impossibility of returning more than one owes God absolutely. A universal equation between excess and amount would make even an error in recipient impossible. -/
theorem the_objection_treats_every_excess_of_worship_as_an_excess_in_the_amount_of_the_divine_return
    {A : Type}
    (excessiveAmount proportionalExcess : A → Prop)
    (debt : ∀ a, ¬ excessiveAmount a)
    (identification : ∀ a, proportionalExcess a → excessiveAmount a) :
    ¬ (∃ a, proportionalExcess a) := fun ⟨a, h⟩ => debt a (identification a h)

/-- II-II.92.1, s. c.. The contrary reads Augustine’s image of the first string as excluding superstition under the rule of worship of the one God. It supplies an incompatibility under that description. -/
theorem augustines_first_string_relates_worship_of_the_one_god_to_the_exclusion_of_superstition
    {A : Type}
    (observesFirstCommandment befittingReligion superstitious : A → Prop)
    (oneGod : ∀ a, befittingReligion a → observesFirstCommandment a)
    (augustine : ∀ a, observesFirstCommandment a → ¬ superstitious a) :
    ¬ (∃ a, befittingReligion a ∧ superstitious a) := fun ⟨a, religion, superstition⟩ => augustine a (oneGod a religion) superstition

/-- II-II.92.1, ad 1. Aquinas uses the good thief and the transferred use of prudence for cunning to distinguish qualified names from names of virtue in their proper senses. -/
theorem the_good_thief_illustrates_predication_by_skill_without_moral_approval
    {P : Type}
    (goodAtPractice morallyGoodInPractice : P → Prop)
    (thief : P)
    (skill : goodAtPractice thief)
    (vice : ¬ morallyGoodInPractice thief) :
    ¬ (∀ p, goodAtPractice p → morallyGoodInPractice p) := fun h => vice (h thief skill)

/-- II-II.92.1, ad 2. Aquinas’s etymological illustration argues that if hurting the foot defined a stone, iron that hurts the foot would be a stone. The counterexample concerns the inference from etymology to extension. -/
theorem iron_is_a_counterexample_to_reading_the_proposed_origin_of_lapis_as_its_definition
    {G : Type}
    (canHurtFoot isStone : G → Prop)
    (iron : G)
    (injures : canHurtFoot iron)
    (distinction : ¬ isStone iron) :
    ¬ (∀ g, canHurtFoot g ↔ isStone g) := fun h => distinction ((h iron).1 injures)

/-- II-II.92.1, ad 3. The reply distinguishes absolute quantity from due proportion. Instantiating the Prima Secundae argument shows why a fitting object does not suffice when the manner of offering fails a required condition. -/
theorem a_due_liturgical_circumstance_can_be_missing_even_where_the_object_of_worship_is_fitting
    {A C : Type}
    (fitsObject entirelyGood : A → Prop)
    (required observed : A → C → Prop)
    (worship : A)
    (dueManner : C)
    (objectFit : fitsObject worship)
    (requirement : required worship dueManner)
    (omission : ¬ observed worship dueManner)
    (fullness : ∀ a c, entirelyGood a → required a c → observed a c) :
    fitsObject worship ∧ ¬ entirelyGood worship := Aquinas.MoralGoodness.circumstance_can_spoil_an_objectively_fitting_act fitsObject entirelyGood required observed worship dueManner objectFit requirement omission fullness

/-- II-II.92.2, arg. 1. The objection invokes the Topics on opposed terms and assumes a one-to-one correspondence of species. A single correct measure with two distinct forms of violation tests that assumption. -/
theorem a_single_positive_virtue_need_not_have_only_one_opposing_defect
    {V D : Type}
    (opposedTo : D → V → Prop)
    (religion : V)
    (improperManner wrongRecipient : D)
    (one : opposedTo improperManner religion)
    (two : opposedTo wrongRecipient religion)
    (difference : improperManner ≠ wrongRecipient) :
    ¬ (∀ d e, opposedTo d religion → opposedTo e religion → d = e) := fun h => difference (h improperManner wrongRecipient one two)

/-- II-II.92.2, arg. 2. The objection restricts opposed practices to acts immediately directed to God. The argument requires a premise that opposing religion never changes the intended recipient. -/
theorem the_objection_from_a_common_subject_excludes_other_objects_only_if_all_opposition_preserves_the_immediate_addressee
    {A : Type}
    (opposedToReligion directedToGodImmediately : A → Prop)
    (misplacedAppeal : A)
    (otherAddressee : ¬ directedToGodImmediately misplacedAppeal)
    (commonSubject : ∀ a, opposedToReligion a → directedToGodImmediately a) :
    ¬ opposedToReligion misplacedAppeal := fun h => otherAddressee (commonSubject misplacedAppeal h)

/-- II-II.92.2, arg. 3. The objection invokes the gloss on Colossians. To infer another species it must exclude identification of the named case with an existing species. -/
theorem a_glosss_label_for_feigned_religion_does_not_alone_supply_an_additional_species
    {K : Type}
    (feignedName improperManner : K)
    (recognizedKind : K → Prop)
    (gloss : recognizedKind feignedName)
    (interpretation : feignedName = improperManner) :
    recognizedKind improperManner ∧ ¬ (feignedName ≠ improperManner) := ⟨interpretation ▸ gloss, fun h => h interpretation⟩

/-- II-II.92.2, s. c.. The contrary appeals to Augustine’s Christian Doctrine. Exhibiting distinct instances with different identifying ends suffices to exclude an identification of the two kinds. -/
theorem augustines_classification_contains_distinct_cases_under_the_general_heading
    {A G : Type}
    (endOf : A → G)
    (devotion consultation : A)
    (honor instruction : G)
    (first : endOf devotion = honor)
    (second : endOf consultation = instruction)
    (goals : honor ≠ instruction) :
    devotion ≠ consultation := fun h => goals (first.symm.trans ((congrArg endOf h).trans second))

/-- II-II.92.2, ad 1. Both the recipient and the manner enter the integrity condition. -/
def integralWorship (recipientFits mannerFits : Bool) : Bool :=
  recipientFits && mannerFits

theorem one_integral_good_can_fail_independently_in_its_recipient_or_in_its_manner :
    integralWorship true true = true ∧
      integralWorship false true = false ∧ integralWorship true false = false ∧
      (false, true) ≠ (true, false) := by decide

/-- II-II.92.2, ad 2. Aquinas assigns divination and some observances to this heading insofar as his account supposes reliance on powers and agreements he regards as illicit. Simply concerning a human event supplies no such ground. -/
theorem the_classification_attaches_to_the_source_assumed_for_a_practice_and_not_to_the_human_event_considered_alone
    {A : Type}
    (concernsHumanEvent reliesOnCondemnedSource fallsUnderThisBranch : A → Prop)
    (ordinaryInquiry : A)
    (humanSubject : concernsHumanEvent ordinaryInquiry)
    (ordinary : ¬ reliesOnCondemnedSource ordinaryInquiry)
    (scope : ∀ a, fallsUnderThisBranch a → reliesOnCondemnedSource a) :
    ∃ a, concernsHumanEvent a ∧ ¬ fallsUnderThisBranch a := ⟨ordinaryInquiry, humanSubject, fun h => ordinary (scope ordinaryInquiry h)⟩

/-- II-II.92.2, ad 3. Aquinas reads the gloss as referring to a human tradition presented under the title of religion. Within his classification this is a manner of worship directed to God, already covered by a prior branch. -/
theorem a_practice_called_feigned_religion_can_fall_within_the_preexisting_class_of_an_improper_manner
    {A : Type}
    (feignedInGloss directedToGod improperManner : A → Prop)
    (practice : A)
    (gloss : feignedInGloss practice)
    (exegesis : ∀ a, feignedInGloss a → directedToGod a ∧ improperManner a) :
    ∃ a, feignedInGloss a ∧ directedToGod a ∧ improperManner a := ⟨practice, gloss, exegesis practice gloss⟩

end Aquinas.EtymologyDueCircumstancesAndMultipleFailuresDisputed
