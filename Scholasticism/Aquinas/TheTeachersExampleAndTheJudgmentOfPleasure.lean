import Scholasticism.Aquinas.MoralDelightValue
import Scholasticism.Aquinas.Paradise
import Scholasticism.Lombard.MaritalOfficeAndPresentConsentArguments

namespace Aquinas.TheTeachersExampleAndTheJudgmentOfPleasure

/-- I-II.34.1 s.c., co. The psalm's divine command supplies an eligible
delight. A second route classifies rest in an operation conformed to reason. -/
theorem the_command_to_delight_in_the_lord_and_rest_in_a_virtuous_act_exclude_universal_condemnation
    {A G : Type} (praise act : A) (virtue : G) (enjoined pleasure bad : A → Prop)
    (rests : A → G → Prop) (conforms : G → Prop) (good : A → Prop)
    (psalm : enjoined praise ∧ pleasure praise) (divine : ∀ a, enjoined a → ¬ bad a)
    (rightAct : rests act virtue) (order : conforms virtue)
    (criterion : ∀ a g, rests a g → conforms g → good a) :
    (∃ a, pleasure a ∧ ¬ bad a) ∧ (∃ a, good a) ∧ ¬ (∀ a, pleasure a → bad a) := by
  have allowed := divine praise psalm.1
  have right := MoralDelightValue.good_delight_in_a_virtuous_operation rests conforms good
    act virtue rightAct order criterion
  exact ⟨⟨praise,psalm.2,allowed⟩,right,fun law => allowed (law praise psalm.2)⟩

/-- I-II.34.1 co. The teacher's necessary participation in sensible
pleasures can defeat the credibility of an indiscriminate prohibition.
That fact alone does not establish how all pleasures should be valued. -/
theorem the_teachers_visible_example_can_conflict_with_a_blanket_rule_even_when_restraint_is_the_aim
    {A : Type} (enjoyed prescribedAgainst followed : A → Prop)
    (life : ∃ a, enjoyed a) (blanket : ∀ a, enjoyed a → prescribedAgainst a)
    (imitation : ∀ a, enjoyed a → followed a) :
    (∃ a, prescribedAgainst a ∧ followed a) ∧ ¬ (∀ a, prescribedAgainst a → ¬ followed a) := by
  obtain ⟨a,seen⟩ := life
  exact ⟨⟨a,blanket a seen,imitation a seen⟩,fun obey => obey a (blanket a seen) (imitation a seen)⟩

/-- I-II.34.1 arg. 1 and ad 1. A suspension of reasoning can occur in
sleep chosen at the right time. The same logical distinction prevents
an inference from lack of prophetic activity to sin in a lawful union. -/
theorem a_temporary_interruption_of_reason_or_prophetic_activity_does_not_of_itself_establish_fault :
    ∃ (proper interrupted prophesies sinful : Bool → Prop),
      (proper false ∧ interrupted false ∧ ¬ sinful false) ∧
      (proper true ∧ ¬ prophesies true ∧ ¬ sinful true) ∧
      ¬ (∀ a, interrupted a → sinful a) ∧ ¬ (∀ a, ¬ prophesies a → sinful a) := by
  refine ⟨fun _ => True,fun a => a = false,fun _ => False,fun _ => False,
    ⟨trivial,rfl,id⟩,⟨trivial,id,id⟩,?_,?_⟩
  · exact fun law => law false rfl
  · exact fun law => law true id

/-- I-II.34.1 ad 1. The natural office in innocence, the disorder
of desire and the later remedial purpose are three distinct predicates.
The reading uses both Aquinas I.98.2 and Lombard IV.26. -/
theorem the_original_good_of_the_marital_office_can_be_affirmed_without_assigning_disorder_to_its_exercise
    {T : Type} (eden later : T) (office remedy corruption good generation ordered disorder : T → Prop)
    (beginning : office eden) (innocence : ¬ corruption eden)
    (remedial : ∀ t, remedy t → corruption t) (afterward : remedy later)
    (goodness : ∀ t, office t → good t) (originalAct : generation eden) (integrity : ordered eden)
    (measure : ∀ t, ordered t → ¬ disorder t) :
    (good eden ∧ ¬ remedy eden ∧ remedy later) ∧ (generation eden ∧ ¬ disorder eden) ∧
      ¬ (∀ t, generation t → disorder t) := by
  have ends := Lombard.the_goodness_of_the_original_marital_office_can_precede_its_later_remedial_use
    eden later office remedy corruption good beginning innocence remedial afterward goodness
  have act := Prima.generation_by_the_natural_act_does_not_require_unordered_desire
    T eden generation ordered disorder originalAct integrity measure
  exact ⟨ends,act,fun law => act.2 (law eden act.1)⟩

/-- I-II.34.1 arg. 2, ad 2. Rejecting an excessive pleasure and sharing
a fitting natural pleasure with a child are compatible for a temperate person. -/
theorem the_temperate_person_may_share_the_childs_fitting_pleasure_and_refuse_a_different_excess :
    ∃ (childSeeks fitting excessive adultAccepts : Bool → Prop),
      (childSeeks false ∧ fitting false ∧ adultAccepts false) ∧
      (excessive true ∧ ¬ adultAccepts true) ∧ ¬ (∀ a, childSeeks a → ¬ adultAccepts a) := by
  refine ⟨fun _ => True,fun a => a = false,fun a => a = true,fun a => a = false,
    ⟨trivial,rfl,rfl⟩,⟨rfl,by decide⟩,?_⟩
  exact fun law => law false trivial rfl

/-- I-II.34.1 arg. 3, ad 3. Some external products are made for
pleasure, while a good immanent act need not be a product of art. -/
theorem cooking_for_pleasure_and_delighting_in_a_good_choice_defeat_two_premises_about_art :
    ∃ (external madeByArt good pleases : Bool → Prop),
      (external true ∧ madeByArt true ∧ pleases true) ∧
      (¬ external false ∧ good false ∧ pleases false ∧ ¬ madeByArt false) ∧
      ¬ (∀ a, madeByArt a → ¬ pleases a) ∧ ¬ (∀ a, good a → madeByArt a) := by
  refine ⟨fun a => a = true,fun a => a = true,fun _ => True,fun _ => True,
    ⟨rfl,rfl,trivial⟩,⟨by decide,trivial,trivial,by decide⟩,?_,?_⟩
  · exact fun law => law true rfl trivial
  · exact fun law => (by decide : false ≠ true) (law false trivial)

/-- I-II.34.2 co., ad 1. Retain two reasons for calling something good
for this person: a real suitability in a particular state and an estimate
with no real suitability. Neither entails goodness without qualification. -/
theorem conditional_suitability_differs_from_a_mistaken_estimate_of_suitability
    {A G : Type} (act : A) (mistaken : G) (rests : A → G → Prop) (seems fits : G → Prop)
    (good : A → Prop) (appraisal : seems mistaken) (error : ¬ fits mistaken) (atRest : rests act mistaken)
    (criterion : ∀ a g, good a → rests a g → fits g) :
    (seems mistaken ∧ ¬ good act) ∧ ∃ (fitsHere appears ordinarilyFits : Bool → Prop),
      (fitsHere false ∧ appears false ∧ ¬ ordinarilyFits false) ∧
      (¬ fitsHere true ∧ appears true ∧ ¬ ordinarilyFits true) := by
  have wrong := MoralDelightValue.apparent_good_does_not_ensure_unqualified_goodness
    rests seems fits good act mistaken appraisal error atRest criterion
  exact ⟨wrong,fun a => a = false,fun _ => True,fun _ => False,
    ⟨rfl,trivial,id⟩,⟨by decide,trivial,id⟩⟩

/-- I-II.34.2 s.c. Proverbs 2:14 supplies the instance of rejoicing
in wrongdoing. A distinct normative premise specifies what that
rejoicing inherits from its object. -/
theorem proverbs_supplies_a_counterexample_to_unqualified_goodness_when_joy_takes_wrongdoing_as_its_object
    {A : Type} (rejoices wrong delights good : A → Prop)
    (proverbs : ∃ a, wrong a ∧ rejoices a) (joy : ∀ a, rejoices a → delights a)
    (object : ∀ a, wrong a → rejoices a → ¬ good a) :
    (∃ a, delights a ∧ ¬ good a) ∧ ¬ (∀ a, delights a → good a) := by
  obtain ⟨a,bad,welcome⟩ := proverbs
  have verdict := object a bad welcome
  exact ⟨⟨a,joy a welcome,verdict⟩,fun all => verdict (all a (joy a welcome))⟩

/-- I-II.34.2 arg. 1-2, ad 1-2. Reason supplies the classification of
the worthy and the useful; an end that satisfies appetite may be wrongly
chosen even if the person seeks nothing further through it. -/
theorem seeking_a_pleasant_end_for_itself_does_not_supply_the_rational_criterion_of_a_worthy_end :
    ∃ (desiredAsEnd pleasant worthy useful right : Bool → Prop),
      (∀ a, worthy a ∨ useful a → right a) ∧
      (desiredAsEnd false ∧ pleasant false ∧ ¬ right false) ∧
      (worthy true ∧ right true) ∧ ¬ (∀ a, desiredAsEnd a → right a) := by
  refine ⟨fun _ => True,fun _ => True,fun a => a = true,fun a => a = true,fun a => a = true,
    fun _ h => h.elim id id,⟨trivial,trivial,by decide⟩,⟨rfl,rfl⟩,?_⟩
  exact fun law => (by decide : false ≠ true) (law false trivial)

/-- I-II.34.2 arg. 3, ad 3. The desire for some pleasure in every
agent has a different quantifier order from goodness of every pleasure. -/
theorem every_agent_can_seek_some_pleasure_even_though_a_pleasure_is_wrong :
    ∃ (seeks : Bool → Bool → Prop) (pleasant right : Bool → Prop),
      (∀ p, ∃ a, seeks p a ∧ pleasant a) ∧ (∃ a, pleasant a ∧ ¬ right a) ∧
      ¬ (∀ a, pleasant a → right a) := by
  refine ⟨fun p a => p = a,fun _ => True,fun a => a = true,
    fun p => ⟨p,rfl,trivial⟩,⟨false,trivial,by decide⟩,?_⟩
  exact fun law => (by decide : false ≠ true) (law false trivial)

/-- I-II.34.2 co. Epicurus' own practical comparison can recommend
forgoing one pleasure because of later pain while still treating its
immediate pleasantness as good of its kind. -/
theorem regarding_each_pleasure_as_a_natural_good_does_not_commit_epicurus_to_choosing_each_one :
    ∃ (pleasant naturallyGood costly chosen : Bool → Prop),
      (∀ a, pleasant a → naturallyGood a) ∧
      (pleasant false ∧ costly false ∧ ¬ chosen false) ∧
      (pleasant true ∧ ¬ costly true ∧ chosen true) ∧ ¬ (∀ a, pleasant a → chosen a) := by
  refine ⟨fun _ => True,fun _ => True,fun a => a = false,fun a => a = true,
    fun _ _ => trivial,⟨trivial,rfl,by decide⟩,⟨trivial,by decide,rfl⟩,?_⟩
  exact fun law => (by decide : false ≠ true) (law false trivial)

/-- I-II.34.1 co. The act has a moral quality before the affective
responses to it are classified. Transfer that quality to the desire
for the act and, by an explicit stronger attachment principle, to
the enjoyment accompanying its exercise. -/
theorem desire_before_an_act_and_pleasure_in_its_exercise_can_inherit_distinct_moral_qualities
    {A R : Type} (virtuous vicious : A) (anticipates enjoys : A → R)
    (ordered opposed : A → Prop) (right wrong : R → Prop)
    (fitting : ordered virtuous) (unfitting : opposed vicious)
    (desireGood : ∀ a, ordered a → right (anticipates a))
    (desireBad : ∀ a, opposed a → wrong (anticipates a))
    (closerGood : ∀ a, ordered a → right (anticipates a) → right (enjoys a))
    (closerBad : ∀ a, opposed a → wrong (anticipates a) → wrong (enjoys a)) :
    (right (anticipates virtuous) ∧ right (enjoys virtuous)) ∧
    (wrong (anticipates vicious) ∧ wrong (enjoys vicious)) := by
  have goodDesire := desireGood virtuous fitting
  have badDesire := desireBad vicious unfitting
  exact ⟨⟨goodDesire, closerGood virtuous fitting goodDesire⟩,
    ⟨badDesire, closerBad vicious unfitting badDesire⟩⟩

/-- I-II.34.1 co. A person can rejoice in the exercise of a choice
opposed to right reason. The moral rule about rest in such an object
and the incompatibility of fault with unqualified goodness are explicit. -/
theorem rejoicing_in_a_choice_opposed_to_right_reason_can_exclude_unqualified_goodness
    {A : Type} (opposed rejoices rests disordered good : A → Prop)
    (enjoyment : ∀ a, rejoices a → rests a)
    (measure : ∀ a, opposed a → rests a → disordered a)
    (exclusion : ∀ a, disordered a → ¬ good a) :
    ∀ a, opposed a → rejoices a → ¬ good a :=
  fun a bad joy => exclusion a (measure a bad (enjoyment a joy))

/-- I-II.34.2 s.c. Applying the preceding moral rule to the instance
of rejoicing in evil in Proverbs yields an instance of an evil pleasure. -/
theorem the_moral_rule_about_rest_and_the_case_in_proverbs_jointly_refute_universal_goodness
    {A : Type} (opposed rejoices rests disordered good pleasant : A → Prop)
    (proverbs : ∃ a, opposed a ∧ rejoices a) (pleasure : ∀ a, rejoices a → pleasant a)
    (enjoyment : ∀ a, rejoices a → rests a) (measure : ∀ a, opposed a → rests a → disordered a)
    (exclusion : ∀ a, disordered a → ¬ good a) :
    (∃ a, pleasant a ∧ ¬ good a) ∧ ¬ (∀ a, pleasant a → good a) := by
  have rule := rejoicing_in_a_choice_opposed_to_right_reason_can_exclude_unqualified_goodness
    opposed rejoices rests disordered good enjoyment measure exclusion
  exact proverbs_supplies_a_counterexample_to_unqualified_goodness_when_joy_takes_wrongdoing_as_its_object
    rejoices opposed pleasant good proverbs pleasure rule

end Aquinas.TheTeachersExampleAndTheJudgmentOfPleasure
