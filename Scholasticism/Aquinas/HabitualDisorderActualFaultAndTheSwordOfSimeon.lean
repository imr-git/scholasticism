import Scholasticism.Lombard.SanctificationAndDivineAgencyArguments
import Scholasticism.Aquinas.SinDisorderedAppetiteAndPrivativeIgnorance
import Scholasticism.Aquinas.TheTimeAndSubjectOfTheVirginsSanctification

namespace Aquinas.HabitualDisorderActualFaultAndTheSwordOfSimeon

/-- III.27.3, arg. 1. The objection appeals to the common origin of bodily mortality and the disorder of lower appetites. To infer the latter from the former it requires a rule for the joint persistence of the penalties. -/
theorem the_persistence_of_bodily_penalties_implies_persistence_of_the_fomes_if_all_penalties_of_the_fall_remain_together
    {D P : Type}
    (death fomes : D)
    (mary : P)
    (penalty : D → Prop)
    (bears : P → D → Prop)
    (origin : penalty death ∧ penalty fomes)
    (mortality : bears mary death)
    (commonFate : ∀ p a b, penalty a → penalty b → bears p a → bears p b) :
    bears mary fomes := commonFate mary death fomes origin.1 origin.2 mortality

/-- III.27.3, ad 1. III.15 distinguishes a sensitive appetite obedient to reason from the body’s exposure to suffering. Applied to the Son as exemplar, it breaks the proposed inference from passibility in a person to an unruly appetite in that person. -/
theorem the_passible_body_of_the_son_provides_a_comparison_for_mortality_without_an_unruly_appetite
    {M : Type}
    (appetite body : M)
    (underReason obeys passible rebellious : M → Prop)
    (sensitive : underReason appetite)
    (order : ∀ m, underReason m → obeys m)
    (physical : passible body ∧ ¬ underReason body)
    (discipline : ∀ m, obeys m → ¬ rebellious m) :
    (passible body ∧ ¬ rebellious appetite) ∧ appetite ≠ body := by
  have contrast := Aquinas.SinDisorderedAppetiteAndPrivativeIgnorance.natural_obedience_of_sensitive_appetite_to_reason_differs_from_the_bodys_exposure_to_suffering appetite body underReason obeys passible sensitive order physical
  exact ⟨⟨contrast.1.2,discipline appetite contrast.1.1⟩,contrast.2⟩

/-- III.27.3, arg. 2. The thorn in Paul’s flesh occasions a perfection of virtue. The argument for Mary requires the stronger condition that virtue must always have this occasion. -/
theorem pauls_strength_perfected_in_weakness_supports_the_retention_of_weakness_if_its_opportunity_is_always_required_for_perfection
    {P : Type}
    (paul mary : P)
    (occasion perfected : P → Prop)
    (apostle : occasion paul ∧ perfected paul)
    (grace : perfected mary)
    (generalization : ∀ p q, occasion p → perfected p → perfected q → occasion q) :
    occasion mary := generalization paul mary apostle.1 apostle.2 grace

/-- III.27.3, ad 2. Perfect virtue in Mary is traced to abundant grace. An instance in which that grace suffices without the weakness rebuts the proposed necessary condition while preserving Paul’s account of his own case. -/
theorem an_occasion_of_virtue_in_paul_need_not_be_a_necessary_cause_of_virtue_in_mary
    {P : Type}
    (paul mary : P)
    (weak abundant perfect : P → Prop)
    (apostle : weak paul ∧ perfect paul)
    (gift : abundant mary)
    (sufficient : ∀ p, abundant p → perfect p)
    (difference : ¬ weak mary) :
    (weak paul ∧ perfect paul) ∧ (perfect mary ∧ ¬ weak mary) ∧ ¬ (∀ p, perfect p → weak p) := ⟨apostle,⟨sufficient mary gift,difference⟩,fun all => difference (all mary (sufficient mary gift))⟩

/-- III.27.3, arg. 3. Damascene describes a purification before Christ’s conception. Once actual fault is excluded, the objection makes the continuing fomes follow from an exhaustive account of what any purification removes. -/
theorem the_inference_from_damascenes_later_purgation_depends_on_exhausting_its_objects_by_fault_and_the_fomes
    {P : Type}
    (mary : P)
    (purified actualFault hasFomes : P → Prop)
    (damascene : purified mary)
    (augustine : ¬ actualFault mary)
    (alternatives : ∀ p, purified p → actualFault p ∨ hasFomes p) :
    hasFomes mary := (alternatives mary damascene).resolve_left augustine

/-- III.27.3, ad 3. Aquinas compares a preparatory elevation of Mary’s mind with Dionysian purification of angels, who lack impurity. He assigns complete removal to the conception accomplished by the Spirit. -/
theorem an_angel_purified_without_moral_impurity_distinguishes_a_preparation_of_the_mind_from_removal_of_the_fomes
    {E : Type}
    (angelic preparation conception : E)
    (purifies gathersMind removesFault removesFomes : E → Prop)
    (angel : purifies angelic ∧ ¬ removesFault angelic)
    (inward : gathersMind preparation)
    (preparationRule : ∀ e, gathersMind e → purifies e)
    (later : removesFomes conception) :
    (purifies preparation ∧ removesFomes conception) ∧ ¬ (∀ e, purifies e → removesFault e) := ⟨⟨preparationRule preparation inward,later⟩,fun all => angel.2 (all angelic angel.1)⟩

/-- III.27.3, s. c.. The counterargument assigns the spotless beloved of the Canticle to Mary and includes the habitual disorder under a stain of the flesh. These are separate interpretive steps. -/
theorem the_song_of_songs_excludes_a_fomes_counted_as_a_stain_under_its_marian_application
    {P : Type}
    (mary : P)
    (spotlessBeloved stained hasFomes : P → Prop)
    (identification : spotlessBeloved mary)
    (canticle : ∀ p, spotlessBeloved p → ¬ stained p)
    (application : ∀ p, hasFomes p → stained p) :
    ¬ hasFomes mary := fun h => canticle mary identification (application mary h)

/-- III.27.4, arg. 1. The objector combines the persistence of the disposition with the characterization of its spontaneous motion as a light offense. The elicitation of the motion is the premise in dispute. -/
theorem the_retained_fomes_implies_a_venial_fault_only_if_it_issues_in_a_motion_anticipating_reason
    {P : Type}
    (mary : P)
    (habit motion venial : P → Prop)
    (remainder : habit mary)
    (elicited : ∀ p, habit p → motion p)
    (evaluation : ∀ p, motion p → venial p) :
    venial mary := evaluation mary (elicited mary remainder)

/-- III.27.4, ad 1. III.27.3 distinguished binding and removal. Aquinas assigns the completion of the binding in the first stage to providence. That excludes the proposed transition from a surviving disposition to an actual fault by this route. -/
theorem providential_prevention_of_every_unruly_motion_can_leave_the_disposition_present_in_the_earlier_stage
    {S : Type}
    (early later : S)
    (present motion removed prevented : S → Prop)
    (habit : present early)
    (protection : prevented early)
    (effect : ∀ s, prevented s → ¬ motion s)
    (incarnation : removed later)
    (removal : ∀ s, removed s → ¬ present s) :
    (present early ∧ ¬ motion early) ∧ ¬ present later ∧ ¬ (∀ s, present s → motion s) := by
  have stages := Aquinas.Tertia.restraint_of_a_disposition_and_its_removal_are_distinct S early later present motion removed habit (effect early protection) incarnation removal
  exact ⟨stages.1,stages.2,fun all => stages.1.2 (all early stages.1.1)⟩

/-- III.27.4, arg. 2. The objection draws upon the Questions on the two Testaments transmitted under Augustine’s name. The move to actual sin turns on classifying the perplexity as doubt of faith. -/
theorem simeons_sword_implies_fault_if_marys_perplexity_at_the_passion_is_read_as_doubt_of_faith
    {P : Type}
    (mary : P)
    (perplexed doubtsFaith sins : P → Prop)
    (testimony : perplexed mary)
    (classification : ∀ p, perplexed p → doubtsFaith p)
    (evaluation : ∀ p, doubtsFaith p → sins p) :
    sins mary := evaluation mary (classification mary testimony)

/-- III.27.4, ad 2. The sorrow interpretation makes room for faith at the cross. In the doubtful wording Aquinas distinguishes wonder and inquiry from unbelief. A case of continuing faith can satisfy the former without satisfying the latter. -/
theorem the_sword_as_grief_or_wonder_is_compatible_with_faith_under_aquinass_restriction_of_the_doubt_reading
    {P : Type}
    (mary : P)
    (grieves considers signsUnderstand faith unbelief : P → Prop)
    (cross : grieves mary ∧ considers mary)
    (inquiry : ∀ p, considers p → signsUnderstand p)
    (confidence : faith mary)
    (incompatibility : ∀ p, faith p → ¬ unbelief p) :
    (grieves mary ∧ signsUnderstand mary ∧ ¬ unbelief mary) ∧ ¬ (∀ p, considers p → unbelief p) := by
  have h := incompatibility mary confidence
  exact ⟨⟨cross.1,inquiry mary cross.2,h⟩,fun all => h (all mary cross.2)⟩

/-- III.27.4, arg. 3. The reports on Matthew and Cana are read to attribute a vain motive to Mary herself. The attribution of an actual motive supplies the ground for the conclusion about actual fault. -/
theorem chrysostoms_attribution_of_vainglory_yields_actual_fault_when_read_as_a_judgment_of_marys_intention
    {P E : Type}
    (mary : P)
    (act : E)
    (attributed trulyVain : P → E → Prop)
    (faults : P → Prop)
    (commentary : attributed mary act)
    (intention : ∀ p e, attributed p e → trulyVain p e)
    (judgment : ∀ p e, trulyVain p e → faults p) :
    faults mary := judgment mary act (intention mary act commentary)

/-- III.27.4, ad 3. Aquinas says Chrysostom went too far. He offers a qualified reading in which the rebuke concerns what onlookers could infer rather than an actual disordered movement by Mary. -/
theorem checking_a_public_appearance_of_vainglory_can_leave_the_mothers_own_motive_innocent
    {E : Type}
    (request : E)
    (maySeemVain checked actuallyVain : E → Prop)
    (appearance : maySeemVain request)
    (response : ∀ e, maySeemVain e → checked e)
    (intention : ¬ actuallyVain request) :
    (checked request ∧ ¬ actuallyVain request) ∧ ¬ (∀ e, checked e → actuallyVain e) := by
  have h := response request appearance
  exact ⟨⟨h,intention⟩,fun all => intention (all request h)⟩

/-- III.27.4, s. c.. The affirmative wording quoted by Aquinas sets Mary apart when asking the saints about sin and appeals to motherhood of the sinless one as evidence of a greater gift. On Nature and Grace 36.42 also has an interrogative reading. -/
theorem augustines_exception_in_the_question_of_sins_uses_the_sinlessness_of_the_one_whom_mary_bore
    {P : Type}
    (mary child : P)
    (bears : P → P → Prop)
    (sinless abundantGrace exemptFromQuestion : P → Prop)
    (birth : bears mary child)
    (son : sinless child)
    (augustine : ∀ p q, bears p q → sinless q → abundantGrace p)
    (honor : ∀ p, abundantGrace p → exemptFromQuestion p) :
    abundantGrace mary ∧ exemptFromQuestion mary := by
  have h := augustine mary child birth son
  exact ⟨h,honor mary h⟩

/-- III.27.4 s.c., CT 48039, and Lombard III.3 c.2. The affirmative reading gives a positive argument from maternity. The open wording of Augustine’s printed text exempts Mary but does not assert that inference. The actual grace claimed by Aquinas and the force of a particular witness are distinct predicates. -/
theorem the_affirmative_text_of_the_counterauthority_supplies_a_marian_inference_that_the_interrogative_text_leaves_open
    {Person Reading : Type} (mary child : Person) (printed scholastic : Reading)
    (bears : Person → Person → Prop) (sinless abundant exempt : Person → Prop)
    (reserves asks affirms : Reading → Prop)
    (birth : bears mary child) (sinlessChild : sinless child)
    (wording : ∀ r, affirms r → ∀ p q, bears p q → sinless q → abundant p)
    (honor : ∀ p, abundant p → exempt p)
    (common : reserves printed ∧ reserves scholastic)
    (question : asks printed) (force : ∀ r, asks r → ¬ affirms r)
    (positive : affirms scholastic) :
    (abundant mary ∧ exempt mary) ∧
    (reserves printed ∧ ¬ affirms printed ∧ printed ≠ scholastic) ∧
    ¬ (∀ r, reserves r → affirms r) := by
  have witnesses := Lombard.the_question_about_the_measure_of_grace_and_the_affirmative_marian_reading_share_the_exception_but_differ_about_the_inference
    printed scholastic reserves asks affirms common question force positive
  have conclusion := augustines_exception_in_the_question_of_sins_uses_the_sinlessness_of_the_one_whom_mary_bore
    mary child bears sinless abundant exempt birth sinlessChild (wording scholastic positive) honor
  exact ⟨conclusion,⟨witnesses.1.1,force printed question,witnesses.1.2.2⟩,witnesses.2.1⟩

end Aquinas.HabitualDisorderActualFaultAndTheSwordOfSimeon
