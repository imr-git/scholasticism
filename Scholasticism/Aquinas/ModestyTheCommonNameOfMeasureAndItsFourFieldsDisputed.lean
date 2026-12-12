import Scholasticism.Aquinas.AngelicGovernance
import Scholasticism.Aquinas.CrueltyMercilessnessAndTheIntentionOfSeverityDisputed

namespace Aquinas.ModestyTheCommonNameOfMeasureAndItsFourFieldsDisputed

/-- II-II.160.1, arg. 1. The objection takes the word modesty from mode and Augustine’s triad of mode, species and order. The earlier treatment gives a measured act outside the strongest attractions, distinguishing a shared condition of moral goodness from one virtue’s special province. -/
theorem the_generality_of_measure_in_augustines_account_does_not_make_every_measured_act_an_act_of_special_temperance
    {A : Type}
    (measured specialTemperance strongest : A → Prop)
    (decision : A)
    (order : measured decision)
    (ordinary : ¬ strongest decision)
    (special : ∀ a, specialTemperance a → strongest a) :
    ∃ a, measured a ∧ ¬ specialTemperance a := Aquinas.TemperanceAndMeasure.moderation_in_general_outreaches_temperance_in_its_strict_matter measured specialTemperance strongest decision order ordinary special

/-- II-II.160.1, arg. 2. The objector identifies modesty and temperance by moderation, with which both names are associated. A common feature of their acts does not require identical characteristic domains. -/
theorem sharing_the_feature_that_explains_the_name_does_not_identify_two_virtues_with_different_special_matters
    {V M : Type}
    (moderates : V → Prop)
    (matter : V → M)
    (temperance modesty : V)
    (common : moderates temperance ∧ moderates modesty)
    (distinct : matter temperance ≠ matter modesty) :
    ∃ v w, moderates v ∧ moderates w ∧ v ≠ w := ⟨temperance,modesty,common.1,common.2,fun h => distinct (congrArg matter h)⟩

/-- II-II.160.1, arg. 3. The objection cites Second Timothy on modest admonition. The earlier account distinguishes fraternal and judicial correction by their ends. That classification of the act by what it seeks leaves open the manner in which it ought to be done. -/
theorem the_earlier_distinction_between_two_ends_of_correction_leaves_the_manner_of_correcting_open
    {A G : Type}
    (endOf : A → G)
    (fraternal judicial : A)
    (amendment publicRight : G)
    (help : endOf fraternal = amendment)
    (justice : endOf judicial = publicRight)
    (distinct : amendment ≠ publicRight) :
    fraternal ≠ judicial := Aquinas.CharityAndCorrection.correcting_for_the_persons_good_and_for_the_community_have_different_ends endOf fraternal judicial amendment publicRight help justice distinct

/-- II-II.160.1, s. c.. The contrary cites Cicero’s listing. Aquinas supports its division by the analogy of ordinary liberality and magnificence. Their shared monetary material allows a liberal act outside the costly work peculiar to magnificence. -/
theorem ciceros_alliance_of_modesty_with_temperance_leaves_a_place_for_matters_outside_the_principal_virtues_strict_domain
    {A : Type}
    (liberal costly magnificent : A → Prop)
    (ordinary : A)
    (use : liberal ordinary)
    (size : ¬ costly ordinary)
    (scope : ∀ a, magnificent a → costly a) :
    ∃ a, liberal a ∧ ¬ magnificent a := Aquinas.TheCostOfAWorkTheMeansOfItsMakerAndTheAffinityWithFortitudeDisputed.aristotles_restriction_to_costly_works_leaves_room_for_other_uses_of_money_within_liberality liberal costly magnificent ordinary use size scope

/-- II-II.160.1, ad 1. Aquinas explicitly compares modesty with the special appropriation of the common name angel to the lowest order. The Prima Pars distinguishes possession of a perfection at a higher level from having it as the characteristic source of a proper name. That distinction explains how general mode can be specially named. -/
theorem the_angelic_orders_supply_an_example_where_a_shared_perfection_does_not_give_each_order_its_proper_name
    {E F : Type}
    (higher lower : E)
    (feature : F)
    (possesses namedFor exceeds : E → F → Prop)
    (common : possesses higher feature ∧ possesses lower feature)
    (eminence : exceeds higher feature)
    (appropriation : ∀ e f, exceeds e f → ¬ namedFor e f) :
    possesses higher feature ∧ ¬ namedFor higher feature := Aquinas.Prima.a_shared_perfection_need_not_supply_each_orders_proper_name E F higher lower feature possesses namedFor exceeds common eminence appropriation

/-- II-II.160.1, ad 2. Aquinas uses strong wine to explain the longstanding name for temperance. Ordinary matters still call for moderation. Under Cicero’s allocation of remaining matters, the earlier body’s criterion places them under modesty. -/
theorem the_need_for_measure_in_milder_matters_leaves_room_for_the_allied_virtue_of_modesty
    {A : Type}
    (needsMeasure strict fallsUnderModesty : A → Prop)
    (ordinary : A)
    (measure : needsMeasure ordinary)
    (lesser : ¬ strict ordinary)
    (province : ∀ a, needsMeasure a → (¬ strict a) → fallsUnderModesty a) :
    fallsUnderModesty ordinary := Aquinas.ModestyAndOtherActs.lesser_matters_of_moderation_still_require_a_virtue needsMeasure strict fallsUnderModesty ordinary measure lesser province

/-- II-II.160.1, ad 3. Aquinas takes the passage to use modesty in its broad sense of measure. A fraternal correction can aim at amendment and at the same time be conducted with moderation. These descriptions apply to one action in different respects. -/
theorem modesty_in_second_timothy_can_qualify_an_admonition_by_its_manner_without_being_its_immediate_end
    {A G : Type}
    (endOf : A → G)
    (corrects measured : A → Prop)
    (counsel : A)
    (amendment : G)
    (act : corrects counsel)
    (motive : endOf counsel = amendment)
    (manner : ∀ a, corrects a → measured a) :
    ∃ a, endOf a = amendment ∧ measured a := ⟨counsel,motive,manner counsel act⟩

/-- II-II.160.2, arg. 1. The objector restricts modesty to what can be made known to others. An outward sign can indicate an inward disposition while remaining distinct from what it indicates, so an instruction to make modesty known need not confine it to outward acts. -/
theorem the_public_manifestation_of_modesty_in_philippians_does_not_make_everything_it_regulates_publicly_observable
    {A : Type}
    (inward visibleSign : A → Prop)
    (indicates : A → A → Prop)
    (disposition gesture : A)
    (hidden : inward disposition ∧ ¬ visibleSign disposition)
    (outward : visibleSign gesture)
    (expresses : indicates gesture disposition) :
    ∃ s d, visibleSign s ∧ inward d ∧ indicates s d ∧ s ≠ d := ⟨gesture,disposition,outward,hidden.1,expresses,fun eq => hidden.2 (eq ▸ outward)⟩

/-- II-II.160.2, arg. 2. The objector applies the distinction between justice’s acts and the passions regulated by other virtues. The earlier division of temperance supplies an outward gesture ordered by moderation without strict repayment of a debt. -/
theorem an_outward_gesture_with_modesty_need_not_fulfill_a_strict_obligation_of_justice
    {A : Type}
    (outward showsMeasure rendersDebt : A → Prop)
    (gesture : A)
    (external : outward gesture)
    (proportion : showsMeasure gesture)
    (freedom : ¬ rendersDebt gesture) :
    ∃ a, outward a ∧ showsMeasure a ∧ ¬ rendersDebt a := Aquinas.PartsOfTemperance.an_exterior_act_can_be_considered_in_respect_of_measure_or_of_debt outward showsMeasure rendersDebt gesture external proportion freedom

/-- II-II.160.2, arg. 3. The objection distinguishes knowing from wanting, and the irascible from the concupiscible. In the example of studiousness, the appetite and its object are distinguishable. An orderly wish to learn can precede the acquisition of the knowledge sought. -/
theorem the_desire_to_know_and_the_truth_of_what_is_known_can_be_measured_separately
    {P S : Type}
    (orderlyDesire knows : P → S → Prop)
    (learner : P)
    (subjectMatter : S)
    (studious : orderlyDesire learner subjectMatter)
    (stillLearning : ¬ knows learner subjectMatter) :
    ¬ (∀ p s, orderlyDesire p s → knows p s) := fun h => stillLearning (h learner subjectMatter studious)

inductive Field
  | aspiration | desireToLearn | movement | appearance
  deriving DecidableEq

def inward : Field → Bool
  | .aspiration | .desireToLearn => true
  | .movement | .appearance => false

theorem ciceros_four_fields_include_two_inward_domains_and_two_exterior_domains :
    (∀ f, inward f = true ↔ f = .aspiration ∨ f = .desireToLearn) ∧
    (∀ f, inward f = false ↔ f = .movement ∨ f = .appearance) := by
  constructor <;> intro f <;> cases f <;> decide

/-- II-II.160.2, ad 1. Aquinas says Paul speaks of modesty in outward conduct and adds that outward signs can manifest inward order. The earlier result shows both an inward and an outward instance of the broader virtue. -/
theorem visible_conduct_can_give_evidence_of_inward_moderation_without_exhausting_modestys_domain
    {A : Type}
    (internal externalAct broadModesty : A → Prop)
    (hope gesture : A)
    (inwardAct : internal hope ∧ broadModesty hope)
    (outwardAct : externalAct gesture ∧ broadModesty gesture) :
    (∃ a, internal a ∧ broadModesty a) ∧ (∃ a, externalAct a ∧ broadModesty a) := Aquinas.ModestyAndOtherActs.modesty_in_ciceros_broad_sense_can_extend_to_inner_as_well_as_exterior_actions internal externalAct broadModesty hope gesture inwardAct outwardAct

/-- II-II.160.2, ad 2. The reply distinguishes several subordinate virtues acknowledged by different authors. Eutrapelia in play and moderation in dress are distinct instances within the class. The earlier result on Cicero’s shorter list shows why a grouping map need not be one to one. -/
theorem distinct_virtues_of_ordinary_measure_can_be_grouped_under_one_common_name
    {N C : Type}
    (groupedUnder : N → C)
    (play dress : N)
    (modesty : C)
    (movement : groupedUnder play = modesty)
    (appearance : groupedUnder dress = modesty)
    (distinct : play ≠ dress) :
    ¬ (∀ x y, groupedUnder x = groupedUnder y → x = y) := Aquinas.PartsOfTemperance.the_shorter_list_can_group_different_modifications_under_modesty groupedUnder play dress modesty movement appearance distinct

end Aquinas.ModestyTheCommonNameOfMeasureAndItsFourFieldsDisputed
