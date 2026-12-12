import Scholasticism.Aquinas.NaturalFunctionPaulineStewardshipAndTheCausalSensesOfCapitalDisputed

namespace Aquinas.TheFourActsOfPracticalReasonAndIsidoresFourAspectsOfSpeechDisputed

/-- II-II.153.5, arg. 1. The objector notes that several effects belong to imprudence across many faults. Classification by the power impeded and explanation by a particular cause can both apply to one impairment. -/
theorem a_general_association_with_imprudence_does_not_preclude_a_characteristic_cause_in_a_particular_case
    {E V : Type}
    (imprudent : E → Prop)
    (speciallyCausedBy : E → V → Prop)
    (impairment : E)
    (vice : V)
    (kind : imprudent impairment)
    (causeAtIssue : speciallyCausedBy impairment vice) :
    ¬ (∀ e v, imprudent e → ¬ speciallyCausedBy e v) := fun h => h impairment vice kind causeAtIssue

/-- II-II.153.5, arg. 2. The objection reasons across different virtues and their opposites. An effect that differs in matter from its cause suffices to disprove the general rule the inference needs. -/
theorem the_inference_from_constancys_relation_to_fortitude_to_causal_exclusion_assumes_every_effect_has_its_causes_matter
    {V G : Type}
    (matter : V → G)
    (givesRiseTo : V → V → Prop)
    (cause effect : V)
    (link : givesRiseTo cause effect)
    (difference : matter cause ≠ matter effect) :
    ¬ (∀ x y, givesRiseTo x y → matter x = matter y) := fun h => difference (h cause effect link)

/-- II-II.153.5, arg. 3. The objection cites Augustine’s general account of self-love in wrongdoing. A determinately specified self-regarding appetite can have an antecedent even when self-love considered generically supplies a motive to further acts. -/
theorem an_unqualified_principle_of_self_love_does_not_exclude_a_specific_appetite_as_an_effect
    {V : Type}
    (motivates : V → V → Prop)
    (general particular subsequent : V)
    (given : motivates general particular)
    (derivative : motivates particular subsequent) :
    ∃ v, (∃ p, motivates p v) ∧ (∃ q, motivates v q) := Aquinas.TheEndsOfCapitalVicesAndGregorysSevenDaughtersOfVaingloryDisputed.the_general_role_of_pride_allows_vainglory_to_receive_a_motive_and_to_supply_one motivates general particular subsequent given derivative

/-- II-II.153.5, arg. 4. The objection treats the shorter list as excluding Gregory’s list. An interior effect outside the domain of speech demonstrates the missing restriction on the purported exhaustiveness. -/
theorem isidores_four_outward_faults_do_not_exhaust_inner_effects_merely_by_exhausting_a_class_of_speech
    {E : Type}
    (speechFault effect : E → Prop)
    (internal : E)
    (inScopeOfGregory : effect internal)
    (scopeOfIsidore : ¬ speechFault internal) :
    ¬ (∀ e, effect e → speechFault e) := fun h => scopeOfIsidore (h internal inScopeOfGregory)

inductive Consequence where
  | blindness | haste | inconsideration | inconstancy | selfLove | hatredOfGod | presentAttachment | futureAversion
  deriving DecidableEq

inductive Operation where
  | apprehending | deliberating | judging | commanding | willingEnd | willingMeans
  deriving DecidableEq

def affected : Consequence → Operation
  | .blindness => .apprehending
  | .haste => .deliberating
  | .inconsideration => .judging
  | .inconstancy => .commanding
  | .selfLove | .hatredOfGod => .willingEnd
  | .presentAttachment | .futureAversion => .willingMeans

theorem gregorys_eight_named_consequences_cover_four_acts_of_reason_and_two_paired_orders_of_the_will :
    (∀ op, ∃ c, affected c = op) ∧
    affected .selfLove = affected .hatredOfGod ∧ affected .presentAttachment = affected .futureAversion := by
  refine ⟨?_, rfl, rfl⟩
  intro op
  cases op with
  | apprehending => exact ⟨.blindness, rfl⟩
  | deliberating => exact ⟨.haste, rfl⟩
  | judging => exact ⟨.inconsideration, rfl⟩
  | commanding => exact ⟨.inconstancy, rfl⟩
  | willingEnd => exact ⟨.selfLove, rfl⟩
  | willingMeans => exact ⟨.presentAttachment, rfl⟩

/-- II-II.153.5, ad 1. Aquinas invokes Aristotle on intemperance as corrupting prudence. When attention obstructs deliberation and obstructed deliberation impairs judgment, the earlier result identifies the particular mechanism. It does not characterize every person experiencing desire. -/
theorem the_connection_between_intemperance_and_imprudence_depends_on_an_impediment_to_practical_consideration
    {A : Type}
    (absorbed obstructs impairs : A → Prop)
    (act : A)
    (excess : absorbed act)
    (deliberation : ∀ a, absorbed a → obstructs a)
    (practical : ∀ a, obstructs a → impairs a) :
    impairs act := Aquinas.DesireAndMoralOrder.intense_absorption_can_disable_practical_consideration absorbed obstructs impairs act excess deliberation practical

/-- II-II.153.5, ad 2. Aquinas contrasts constancy under difficulty with continence regarding attraction. Assessing which virtue concerns a particular act of steadiness requires identifying the object. The causal relation between faults need not share that object. -/
theorem steadiness_before_danger_and_steadiness_in_resisting_excessive_pleasure_have_distinct_matters
    {A M : Type}
    (matter : A → M)
    (holdingFirm refraining : A)
    (feared attractive : M)
    (first : matter holdingFirm = feared)
    (second : matter refraining = attractive)
    (different : feared ≠ attractive) :
    matter holdingFirm ≠ matter refraining := fun h => different (first.symm.trans (h.trans second))

/-- II-II.153.5, ad 3. Aquinas distinguishes wishing any good for oneself from seeking a particular gratification under a disorderly attachment. Where one seeks another good without this attachment the general and restricted classes have different extensions. -/
theorem the_self_regard_named_as_a_consequence_is_restricted_to_the_pleasure_sought_in_this_vice
    {A : Type}
    (selfRegarding seeksThisPleasure : A → Prop)
    (otherGood : A)
    (witness : selfRegarding otherGood ∧ ¬ seeksThisPleasure otherGood) :
    ¬ (∀ a, selfRegarding a ↔ seeksThisPleasure a) := Aquinas.FormsOfCivicAndHouseholdPrudenceDisputed.retaining_a_common_name_for_one_member_of_a_division_need_not_identify_that_member_with_the_whole_domain selfRegarding seeksThisPleasure otherGood witness

inductive SpeechFault where | shamefulContent | rashLevity | speechForAmusement | foolishEstimate deriving DecidableEq
inductive SpeechAspect where | subject | cause | purpose | meaning deriving DecidableEq

def speechAspect : SpeechFault → SpeechAspect
  | .shamefulContent => .subject
  | .rashLevity => .cause
  | .speechForAmusement => .purpose
  | .foolishEstimate => .meaning

def speechFault : SpeechAspect → SpeechFault
  | .subject => .shamefulContent
  | .cause => .rashLevity
  | .purpose => .speechForAmusement
  | .meaning => .foolishEstimate

theorem isidores_four_classes_of_outward_speech_correspond_to_subject_cause_end_and_meaning_in_aquinass_interpretation :
    (∀ f, speechFault (speechAspect f) = f) ∧ (∀ a, speechAspect (speechFault a) = a) := by
  constructor
  · intro f
    cases f <;> rfl
  · intro a
    cases a <;> rfl

end Aquinas.TheFourActsOfPracticalReasonAndIsidoresFourAspectsOfSpeechDisputed
