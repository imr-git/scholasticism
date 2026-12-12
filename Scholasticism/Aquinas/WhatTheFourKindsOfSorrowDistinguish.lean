import Scholasticism.Aquinas.MoralSorrow
import Scholasticism.Aquinas.ComparisonEmulationAndEnvyDisputed

namespace Aquinas.WhatTheFourKindsOfSorrowDistinguish

/-- An extrinsic addition, such as whiteness, need not determine the
kind of animal. The two animals can agree in their specific form and
differ in the additional feature. -/
theorem an_added_feature_can_distinguish_animals_while_leaving_the_species_the_same
    {A K : Type} (kind : A → K) (animal white : A → Prop) (first second : A)
    (instances : animal first ∧ animal second) (same : kind first = kind second)
    (difference : white first ∧ ¬ white second) :
    (∃ a b, animal a ∧ animal b ∧ kind a = kind b ∧ white a ∧ ¬ white b) ∧
      ¬ (∃ criterion : K → Prop, ∀ a, animal a → (white a ↔ criterion (kind a))) := by
  refine ⟨⟨first,second,instances.1,instances.2,same,difference⟩,?_⟩
  rintro ⟨test,classifies⟩
  have mark := (classifies first instances.1).mp difference.1
  exact difference.2 ((classifies second instances.2).mpr (same ▸ mark))

/-- Pity retains the character of evil but its object is another's evil.
Envy adds a difference in valuation as well as in whose good is at
issue. Both remain instances of perceived loss for the sufferer. -/
theorem anothers_loss_and_anothers_gain_can_enter_sorrow_through_different_appraisals
    {A G : Type} (regardsAsLoss : A → G → Prop) (othersEvil othersGood : G → Prop)
    (pity envy : A) (injury benefit : G)
    (sympathy : regardsAsLoss pity injury ∧ othersEvil injury)
    (rivalry : regardsAsLoss envy benefit ∧ othersGood benefit)
    (opposition : ∀ g, othersGood g → ¬ othersEvil g) :
    (regardsAsLoss pity injury ∧ othersEvil injury) ∧
    (regardsAsLoss envy benefit ∧ ¬ othersEvil benefit) ∧ injury ≠ benefit := by
  obtain ⟨grief,envies,distinct⟩ := MoralSorrow.pity_and_envy_apply_sorrow_to_another
    regardsAsLoss othersEvil othersGood pity envy injury benefit sympathy rivalry opposition
  exact ⟨⟨grief,sympathy.2⟩,⟨envies,opposition benefit rivalry.2⟩,distinct⟩

/-- Anxiety obstructs the ordinary flight of appetite as no refuge
appears. The further aggravation described under acedia reaches the
outward members. The argument concerns inability to act or utter a
voice in this description, without identifying it with every silence. -/
theorem failure_to_see_a_refuge_and_the_further_loss_of_outward_action_are_distinct_effects
    {P : Type} (troubled overwhelmed : P) (noRefuge escapes immobilized speaks : P → Prop)
    (distress : noRefuge troubled ∧ noRefuge overwhelmed)
    (block : ∀ p, noRefuge p → ¬ escapes p) (aggravation : immobilized overwhelmed)
    (voice : ∀ p, immobilized p → ¬ speaks p) (canSpeak : speaks troubled) :
    (¬ escapes troubled ∧ speaks troubled) ∧ (¬ escapes overwhelmed ∧ ¬ speaks overwhelmed) ∧
      ¬ (∀ p, noRefuge p → immobilized p) :=
  ⟨⟨block troubled distress.1,canSpeak⟩,⟨block overwhelmed distress.2,voice overwhelmed aggravation⟩,
    fun all => voice troubled (all troubled distress.1) canSpeak⟩

/-- The two descriptions by object and the two by effect can all apply
to one subject. The evil pitied and the good envied remain distinct. -/
theorem overlap_in_one_person_does_not_identify_the_objects_of_pity_and_envy
    {P G : Type} (person : P) (injury benefit : G) (regardsAsLoss : P → G → Prop)
    (othersEvil othersGood : G → Prop) (burdened immobilized silent : P → Prop)
    (sympathy : regardsAsLoss person injury ∧ othersEvil injury)
    (rivalry : regardsAsLoss person benefit ∧ othersGood benefit)
    (opposition : ∀ g, othersGood g → ¬ othersEvil g) (weight : burdened person)
    (unable : immobilized person) (voice : ∀ p, immobilized p → silent p) :
    (∃ p, regardsAsLoss p injury ∧ regardsAsLoss p benefit ∧ burdened p ∧ silent p) ∧
      injury ≠ benefit := by
  have facts := anothers_loss_and_anothers_gain_can_enter_sorrow_through_different_appraisals
    regardsAsLoss othersEvil othersGood person person injury benefit sympathy rivalry opposition
  exact ⟨⟨person,facts.1.1,facts.2.1.1,weight,voice person unable⟩,facts.2.2⟩

/-- Dionysius's one way of goodness and many ways of deficiency
undercuts a demand for matching lists. A two-condition example shows
how a single complete pattern permits more than one kind of failure. -/
theorem one_standard_of_fittingness_can_have_several_distinct_modes_of_failure :
    ∃ (fit : Bool × Bool → Prop) (complete lossOfFirst lossOfSecond : Bool × Bool),
      (∀ x, fit x ↔ x = complete) ∧ ¬ fit lossOfFirst ∧ ¬ fit lossOfSecond ∧
      lossOfFirst ≠ lossOfSecond ∧ lossOfFirst.1 ≠ complete.1 ∧ lossOfSecond.2 ≠ complete.2 := by
  refine ⟨fun x => x = (true,true),(true,true),(false,true),(true,false),fun _ => Iff.rfl,?_⟩
  decide

/-- Penance concerns an evil of the penitent himself. It can therefore
instantiate the proper object of sorrow while falling outside both
extensions to the goods or evils of another as another. -/
theorem grief_over_ones_own_sin_need_not_add_a_fifth_extrinsic_object_of_sorrow
    {G : Type} (sin : G) (own evil another apparentLoss : G → Prop)
    (fault : own sin ∧ evil sin) (regret : ∀ x, own x → evil x → apparentLoss x)
    (persons : ∀ x, own x → ¬ another x) :
    (apparentLoss sin ∧ own sin ∧ evil sin) ∧ ¬ (another sin ∧ evil sin) ∧
      ¬ (∀ x, apparentLoss x → another x) := by
  have mourned := regret sin fault.1 fault.2
  have distinct := persons sin fault.1
  exact ⟨⟨mourned,fault⟩,fun pair => distinct pair.1,fun all => distinct (all sin mourned)⟩

/-- The shared heading of sorrow occasioned by another's good does
not give all such acts the formal object of envy proper, still less
the same moral judgment. II-II.36.2 supplies the case of emulation. -/
theorem emulation_and_indignation_can_fall_under_a_broad_heading_without_being_envy_proper
    {A : Type} (emulation indignation : A) (wantsProgress resentsSuccess strictEnvy : A → Prop)
    (atAnotherGood atUndeserved : A → Prop) (aim : wantsProgress emulation) (goodWill : ¬ resentsSuccess emulation)
    (formalObject : ∀ a, strictEnvy a → resentsSuccess a) (occasion : atAnotherGood emulation)
    (distribution : atUndeserved indignation) (another : ∀ a, atUndeserved a → atAnotherGood a)
    (underThisAspect : ¬ resentsSuccess indignation) :
    (atAnotherGood emulation ∧ ¬ strictEnvy emulation) ∧ (atAnotherGood indignation ∧ ¬ strictEnvy indignation) ∧
      ¬ (∀ a, atAnotherGood a → strictEnvy a) := by
  have pupil := ComparisonEmulationAndEnvyDisputed.emulation_of_a_successful_fellow_student_can_aim_at_growth_without_regretting_the_students_success
    wantsProgress resentsSuccess strictEnvy emulation aim goodWill formalObject
  exact ⟨⟨occasion,pupil.2⟩,⟨another indignation distribution,fun h => underThisAspect (formalObject indignation h)⟩,
    fun all => pupil.2 (all emulation occasion)⟩

/-- Aquinas's two axes describe four applications. The Boolean pair
records whether the extension is by object or by effect, and whether
it differs from the proper case in a second respect. -/
inductive Extension where
  | pity | envy | anxiety | acedia
  deriving DecidableEq

def classify : Bool × Bool → Extension
  | (true, false) => .pity
  | (true, true) => .envy
  | (false, false) => .anxiety
  | (false, true) => .acedia

def profile : Extension → Bool × Bool
  | .pity => (true,false)
  | .envy => (true,true)
  | .anxiety => (false,false)
  | .acedia => (false,true)

/-- Completeness and nonduplication apply to the profiles. They impose
no partition on persons, who can realize several profiles at once. -/
theorem the_four_names_exhaust_the_object_and_effect_profiles_without_duplicating_one :
    (∀ p, profile (classify p) = p) ∧ (∀ e, classify (profile e) = e) ∧
      (∀ p q, classify p = classify q → p = q) := by
  have recover : ∀ p, profile (classify p) = p := by
    rintro ⟨a,b⟩
    cases a <;> cases b <;> rfl
  exact ⟨recover,fun e => by cases e <;> rfl,
    fun p q h => (recover p).symm.trans ((congrArg profile h).trans (recover q))⟩


end Aquinas.WhatTheFourKindsOfSorrowDistinguish
