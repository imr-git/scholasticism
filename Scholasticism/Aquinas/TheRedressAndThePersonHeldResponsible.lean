import Scholasticism.Aquinas.ThePassionsThatMeetInAnger
import Scholasticism.Aquinas.MoralLove
import Scholasticism.Aquinas.RedressAndIntention

namespace Aquinas.TheRedressAndThePersonHeldResponsible
open MoralPassionOrder

inductive Regard where | liking | aversion | friendship | enmity | anger
  deriving DecidableEq

/-- The first position is what is wanted or avoided. The optional position
is the other to whom the good or ill is explicitly referred. -/
def explicitAspects : Regard → Valence × Option Valence
  | .liking => (.good, none)
  | .aversion => (.evil, none)
  | .friendship => (.good, some .good)
  | .enmity => (.evil, some .evil)
  | .anger => (.good, some .evil)

theorem anger_combines_two_unlike_aspects_in_the_comparison_with_love_and_hatred :
    (∀ r, explicitAspects r = (.good, some .evil) ↔ r = .anger) ∧
    (explicitAspects .friendship = (.good, some .good) ∧ explicitAspects .enmity = (.evil, some .evil)) ∧
    ((explicitAspects .liking).2 = none ∧ (explicitAspects .aversion).2 = none) := by
  refine ⟨?_,⟨rfl,rfl⟩,rfl,rfl⟩
  intro r
  cases r <;> simp [explicitAspects]

/-- Repeating the good in a simple description does not specify the
beneficiary in a complex description. The same gift can be willed to
two distinct friends. Both personal terms follow from the willing. -/
theorem naming_the_good_alone_can_leave_the_person_for_whom_it_is_willed_undetermined
    {P G : Type} (lover one other : P) (gift : G) (wills : P → G → P → Prop)
    (asGood : P → G → Prop) (asFriend : P → P → Prop)
    (first : wills lover gift one) (second : wills lover gift other) (different : one ≠ other)
    (value : ∀ p g q, wills p g q → asGood p g) (personal : ∀ p g q, wills p g q → asFriend p q) :
    (asGood lover gift ∧ asFriend lover one ∧ asFriend lover other) ∧
    ¬ (∃ recipient : G → P, ∀ q, wills lover gift q → recipient gift = q) := by
  have a := MoralLove.willing_good_for_another_has_two_terms wills asGood asFriend lover one gift first value personal
  have b := MoralLove.willing_good_for_another_has_two_terms wills asGood asFriend lover other gift second value personal
  refine ⟨⟨a.1,a.2,b.2⟩,?_⟩
  rintro ⟨recipient,rule⟩
  exact different ((rule one first).symm.trans (rule other second))

/-- Both attitudes can seek one material outcome. Its being willed simply
as another's ill and its being sought under the aspect of redress give
distinct formal reasons for willing it. -/
theorem agreement_in_the_effect_sought_leaves_the_formal_reasons_of_anger_and_hatred_distinct
    {A E : Type} (anger hatred : A) (outcome : E) (aims : A → E → Prop)
    (asHarm asJust unconditional : A → Prop) (same : aims anger outcome ∧ aims hatred outcome)
    (ill : asHarm hatred) (redress : asJust anger) (bare : ∀ a, asHarm a → unconditional a)
    (qualified : ∀ a, asJust a → ¬ unconditional a) :
    anger ≠ hatred ∧ ¬ (∀ a b, aims a outcome → aims b outcome → (unconditional a ↔ unconditional b)) := by
  have distinction := MoralAnger.hatred_and_anger_differ_in_formal_reason asHarm asJust unconditional
    hatred anger ill redress bare qualified
  exact ⟨Ne.symm distinction,fun all => qualified anger redress
    ((all hatred anger same.2 same.1).mp (bare hatred ill))⟩

/-- The impediment to desire and redress occupy different intentional
roles. Calling the impediment harmful does not license a uniform
predicate over everything that enters into the movement. -/
theorem the_harmful_impediment_does_not_make_all_that_the_angry_person_seeks_harmful_as_such
    {O : Type} (answer opponent : O) (soughtGood resented bareHarm : O → Prop)
    (remedy : soughtGood answer) (injury : resented opponent) (qualification : ∀ o, soughtGood o → ¬ bareHarm o) :
    (soughtGood answer ∧ resented opponent) ∧ ¬ (∀ o, soughtGood o ∨ resented o → bareHarm o) := by
  have roles := MoralAnger.anger_has_two_aspects_of_object soughtGood resented answer opponent bareHarm remedy injury qualification
  exact ⟨⟨remedy,roles.2⟩,fun all => roles.1 (all answer (.inl remedy))⟩

/-- The third objection and second contrary argument have different
objects and times. The pleasure at the prospect can coexist with pain
and leave the proposed response unrealized. -/
theorem a_sorrowful_cause_and_a_pleasant_prospect_do_not_confine_anger_to_either_one_alone
    {O : Type} (loss repair : O) (occurred pains hoped pleases attended : O → Prop)
    (injury : occurred loss ∧ pains loss) (awaited : hoped repair ∧ ¬ occurred repair)
    (anticipation : ∀ o, hoped o → pleases o)
    (concern : attended loss ∧ attended repair) :
    (∃ x y, attended x ∧ attended y ∧ pains x ∧ pleases y ∧ x ≠ y) ∧
    ¬ (∀ o, pleases o → occurred o) := by
  have comparison := ThePassionsThatMeetInAnger.pain_over_an_injury_can_coexist_with_pleasure_in_a_prospect_of_redress
    loss repair occurred pains hoped pleases injury awaited anticipation
  exact ⟨⟨loss,repair,concern.1,concern.2,comparison.1⟩,comparison.2⟩

/-- The Augustinian appeal to divine justice prompts a separate moral
question. De malo XII.2 distinguishes apparent and true justice. A title
of redress alone cannot justify an intention fixed on another's misery. -/
theorem calling_a_response_just_can_coexist_with_an_end_opposed_to_charity
    {A : Type} (case_ : A) (claimedJust restsInIll opposed licit : A → Prop)
    (description : claimedJust case_) (end_ : restsInIll case_)
    (charity : ∀ a, restsInIll a → opposed a) (duty : ∀ a, licit a → ¬ opposed a) :
    (claimedJust case_ ∧ opposed case_ ∧ ¬ licit case_) ∧ ¬ (∀ a, claimedJust a → licit a) := by
  have excluded := RedressAndIntention.making_anothers_suffering_the_end_of_redress_conflicts_with_charity
    restsInIll opposed licit case_ end_ charity duty
  exact ⟨⟨description,charity case_ end_,excluded⟩,fun all => excluded (all case_ description)⟩

end Aquinas.TheRedressAndThePersonHeldResponsible
