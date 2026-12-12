import Scholasticism.Aquinas.MoralFear
import Scholasticism.Aquinas.MoralDelightCauses
import Scholasticism.Aquinas.WhatTheFourKindsOfSorrowDistinguish

namespace Aquinas.WhatMakesOneWithholdJudgment

inductive Ground where
  | onerousWork | disgraceInProposedAct | reproachForPastAct
  | greatEvent | unfamiliarAppearance | unforeseenMisfortune
  deriving DecidableEq

inductive Kind where
  | segnities | erubescentia | verecundia | admiratio | stupor | agonia
  deriving DecidableEq

def kind : Ground → Kind
  | .onerousWork => .segnities
  | .disgraceInProposedAct => .erubescentia
  | .reproachForPastAct => .verecundia
  | .greatEvent => .admiratio
  | .unfamiliarAppearance => .stupor
  | .unforeseenMisfortune => .agonia

def ground : Kind → Ground
  | .segnities => .onerousWork
  | .erubescentia => .disgraceInProposedAct
  | .verecundia => .reproachForPastAct
  | .admiratio => .greatEvent
  | .stupor => .unfamiliarAppearance
  | .agonia => .unforeseenMisfortune

/-- The division concerns grounds in Aquinas's interpretation of the six
names. It allows one person to encounter different grounds in one event. -/
theorem each_of_the_six_names_recovers_its_distinct_ground_of_fear :
    (∀ g, ground (kind g) = g) ∧ (∀ k, kind (ground k) = k) ∧ (∀ a b, kind a = kind b → a = b) := by
  have back : ∀ g, ground (kind g) = g := by intro g; cases g <;> rfl
  refine ⟨back,?_,?_⟩
  · intro k
    cases k <;> rfl
  · intro a b eq
    exact (back a).symm.trans ((congrArg ground eq).trans (back b))

/-- Taking the two classifications independently makes explicit why the
earlier fourfold division of sorrow cannot by itself classify fear. -/
theorem holding_the_sorrow_profile_fixed_can_leave_the_ground_of_fear_undetermined
    (p : Bool × Bool) :
    WhatTheFourKindsOfSorrowDistinguish.profile (WhatTheFourKindsOfSorrowDistinguish.classify p) = p ∧
    ∃ a b : (Bool × Bool) × Ground, a.1 = p ∧ b.1 = p ∧ kind a.2 ≠ kind b.2 := by
  have earlier := WhatTheFourKindsOfSorrowDistinguish.the_four_names_exhaust_the_object_and_effect_profiles_without_duplicating_one
  exact ⟨earlier.1 p,⟨(p,.greatEvent),(p,.unfamiliarAppearance),rfl,rfl,(by decide : Kind.admiratio ≠ Kind.stupor)⟩⟩

/-- Being able to undertake a work need not give one control over the
strain or the opinion of others. This defeats the objection from agency. -/
theorem control_of_the_act_can_coexist_with_lack_of_control_of_what_is_feared_about_it
    {A E : Type} (act : A) (strain blame : E) (chosen : A → Prop) (attends controls : A → E → Prop)
    (voluntary : chosen act) (burdens : attends act strain ∧ attends act blame)
    (exceeds : ¬ controls act strain ∧ ¬ controls act blame) :
    chosen act ∧ (∃ e, attends act e ∧ ¬ controls act e) ∧
      ¬ (∀ a, chosen a → ∀ e, attends a e → controls a e) := by
  exact ⟨voluntary,⟨strain,burdens.1,exceeds.1⟩,fun all => exceeds.2 (all act voluntary blame burdens.2)⟩

/-- The act that occasions shame is past. Aquinas places its threatened
reproach in the future. This distinguishes two times and keeps fear's
orientation without transferring past disgrace to a future deed. -/
theorem future_reproach_can_be_anticipated_both_before_one_deed_and_after_another
    {A : Type} (proposed past : A) (before after blush shame awaitsReproach : A → Prop)
    (next : before proposed) (doneAlready : after past) (presumption : ∀ x, before x → blush x)
    (memory : ∀ x, after x → shame x) (time : ∀ x, after x → ¬ before x)
    (prospect : ∀ x, shame x → awaitsReproach x) :
    (blush proposed ∧ before proposed) ∧ (shame past ∧ after past ∧ awaitsReproach past) ∧ proposed ≠ past := by
  have both := MoralFear.shame_at_what_is_done_and_fear_of_disgrace before after blush shame proposed past next doneAlready presumption memory time
  exact ⟨⟨both.1,next⟩,⟨both.2.1,doneAlready,prospect past both.2.1⟩,both.2.2⟩

/-- The two replies concerning wonder admit different extensions.
Considering a great good can involve fear of error without having an
evil as the very thing contemplated. -/
theorem the_two_accounts_of_wonder_in_the_fourth_reply_can_differ_on_a_great_good
    {O : Type} (good : O) (great evil difficultToJudge : O → Prop)
    (magnitude : great good) (benefit : ¬ evil good) (difficulty : difficultToJudge good) :
    let objectEvil := fun x => great x ∧ evil x
    let intellectualRisk := fun x => great x ∧ difficultToJudge x
    (¬ objectEvil good ∧ intellectualRisk good) ∧ ¬ (∀ x, intellectualRisk x → objectEvil x) := by
  have wider := And.intro magnitude difficulty
  exact ⟨⟨fun h => benefit h.2,wider⟩,fun all => benefit (all good wider).2⟩

/-- The wonder that begins philosophy holds back a premature judgment
and then investigates. Stupor can hold back both. -/
theorem sharing_a_present_suspension_of_judgment_does_not_determine_whether_inquiry_will_follow
    {P : Type} (wondering stunned : P) (judges inquires : P → Prop)
    (suspends : ¬ judges wondering ∧ ¬ judges stunned) (search : inquires wondering) (stops : ¬ inquires stunned) :
    (¬ judges wondering ∧ inquires wondering) ∧ (¬ judges stunned ∧ ¬ inquires stunned) ∧
    ¬ (∀ p, ¬ judges p → ¬ inquires p) := by
  exact ⟨⟨suspends.1,search⟩,⟨suspends.2,stops⟩,fun all => all wondering suspends.1 search⟩

/-- Cajetan connects the pleasure of wonder with desire to know, while
fear of error or labor may remain. Aquinas's prior account explains
the pleasure where there is hope of discovering the cause. -/
theorem a_hopeful_inquirer_can_enjoy_discovery_in_prospect_and_fear_an_error_of_judgment
    {P : Type} (p : P) (sees knows inquires hopes enjoys fearsError : P → Prop)
    (effect : sees p) (cause : ¬ knows p) (wonder : ∀ x, sees x → ¬ knows x → inquires x)
    (expectation : hopes p) (delight : ∀ x, inquires x → hopes x → enjoys x) (risk : fearsError p) :
    (inquires p ∧ enjoys p ∧ fearsError p) ∧ ¬ (∀ x, enjoys x → ¬ fearsError x) := by
  have glad := MoralDelightCauses.wonder_pleases_through_hope_of_understanding sees knows inquires hopes enjoys p effect cause wonder expectation delight
  exact ⟨⟨wonder p effect cause,glad,risk⟩,fun all => all p glad risk⟩

end Aquinas.WhatMakesOneWithholdJudgment
