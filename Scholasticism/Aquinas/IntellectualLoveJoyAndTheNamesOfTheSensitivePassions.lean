import Scholasticism.Aquinas.TheSheepsEstimateTheOrderOfCounselAndFreeJudgment

namespace Aquinas.Prima

/-- ST I. 59.4, arg. 1 What transfers across a shared nature. -/
theorem a_faculty_genuinely_belonging_to_demons_by_nature_would_belong_to_an_angel_of_the_same_nature
    (Person Kind : Type)
    (fallen holy : Person)
    (nature : Person → Kind)
    (sensoryAppetite : Person → Prop)
    (shared : nature fallen = nature holy)
    (naturalPower : ∀ x y, nature x = nature y → sensoryAppetite x → sensoryAppetite y)
    : (sensoryAppetite fallen → sensoryAppetite holy) ∧ (¬ sensoryAppetite holy → ¬ sensoryAppetite fallen) := by
  have transfer := naturalPower _ _ shared
  exact ⟨transfer,fun n f => n (transfer f)⟩

/-- ST I. 59.4, arg. 2 Scriptural affective language. -/
theorem attributing_acts_named_joy_or_fear_yields_a_sensitive_faculty_only_under_their_univocal_passional_reading
    (Person Kind : Type)
    (spirit : Person)
    (anger : Kind)
    (attributed : Person → Kind → Prop)
    (passional : Kind → Prop)
    (sensitive : Person → Prop)
    (text : attributed spirit anger)
    (oneSense : ∀ a p, attributed a p → passional p)
    (seat : ∀ a p, attributed a p → passional p → sensitive a)
    : sensitive spirit ∧ (∃ p, attributed spirit p ∧ passional p) := by
  have p := oneSense _ _ text
  exact ⟨seat _ _ text p,anger,text,p⟩

/-- ST I. 59.4, arg. 3 The seats of virtues. -/
theorem locating_a_virtue_in_a_sensitive_power_of_a_human_agent_does_not_locate_its_analogue_in_the_same_power_of_every_agent
    (Person : Type)
    (human angel : Person)
    (calledFortitude regulatesFear : Person → Prop)
    (humanCase : calledFortitude human ∧ regulatesFear human)
    (angelicCase : calledFortitude angel ∧ ¬ regulatesFear angel)
    : human ≠ angel ∧ ¬ (∀ x, calledFortitude x → regulatesFear x) := by
  exact ⟨fun e => angelicCase.2 (e ▸ humanCase.2),fun all => angelicCase.2 (all _ angelicCase.1)⟩

/-- ST I. 59.4, s. c. The sensory location of these powers. -/
theorem an_appetite_that_essentially_operates_through_a_sensory_organ_cannot_be_an_intrinsic_faculty_of_an_incorporeal_angel
    (Person Kind : Type)
    (angel : Person)
    (irascible concupiscible : Kind)
    (sensory : Kind → Prop)
    (belongs organIn : Kind → Person → Prop)
    (faculties : sensory irascible ∧ sensory concupiscible)
    (organic : ∀ f x, sensory f → belongs f x → organIn f x)
    (immaterial : ∀ f, ¬ organIn f angel)
    : ¬ belongs irascible angel ∧ ¬ belongs concupiscible angel := by
  have none := no_angelic_sensory_power_operating_through_an_organ Person Kind angel sensory belongs organIn organic immaterial
  exact ⟨none _ faculties.1,none _ faculties.2⟩

/-- ST I. 59.4, co. White and black as objects of sight. -/
theorem the_common_account_of_color_assigns_white_and_black_to_one_visual_power_while_a_color_specific_account_would_separate_them
    (Person Kind : Type)
    (white black : Kind)
    (common specific : Kind → Person)
    (colors : white ≠ black)
    (sight : common white = common black)
    (specificRule : ∀ x y, specific x = specific y → x = y)
    : common white = common black ∧ specific white ≠ specific black ∧ ¬ (∀ x y, common x = common y → x = y) := by
  exact ⟨sight,fun e => colors (specificRule _ _ e),fun injective => colors (injective _ _ sight)⟩

/-- ST I. 59.4, co. One intellectual appetite. -/
theorem the_same_rational_appetite_can_reach_a_pleasing_good_and_an_arduous_good_under_the_common_account_of_goodness
    (Person Kind : Type)
    (pleasant arduous : Kind)
    (will : Person)
    (good : Kind → Prop)
    (faculty : Kind → Person)
    (sensedAs : Kind → Kind)
    (goods : good pleasant ∧ good arduous)
    (common : ∀ x, good x → faculty x = will)
    (particular : sensedAs pleasant ≠ sensedAs arduous)
    : (faculty pleasant = will ∧ faculty arduous = will) ∧ ¬ (∀ x y, sensedAs x ≠ sensedAs y → faculty x ≠ faculty y) := by
  have p := common _ goods.1
  have h := common _ goods.2
  exact ⟨⟨p,h⟩,fun all => all _ _ particular (p.trans h.symm)⟩

/-- ST I. 59.4, ad 1 Metaphor from the effect. -/
theorem similar_effects_allow_a_shared_anger_name_without_implying_one_internal_passion_in_every_agent_named
    (Person : Type)
    (embodied incorporeal : Person)
    (effect calledAngry passion : Person → Prop)
    (comparison : effect embodied ∧ effect incorporeal)
    (naming : ∀ x, effect x → calledAngry x)
    (difference : passion embodied ∧ ¬ passion incorporeal)
    : (calledAngry embodied ∧ calledAngry incorporeal) ∧ ¬ (∀ x, calledAngry x → passion x) := by
  have n := naming _ comparison.2
  exact ⟨⟨naming _ comparison.1,n⟩,fun all => difference.2 (all _ n)⟩

/-- ST I. 59.4, ad 2 Two intellectual acts. -/
theorem the_rest_of_a_will_in_a_good_it_has_and_the_willing_of_anothers_good_can_supply_joy_and_love_without_a_sensitive_passion
    (Person Kind : Type)
    (angel beneficiary : Person)
    (gift : Kind)
    (willsFor : Person → Kind → Person → Prop)
    (restsIn holds : Person → Kind → Prop)
    (loves : Person → Person → Prop)
    (rejoices hasPassion : Person → Prop)
    (loveAct : willsFor angel gift beneficiary)
    (joyAct : restsIn angel gift ∧ holds angel gift)
    (loveRule : ∀ a g p, willsFor a g p → loves a p)
    (joyRule : ∀ a g, restsIn a g → holds a g → rejoices a)
    (purity : ¬ hasPassion angel)
    : (loves angel beneficiary ∧ rejoices angel) ∧ ¬ (∀ p, rejoices p → hasPassion p) := by
  have j := joyRule _ _ joyAct.1 joyAct.2
  exact ⟨⟨loveRule _ _ _ loveAct,j⟩,fun all => purity (all _ j)⟩

/-- ST I. 59.4, ad 2 What Augustine leaves open in City of God IX. -/
theorem the_three_actions_in_augustines_question_would_refute_a_universal_inference_from_punishing_helping_or_protecting_to_the_corresponding_passion
    (Kind : Type)
    (punishment relief protection : Kind)
    (exercises correspondingPassion : Kind → Prop)
    (actions : exercises punishment ∧ exercises relief ∧ exercises protection)
    : (¬ correspondingPassion punishment → ¬ (∀ x, exercises x → correspondingPassion x)) ∧ (¬ correspondingPassion relief → ¬ (∀ x, exercises x → correspondingPassion x)) ∧ (¬ correspondingPassion protection → ¬ (∀ x, exercises x → correspondingPassion x)) := by
  exact ⟨fun absent all => absent (all _ actions.1),fun absent all => absent (all _ actions.2.1),fun absent all => absent (all _ actions.2.2)⟩

/-- ST I. 59.4, ad 3 Charity and theological hope. -/
theorem the_divine_good_and_a_sense_pleasure_have_different_formal_ranges_for_charity_and_for_sensitive_desire
    (Kind : Type)
    (divine : Kind)
    (sensible charity hope concupiscible irascible : Kind → Prop)
    (virtues : charity divine ∧ hope divine)
    (transcendence : ¬ sensible divine)
    (pleasure : ∀ x, concupiscible x → sensible x)
    (challenge : ∀ x, irascible x → sensible x)
    : (charity divine ∧ ¬ concupiscible divine) ∧ (hope divine ∧ ¬ irascible divine) := by
  exact ⟨⟨virtues.1,fun h => transcendence (pleasure _ h)⟩,virtues.2,fun h => transcendence (challenge _ h)⟩

/-- ST I. 59.4, ad 3 Measure and firmness of will. -/
theorem temperance_and_fortitude_in_the_intellectual_sense_do_not_require_sensory_desire_fear_or_daring_to_be_regulated
    (Person : Type)
    (angel : Person)
    (passion humanTemperance humanFortitude measured firm : Person → Prop)
    (unembodied : ¬ passion angel)
    (humanT : ∀ a, humanTemperance a → passion a)
    (humanF : ∀ a, humanFortitude a → passion a)
    (will : measured angel ∧ firm angel)
    : (¬ humanTemperance angel ∧ ¬ humanFortitude angel) ∧ (measured angel ∧ firm angel) := by
  exact ⟨⟨fun t => unembodied (humanT _ t),fun f => unembodied (humanF _ f)⟩,will⟩

end Aquinas.Prima
