import Scholasticism.Lombard.Providence
import Scholasticism.Lombard.TwoWillsAndMeritArguments
import Scholasticism.Aquinas.MoralGoodWill

namespace Aquinas.HowAHumanWillConformsToTheDivineWill

/-- I–II.19.9 co. A right will orders its choice to the last end. The common good is the divine will’s proper object and its exemplar is prior in this order. What is measured rightly acquires a likeness to the measure. -/
theorem the_supreme_good_measures_right_willing_through_its_final_end {Agent Good : Type}
    (person : Agent)
    (supreme : Good)
    (right imitates : Agent → Prop)
    (ordered measured : Agent → Good → Prop)
    (properObject : Good → Prop)
    (rectitude : right person)
    (lastEnd : ∀ a, right a → ordered a supreme)
    (divineObject : properObject supreme)
    (primacy : ∀ a e, ordered a e → properObject e → measured a e)
    (likeness : ∀ a, measured a supreme → imitates a) :
    ordered person supreme ∧ measured person supreme ∧ imitates person := by
  have measure := fun a (h : ordered a supreme) => primacy a supreme h divineObject
  have im := Aquinas.MoralGoodWill.divine_will_measures_good_will right imitates ordered measured supreme person lastEnd measure likeness rectitude
  exact ⟨lastEnd _ rectitude,measure _ (lastEnd _ rectitude),im⟩

/-- I–II.19.9 arg. 1–3 and joint replies. All that the human knower knows may be true even where some truths escape him. Participation in truth is therefore compatible with unequal range. -/
theorem sharing_truth_with_the_exemplar_allows_an_unequal_range_of_knowledge :
    ∃ human divine actual : Bool → Prop, (∀ x, human x → actual x) ∧
      (∀ x, divine x ↔ actual x) ∧ (∃ x, human x ∧ divine x) ∧ (∃ x, divine x ∧ ¬ human x) := by
  exact ⟨(· = true),fun _ => True,fun _ => True,fun _ _ => trivial,fun _ => Iff.rfl,
    ⟨true,rfl,trivial⟩,⟨false,trivial,by decide⟩⟩

/-- I–II.19.9 s.c., Lombard III.17 c.2. On Augustine’s interpretation Christ teaches the right relation to the Father through a natural human wish and rational consent. An unfulfilled petition can discharge its intended pedagogical office. -/
theorem the_two_petitions_of_gethsemane_instruct_a_person_whose_natural_wish_is_unfulfilled {Prayer : Type}
    (cup : Prayer)
    (recoils accepts rebels granted teaches fulfills : Prayer → Prop)
    (naturalWish : recoils cup)
    (consent : accepts cup)
    (opposition : ∀ r, rebels r → ¬ accepts r)
    (notGranted : ¬ granted cup)
    (instruction : teaches cup)
    (purpose : ∀ r, teaches r → fulfills r) :
    (recoils cup ∧ ¬ rebels cup) ∧ fulfills cup ∧ ¬ granted cup := by
  have peace := Lombard.the_prayer_to_remove_the_cup_does_not_reveal_a_rebellious_rational_will cup recoils accepts rebels naturalWish consent opposition
  have lesson := Lombard.a_request_that_is_not_granted_can_fulfill_the_intended_work_of_instruction cup granted teaches fulfills notGranted instruction purpose
  exact ⟨peace.1,lesson.1,notGranted⟩

/-- I–II.19.10 arg. 3, s.c. 1, ad 3–4. Lombard I.48 c.1 and Augustine Enchiridion 101. The good son wants his father to live and the bad son wants the death that is ordained. Their opposed ends yield both failures of an outcome-only test. -/
theorem two_sons_show_that_agreeing_upon_the_event_is_neither_necessary_nor_sufficient_for_rectitude {Agent Event : Type}
    (dutiful impious : Agent)
    (outcome : Agent → Event)
    (ordained : Event)
    (upright : Agent → Prop)
    (piety : upright dutiful)
    (life : outcome dutiful ≠ ordained)
    (greed : ¬ upright impious)
    (death : outcome impious = ordained) :
    (¬ (∀ a, outcome a = ordained → upright a) ∧ ¬ (∀ a, upright a → outcome a = ordained)) ∧ dutiful ≠ impious := by
  have limits := Lombard.agreement_on_outcome_does_not_measure_good_will dutiful impious outcome ordained upright piety life greed death
  exact ⟨limits,fun e => greed (e ▸ piety)⟩

/-- I–II.19.10 co., s.c. 2–3 and ad 5–6. The judge and spouse each have a charge proportionate to their apprehension. Their proper respect for the common end is a necessary premise of the case. Contradiction of whole volitions requires opposition under the same aspect. -/
theorem the_judge_and_the_family_member_can_will_opposite_events_in_their_respective_offices {Agent Object : Type}
    (judge family : Agent)
    (sentence preservation : Object)
    (intends suited ordered : Agent → Object → Prop)
    (upright : Agent → Prop)
    (civic : intends judge sentence ∧ suited judge sentence ∧ ordered judge sentence)
    (domestic : intends family preservation ∧ suited family preservation ∧ ordered family preservation)
    (norm : ∀ a g, intends a g → suited a g → ordered a g → upright a)
    (opposed : sentence ≠ preservation) :
    (upright judge ∧ upright family) ∧ ¬ (∀ a b x y, upright a → upright b → intends a x → intends b y → x = y) := by
  have both := Aquinas.MoralGoodWill.opposite_material_objects_and_right_wills intends suited ordered upright judge family sentence preservation civic domestic norm opposed
  exact ⟨⟨both.1,both.2.1⟩,fun law => both.2.2 (law _ _ _ _ both.1 both.2.1 civic.1 domestic.1)⟩

/-- I–II.19.10 arg. 1 and ad 1. A person knows the general aspect of good without apprehending a particular decree. Aquinas separately describes the blessed as seeing the order to God’s will in each object they will. -/
theorem an_unknown_particular_cannot_be_required_by_a_rule_that_presupposes_apprehension {Agent Event : Type}
    (wayfarer blessed : Agent)
    (particular : Event)
    (knows oughtToMatch seesOrder wills conformsHere : Agent → Event → Prop)
    (unknown : ¬ knows wayfarer particular)
    (apprehension : ∀ a e, oughtToMatch a e → knows a e)
    (glory : ∀ e, wills blessed e → seesOrder blessed e)
    (vision : ∀ e, seesOrder blessed e → conformsHere blessed e) :
    ¬ oughtToMatch wayfarer particular ∧ (∀ e, wills blessed e → conformsHere blessed e) := by
  exact ⟨fun h => unknown (apprehension _ _ h),fun e h => vision _ (glory _ h)⟩

/-- I–II.19.10 arg. 2–3 and replies. Under the theological premise that God wills salvation, what is willed under the order of justice need not be wanted under the aspect of death or condemnation. Filial piety can therefore remain intact. -/
theorem willing_justice_and_the_preservation_of_order_does_not_require_wishing_for_death_as_death {Agent : Type}
    (person : Agent)
    (approvesJustice approvesOrder desiresDeath fulfills : Agent → Prop)
    (rightEnd : approvesJustice person ∧ approvesOrder person)
    (pious : ¬ desiresDeath person)
    (sufficientOrder : ∀ a, approvesJustice a → approvesOrder a → fulfills a) :
    fulfills person ∧ ¬ (∀ a, fulfills a → desiresDeath a) := by
  have h := sufficientOrder _ rightEnd.1 rightEnd.2
  exact ⟨h,fun law => pious (law _ h)⟩

/-- I–II.19.10 co. The creature receives a particular inclination from God as efficient cause and can seek a particular good for the divine common good as end. Charity adds a likeness in form arising from willing from love ordered to the last end. -/
theorem the_inclination_received_from_god_and_the_common_end_explain_two_kinds_of_conformity {Act : Type}
    (wish : Act)
    (received forCommon loves fromCharity efficientConformity finalConformity : Act → Prop)
    (inclination : received wish)
    (aim : forCommon wish)
    (source : ∀ a, received a → efficientConformity a)
    (endOfChoice : ∀ a, forCommon a → finalConformity a)
    (charitable : fromCharity wish)
    (form : ∀ a, fromCharity a → loves a ∧ forCommon a) :
    (efficientConformity wish ∧ finalConformity wish) ∧ (loves wish ∧ finalConformity wish) := by
  have charity := form _ charitable
  exact ⟨⟨source _ inclination,endOfChoice _ aim⟩,charity.1,endOfChoice _ charity.2⟩

/-- I–II.19.10 s.c. 3 and ad 6. A parent may reject one outcome under the aspect of family loss and a judge favor it under the aspect of justice. Genuine repugnance requires opposite attitudes under a common aspect. -/
theorem opposite_attitudes_under_distinct_aspects_do_not_imply_a_shared_aspect_of_conflict :
    ∃ approves refuses : Bool → Prop, (∃ a, approves a) ∧ (∃ a, refuses a) ∧
      ¬ (∃ a, approves a ∧ refuses a) := by
  refine ⟨(· = true),(· = false),⟨true,rfl⟩,⟨false,rfl⟩,?_⟩
  rintro ⟨a,ha,fa⟩
  cases ha
  contradiction

end Aquinas.HowAHumanWillConformsToTheDivineWill
