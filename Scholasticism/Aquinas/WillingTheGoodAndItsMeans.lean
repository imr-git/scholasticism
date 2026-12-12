import Scholasticism.Aquinas.OrderOfMoralInquiry

namespace Aquinas.WillingTheGoodAndItsMeans

/-- I–II.8.1 arg. 1 and ad 1. Change the mode in which the power concerns its object. This countermodel allows both orientations while refuting pursuit of both. -/
theorem a_single_power_can_reach_opposites_by_pursuit_and_aversion :
    ∃ (pursues avoids : Bool → Prop), (∀ x, pursues x ∨ avoids x) ∧ pursues true ∧ avoids false ∧ ¬ pursues false ∧ ¬ (∀ x, pursues x) := by
  refine ⟨fun x => x = true, fun x => x = false, ?_, rfl, rfl, Bool.noConfusion, ?_⟩
  · intro x
    cases x <;> simp
  · intro all
    exact Bool.noConfusion (all false)

/-- I–II.8.1 arg. 2 and ad 2. Speech and silence can each be chosen under suitable descriptions. Opposition by itself supplies no sufficient condition for pursuit. -/
theorem contrary_actions_can_both_be_eligible_while_evil_as_such_is_excluded {Object : Type}
    (speech silence evilAsEvil : Object)
    (opposes : Object → Object → Prop)
    (appearsGood eligible : Object → Prop)
    (opposition : opposes speech silence)
    (one : appearsGood speech)
    (other : appearsGood silence)
    (underEvil : ¬ appearsGood evilAsEvil)
    (scope : ∀ x, eligible x ↔ appearsGood x) :
    opposes speech silence ∧ eligible speech ∧ eligible silence ∧ ¬ eligible evilAsEvil ∧ speech ≠ evilAsEvil := by
  exact ⟨opposition, (scope _).mpr one, (scope _).mpr other,
    fun h => underEvil ((scope _).mp h), fun h => underEvil (h ▸ one)⟩

/-- I–II.8.1 s.c. and co. A false appearance can govern the will. In the natural inclination being compared, the form belongs to the thing. Dionysius’s restriction needs the formal aspect of appetite. -/
theorem a_mistaken_volition_separates_real_form_from_apprehended_suitability {Object Subject : Type}
    (person : Subject)
    (choice : Object)
    (wills suitable appears : Subject → Object → Prop)
    (realGood naturallySought : Object → Prop)
    (inclination : ∀ x y, wills x y → suitable x y)
    (presentation : ∀ x y, suitable x y → appears x y)
    (chosen : wills person choice)
    (mistake : ¬ realGood choice)
    (naturalForm : ∀ x, naturallySought x → realGood x) :
    appears person choice ∧ ¬ naturallySought choice ∧ ¬ (∀ x y, wills x y → realGood y) := by
  obtain ⟨seen, lacks⟩ := Aquinas.MoralObjects.apparent_good_as_object wills suitable appears realGood person choice inclination presentation chosen mistake
  exact ⟨seen, fun n => lacks (naturalForm _ n), fun all => lacks (all _ _ chosen)⟩

/-- I–II.8.1 arg. 3 and ad 3. An omission and a future performance can each be apprehended as good while the act that is omitted or anticipated is absent now. The latter event can become actual. -/
theorem an_omission_and_a_future_good_can_be_objects_of_present_willing {Content : Type}
    (omit future : Content)
    (occursNow occursLater inReason apprehendedGood willed : Content → Prop)
    (notNow : ¬ occursNow future)
    (later : occursLater future)
    (omitted : ¬ occursLater omit)
    (negative : willed omit)
    (anticipation : willed future)
    (presentation : ∀ x, willed x → apprehendedGood x)
    (intentional : ∀ x, apprehendedGood x → inReason x) :
    omit ≠ future ∧ inReason omit ∧ inReason future ∧ ¬ (∀ x, willed x → occursNow x) := by
  exact ⟨fun h => omitted (h ▸ later), intentional _ (presentation _ negative),
    intentional _ (presentation _ anticipation), fun h => notNow (h _ anticipation)⟩

/-- I–II.8.2 arg. 1, co. and ad 1. Aristotle’s end-only formula governs simple willing. The faculty reaches instrumental goods under the very reason that orders them to an end. -/
theorem the_power_can_include_a_means_which_the_simple_act_does_not_take_for_itself {Good : Type}
    (last means : Good)
    (intrinsic useful good inRange soughtForItself : Good → Prop)
    (endGood : intrinsic last)
    (usable : useful means)
    (derivativeOnly : ¬ intrinsic means)
    (own : ∀ x, intrinsic x → good x)
    (derived : ∀ x, useful x → good x)
    (faculty : ∀ x, good x → inRange x)
    (simple : ∀ x, soughtForItself x → intrinsic x) :
    inRange last ∧ inRange means ∧ means ≠ last ∧ ¬ soughtForItself means ∧ ¬ (∀ x, inRange x → soughtForItself x) := by
  obtain ⟨lastIn, meansIn, distinct⟩ := Aquinas.OrderOfMoralInquiry.the_scope_of_will_extends_to_means_with_only_derivative_goodness last means intrinsic useful good inRange endGood usable derivativeOnly own derived faculty
  have no := fun h => derivativeOnly (simple means h)
  exact ⟨lastIn, meansIn, distinct, no, fun h => no (h _ meansIn)⟩

/-- I–II.8.2 arg. 2 and ad 2. The useful receives its goodness by reference to an end. A criterion for coordinate kinds, such as sound and color, does not apply merely because two objects differ in kind. -/
theorem different_categories_force_a_division_of_powers_only_with_an_independence_premise {Kind Object : Type}
    (worthy useful : Object)
    (kind : Object → Kind)
    (through coordinate commonPower : Object → Object → Prop)
    (categories : kind worthy ≠ kind useful)
    (order : through useful worthy)
    (dependent : ∀ x y, through x y → ¬ coordinate y x)
    (rangeRule : ∀ x y, through x y → commonPower y x) :
    ¬ coordinate worthy useful ∧ commonPower worthy useful ∧ ¬ (∀ x y, kind x ≠ kind y → ¬ commonPower x y) := by
  have joint := rangeRule _ _ order
  exact ⟨dependent _ _ order, joint, fun all => all _ _ categories joint⟩

/-- I–II.8.2 arg. 3 and ad 3. The pilot executes navigation and commands construction. The builder executes construction for navigation. Distinct practical habits can consider the same two objects. -/
theorem command_and_execution_distinguish_the_pilot_and_builder_while_both_consider_the_voyage {Art Work : Type}
    (pilot builder : Art)
    (voyage construction : Work)
    (executes commands ordersTo considers : Art → Work → Prop)
    (steers : executes pilot voyage)
    (commissions : commands pilot construction)
    (builds : executes builder construction)
    (purpose : ordersTo builder voyage)
    (division : ¬ executes builder voyage)
    (practical : ∀ a x, executes a x ∨ commands a x ∨ ordersTo a x → considers a x) :
    pilot ≠ builder ∧ considers pilot voyage ∧ considers pilot construction ∧ considers builder voyage ∧ considers builder construction := by
  exact ⟨fun h => division (h ▸ steers), practical _ _ (Or.inl steers),
    practical _ _ (Or.inr (Or.inl commissions)), practical _ _ (Or.inr (Or.inr purpose)), practical _ _ (Or.inl builds)⟩

/-- I–II.8.2 s.c. and I–II.8.3 ad 3. A journey that reaches its end witnesses the common power. A halted journey tests the stronger inference about every execution. -/
theorem one_power_can_cover_the_intermediate_and_terminus_without_every_journey_reaching_its_end {Journey Object : Type}
    (complete halted : Journey)
    (middle terminus : Object)
    (reaches : Journey → Object → Prop)
    (withinPower : Object → Prop)
    (traverses : reaches complete middle)
    (arrives : reaches complete terminus)
    (stops : reaches halted middle)
    (short : ¬ reaches halted terminus)
    (scope : ∀ j x, reaches j x → withinPower x) :
    withinPower middle ∧ withinPower terminus ∧ complete ≠ halted ∧ ¬ (∀ j, reaches j middle → reaches j terminus) := by
  exact ⟨scope _ _ traverses, scope _ _ arrives, fun h => short (h ▸ arrives),
    fun h => short (h _ stops)⟩

/-- I–II.8.3 arg. 1, co. and ad 1. A patient wants health before deciding to hire a physician. End as the reason for the means and end considered absolutely entail different claims of numerical identity. -/
theorem a_later_choice_and_its_end_can_belong_to_one_act_while_the_prior_desire_stands_alone {Act Good : Type}
    (first later : Act)
    (health physician : Good)
    (seeks asReason : Act → Good → Prop)
    (time : Act → Nat)
    (initial : seeks first health)
    (undecided : ¬ seeks first physician)
    (decision : seeks later physician)
    (medical : ∀ a, seeks a physician → asReason a health)
    (motive : ∀ a g, asReason a g → seeks a g)
    (sequence : time first < time later) :
    first ≠ later ∧ time first < time later ∧ (seeks later physician ∧ asReason later health ∧ seeks later health) ∧ ¬ (∀ a, seeks a health → seeks a physician) := by
  obtain ⟨initialEnd, laterEnd, laterMeans, separate⟩ := Aquinas.MoralObjects.willing_end_and_willing_means seeks asReason first later health physician initial undecided decision medical motive
  exact ⟨separate, sequence, ⟨laterMeans, medical later laterMeans, laterEnd⟩, fun h => undecided (h _ initialEnd)⟩

/-- I–II.8.3 arg. 2 and ad 2. The same seeing contains illumination when color is seen. A separate seeing of light supplies an explicit exception to the converse. The same implication holds of willing means for an end. -/
theorem seeing_a_color_with_light_and_seeing_light_alone_determine_only_one_implication {Act : Type}
    (lit bare : Act)
    (seesColor seesLight : Act → Prop)
    (color : seesColor lit)
    (condition : ∀ a, seesColor a → seesLight a)
    (light : seesLight bare)
    (alone : ¬ seesColor bare) :
    (seesColor lit ∧ seesLight lit) ∧ lit ≠ bare ∧ ¬ (∀ a, seesLight a → seesColor a) := by
  exact ⟨⟨color, condition _ color⟩, fun h => alone (h ▸ color), fun h => alone (h _ light)⟩

/-- I–II.8.3 arg. 3 and ad 3. The will can stop with an end before selecting a means. Execution can stop after the means before attaining the end. Two cases independently test the converses. -/
theorem the_order_of_intention_and_the_order_of_execution_can_stop_at_different_points {Case : Type}
    (undecided attempted : Case)
    (wantsEnd selectsMeans doesMeans obtainsEnd : Case → Prop)
    (endOnly : wantsEnd undecided)
    (noChoice : ¬ selectsMeans undecided)
    (performance : doesMeans attempted)
    (unfulfilled : ¬ obtainsEnd attempted)
    (choice : ∀ c, doesMeans c → selectsMeans c)
    (motive : ∀ c, selectsMeans c → wantsEnd c) :
    undecided ≠ attempted ∧ wantsEnd attempted ∧ ¬ (∀ c, wantsEnd c → selectsMeans c) ∧ ¬ (∀ c, doesMeans c → obtainsEnd c) := by
  have selected := choice _ performance
  exact ⟨fun h => noChoice (h ▸ selected), motive _ selected, fun h => noChoice (h _ endOnly),
    fun h => unfulfilled (h _ performance)⟩

/-- I–II.8.2 co. and I–II.8.3 co., ad 3 and ad 4. Compare a principle accepted by itself with the same principle considered in assenting to a conclusion through it. Difference of objects is compatible with unity of the latter act. -/
theorem an_assent_to_a_conclusion_can_include_its_principle_although_the_principle_can_be_grasped_alone {Act Object : Type}
    (simple demonstrative : Act)
    (principle conclusion : Object)
    (grasps : Act → Object → Prop)
    (because : Act → Object → Object → Prop)
    (known : grasps simple principle)
    (openConclusion : ¬ grasps simple conclusion)
    (derivation : because demonstrative conclusion principle)
    (judgment : ∀ a x y, because a x y → grasps a x ∧ grasps a y) :
    principle ≠ conclusion ∧ simple ≠ demonstrative ∧ grasps demonstrative principle ∧ grasps demonstrative conclusion ∧ ¬ (∀ a, grasps a principle → grasps a conclusion) := by
  obtain ⟨concluded, reason⟩ := judgment _ _ _ derivation
  exact ⟨fun h => openConclusion (h ▸ known), fun h => openConclusion (h ▸ concluded),
    reason, concluded, fun h => openConclusion (h _ known)⟩

/-- A volition described by the end sought and, when determined, the means
    taken for that end. Here the motive is part of the description of the act. -/
inductive Volition (Good : Type) where
  | forItself (goal : Good)
  | byMeans (goal means : Good)

def Volition.goal {Good : Type} : Volition Good → Good
  | .forItself g => g
  | .byMeans g _ => g

def Volition.selectsFor {Good : Type} : Volition Good → Good → Good → Prop
  | .forItself _, _, _ => False
  | .byMeans g m, means, goal => m = means ∧ g = goal

/-- I–II.8.3 arg. 1, s.c., co., ad 1 and ad 4. Under this representation,
    an act selecting a means for an end is uniquely determined as such,
    and a different act of willing that end alone is always available. -/
theorem a_means_willed_for_an_end_fixes_the_motive_without_exhausting_the_acts_that_seek_that_end
    {Good : Type} (g m : Good) :
    (∀ a : Volition Good, a.selectsFor m g ↔ a = .byMeans g m) ∧
    (∀ a : Volition Good, a.selectsFor m g → a.goal = g) ∧
    (∃ a : Volition Good, a.goal = g ∧ ¬ ∃ x, a.selectsFor x g) := by
  refine ⟨?_, ?_, .forItself g, rfl, ?_⟩
  · intro a
    cases a <;> simp [Volition.selectsFor, and_comm]
  · intro a h
    cases a with
    | forItself _ => exact False.elim h
    | byMeans last _ => exact h.2
  · rintro ⟨_, h⟩
    exact h

end Aquinas.WillingTheGoodAndItsMeans
