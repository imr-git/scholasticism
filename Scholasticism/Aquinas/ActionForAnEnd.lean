import Scholasticism.Aquinas.MoralLastEnd
import Scholasticism.Aquinas.DivineGoodness

namespace Aquinas.ActionForAnEnd

/-- I-II.1.1 arg. 1 and ad 1. Intending the finished work can precede
    execution of the means, although the finished work comes last in
    execution. An order on events need not reverse either priority. -/
theorem first_in_intention_can_be_last_in_execution :
    ∃ (intended executed : Bool → Nat), intended true < intended false ∧ executed false < executed true :=
  ⟨fun final => if final then 0 else 1, fun final => if final then 1 else 0, by decide, by decide⟩

/-- I-II.1.1 arg. 2 and ad 2. A voluntary activity sought for its own
    sake may be commanded by the will. An elicited act of willing has
    an appetible object prior as object, as seeing presupposes something
    visible. Hence it cannot itself supply the first appetible as such. -/
theorem willing_a_commanded_activity_as_end_requires_no_further_end_of_that_activity {A : Type}
    (a : A) (voluntary commanded elicited first : A → Prop) (intends prior : A → A → Prop)
    (humanEnd : voluntary a ∧ first a) (division : ∀ x, voluntary x → commanded x ∨ elicited x)
    (object : ∀ w, elicited w → ∃ x, intends w x ∧ prior x w)
    (primary : ∀ x y, first x → ¬ prior y x)
    (command : ∀ x, commanded x → ∃ w, elicited w ∧ intends w x) :
    commanded a ∧ ¬ elicited a ∧ ∃ w, elicited w ∧ intends w a := by
  have notWilling : ¬ elicited a := by
    intro h
    obtain ⟨x, _, earlier⟩ := object a h
    exact primary a x humanEnd.2 earlier
  have chosen := (division a humanEnd.1).resolve_right notWilling
  exact ⟨chosen, notWilling, command a chosen⟩

/-- I-II.1.1 arg. 3 and ad 3. A movement of the hand while attending
    to something else can have an imagined end without having one set
    by reason. Such an act of a human falls outside the narrower domain. -/
theorem an_imagined_end_can_belong_to_a_movement_outside_deliberated_human_action {A G : Type}
    (movement : A) (personsAct proper rationallySet : A → Prop) (imagined : A → G → Prop)
    (gesture : personsAct movement) (image : ∃ g, imagined movement g)
    (criterion : ∀ a, proper a → rationallySet a) (inattention : ¬ rationallySet movement) :
    personsAct movement ∧ (∃ g, imagined movement g) ∧ ¬ proper movement :=
  ⟨gesture, image, fun h => inattention (criterion movement h)⟩

/-- I-II.1.1 s.c. If the end is the principle of practical acts,
    derivation from that principle ranges over acts of the operative
    genus. This application keeps its domain explicit. -/
theorem a_practical_act_derives_from_an_end_as_principle_of_its_order {A G : Type}
    (proper practical : A → Prop) (principle : G → Prop) (derives aims : A → G → Prop)
    (scope : ∀ a, proper a → practical a) (aristotle : ∀ a, practical a → ∃ g, principle g ∧ derives a g)
    (finality : ∀ a g, principle g → derives a g → aims a g) :
    ∀ a, proper a → ∃ g, principle g ∧ aims a g := by
  intro a h
  obtain ⟨g, p, d⟩ := aristotle a (scope a h)
  exact ⟨g, p, finality a g p d⟩

/-- I-II.1.1 co. Mastery is expressed through reason and will. It
    supplies the antecedent needed to apply the earlier object-of-will
    argument to a particular action. -/
theorem acting_under_rational_mastery_gives_an_intended_good {A G : Type}
    (a : A) (proper master deliberate : A → Prop) (elicited intended : A → G → Prop)
    (act : proper a) (domain : ∀ v, proper v → master v) (freedom : ∀ v, master v → deliberate v)
    (will : ∀ v, deliberate v → ∃ g, elicited v g) (object : ∀ v g, elicited v g → intended v g) :
    master a ∧ ∃ g, intended a g :=
  ⟨domain a act, Aquinas.MoralLastEnd.human_act_for_an_end proper deliberate elicited intended
    (fun x h => freedom x (domain x h)) will object act⟩

/-- I-II.1.2 arg. 1 and ad 1. The subject who acts at another's
    command can carry out an act without knowing the director's end. -/
theorem receiving_direction_to_an_end_can_leave_the_directors_end_unknown {E G : Type}
    (director subject : E) (g : G) (orders : E → E → G → Prop) (aims knows : E → G → Prop)
    (command : orders director subject g) (execution : ∀ a b x, orders a b x → aims b x)
    (unaware : ¬ knows subject g) :
    aims subject g ∧ ¬ (∀ a x, aims a x → knows a x) :=
  ⟨execution _ _ _ command, fun all => unaware (all _ _ (execution _ _ _ command))⟩

/-- I-II.1.2 arg. 2, s.c. and ad 2. Distinguish the source of an
    ordering from the subject ordered. Nature can act for a determinate
    end while the source of the direction is rational. -/
theorem an_irrational_agents_inclination_can_be_ordered_by_another {E G : Type}
    (a : E) (acts rational : E → Prop) (determined choice inclination : E → G → Prop)
    (directs : E → E → G → Prop)
    (effect : ∀ x, acts x → ∃ g, determined x g)
    (division : ∀ x g, determined x g → choice x g ∨ inclination x g)
    (reason : ∀ x g, choice x g → rational x) (acting : acts a) (nonrational : ¬ rational a)
    (direction : ∀ x g, inclination x g → ∃ y, rational y ∧ directs y x g) :
    ∃ g y, determined a g ∧ inclination a g ∧ directs y a g ∧ y ≠ a := by
  obtain ⟨g, actual, natural⟩ := Aquinas.MoralLastEnd.nonrational_directed acts rational determined choice
    inclination effect division reason acting nonrational
  obtain ⟨y, r, dir⟩ := direction _ _ natural
  exact ⟨g, y, actual, natural, dir, fun same => nonrational (same ▸ r)⟩

/-- I-II.1.2 co. When matter has acquired a new form, it has been
    brought to act by an agent. Actual production presupposes some
    determination with the character of an end. Removing every such
    determination precludes that agent's actualization of this matter. -/
theorem removing_every_final_determination_excludes_the_induction_of_a_form {M F E : Type}
    (m : M) (f : F) (acquires : M → F → Prop) (moves : E → M → F → Prop) (directed : E → F → Prop)
    (actualization : ∀ s q, acquires s q → ∃ a, moves a s q)
    (determination : ∀ a s q, moves a s q → directed a q) :
    (acquires m f → ∃ a, moves a m f ∧ directed a f) ∧
    ((∀ a, ¬ directed a f) → ¬ acquires m f) := by
  have middle : acquires m f → ∃ a, moves a m f ∧ directed a f := by
    intro formed
    obtain ⟨a, motion⟩ := actualization m f formed
    exact ⟨a, motion, determination _ _ _ motion⟩
  exact ⟨middle, fun none formed => by
    obtain ⟨a, _, aim⟩ := middle formed
    exact none a aim⟩

/-- I-II.1.2 co. and ad 3. Sensitive appetite can apprehend the
    particular good at which it aims without apprehending good
    universally. The universal object distinguishes will from such appetite. -/
theorem apprehending_a_particular_good_suffices_for_sense_without_giving_rational_will {E G : Type}
    (animal : E) (g : G) (apprehends seeks : E → G → Prop) (universal hasWill : E → Prop)
    (perceives : apprehends animal g) (appetite : seeks animal g) (particularOnly : ¬ universal animal)
    (criterion : ∀ a, hasWill a → universal a) :
    (∃ x, apprehends animal x ∧ seeks animal x) ∧ ¬ hasWill animal :=
  ⟨⟨g, perceives, appetite⟩, fun w => particularOnly (criterion animal w)⟩

/-- I-II.1.2 ad 3. Distinct civic offices may serve one common good
    without each official grasping or choosing the whole order.
    Applying the analogy to nature requires the premise of a universal
    cause ordering all particular inclinations. -/
theorem a_common_end_can_order_offices_with_different_particular_ends {E G : Type}
    (a b : E) (common : G) (duty : E → G) (orderedTo : G → G → Prop) (office : E → Prop)
    (ra : office a) (rb : office b) (different : duty a ≠ duty b)
    (government : ∀ x, office x → orderedTo (duty x) common) :
    ∃ x y, x ≠ y ∧ orderedTo x common ∧ orderedTo y common :=
  ⟨duty a, duty b, different, government a ra, government b rb⟩

/-- I-II.1.2 co. If complete indifference left the agent's productive
    direction the same for two incompatible outcomes of one exercise,
    it would fail to explain its producing precisely this one. The
    indifference principle is the metaphysical premise of the argument. -/
theorem producing_one_of_two_incompatible_effects_excludes_complete_indifference {F : Type}
    (this other : F) (produced : F → Prop) (determinate : Prop) (actual : produced this)
    (incompatible : produced this → ¬ produced other)
    (indifference : ¬ determinate → (produced this ↔ produced other)) : determinate := by
  exact Classical.byContradiction (fun none => incompatible actual ((indifference none).mp actual))

/-- I-II.1.2 arg. 1 and ad 1. The first part has already distinguished
    appetite for a likeness of the first good from cognition of that
    good. Direction by the higher knower supplies the natural case. -/
theorem the_higher_knower_can_order_natural_appetite_without_knowledge_by_its_subject {E F : Type}
    (g x guide : E) (creature : E → Prop) (acts : E → E → Prop) (completion : E → F)
    (likeness : F → E → Prop) (desires knowsEnd : E → F → Prop) (knows directs : E → E → Prop)
    (first : ∀ y, creature y → acts g y) (source : ∀ a y, acts a y → likeness (completion y) a)
    (appetite : ∀ y, creature y → desires y (completion y)) (natural : creature x)
    (guidance : directs guide x ∧ knowsEnd guide (completion x)) (unaware : ¬ knows x g) :
    (∃ a f, directs a x ∧ desires x f ∧ likeness f g) ∧ ¬ knows x g := by
  obtain ⟨⟨f, desired, similar⟩, ⟨a, guides, _⟩, ignorant⟩ :=
    Aquinas.DivineGoodness.natural_appetite_for_a_likeness_can_have_an_extrinsic_knower
      g x guide creature acts completion likeness desires knowsEnd knows directs first source appetite natural guidance unaware
  exact ⟨⟨a, f, guides, desired, similar⟩, ignorant⟩

end Aquinas.ActionForAnEnd
