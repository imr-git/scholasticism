import Scholasticism.Aquinas.IntegralHumanity
import Scholasticism.Aquinas.IntellectualFaculty
import Scholasticism.Aquinas.Vision
import Scholasticism.Aquinas.FullnessOfGrace

namespace Aquinas.KnowledgeInChrist

/-- III.9.1. A rational soul can be perfected by a created act proper to it.
    Mere presence of the divine act does not supply the operation according
    to the human soul. The latter has an actualized intellectual capacity. -/
theorem a_perfected_human_intellect_has_an_act_of_its_own {Act : Type}
    (knows created proper divine : Act → Prop) (humanAct : ∃ a, proper a ∧ knows a)
    (recipient : ∀ a, proper a → created a) (uncreated : ∀ a, divine a → ¬ created a) :
    ∃ a, knows a ∧ created a ∧ ¬ divine a := by
  obtain ⟨a, human, understood⟩ := humanAct
  have finiteAct := recipient a human
  exact ⟨a,understood,finiteAct,fun h => uncreated a h finiteAct⟩

/-- III.9.1. Aquinas's third ground treats knowing first principles as a
    natural intellectual perfection common to the assumed human nature. -/
theorem the_assumed_nature_retains_knowledge_of_first_principles {N : Type}
    (intact natural knows : N → Prop) (christ : N) (integrity : intact christ)
    (firstPrinciples : ∀ n, intact n → natural n) (intellectual : ∀ n, natural n → knows n) :
    knows christ := intellectual christ (firstPrinciples christ integrity)

/-- III.9.2. An agent leading another from potency to beatific vision
    must have the relevant actuality. Receptive capacity is compatible
    with dependence on a principle exceeding the soul's unaided power. -/
theorem leading_another_to_vision_requires_actuality {Soul : Type}
    (mediator disciple : Soul) (leads : Soul → Soul → Prop) (capable sees : Soul → Prop)
    (action : leads mediator disciple) (capacity : capable disciple)
    (agentActual : ∀ a b, leads a b → capable b → sees a) : sees mediator :=
  agentActual mediator disciple action capacity

theorem receptive_capacity_can_exceed_unaided_power :
    ∃ (receives byItself : Bool → Prop), receives true ∧ ¬ byItself true ∧
      ¬ (∀ s, receives s → byItself s) :=
  ⟨fun _ => True, fun _ => False, True.intro, id, fun rule => rule true True.intro⟩

/-- III.9.3. A form proportionate to a human intellect can represent
    something in its own nature while the same thing is known in the Word.
    A disposition whose essence excludes vision (faith) behaves differently. -/
theorem knowing_in_the_word_and_through_a_created_species :
    ∃ (vision throughSpecies faith : Bool → Prop), vision true ∧ throughSpecies true ∧
      (∀ p, faith p → ¬ vision p) ∧ ¬ (∀ p, vision p → ¬ throughSpecies p) :=
  ⟨fun p => p = true, fun _ => True, fun p => p = false, rfl, True.intro,
    by rintro _ rfl; exact Bool.noConfusion, fun rule => rule true rfl True.intro⟩

/-- III.9.4. Experiential knowledge requires the act of the agent intellect
    and its reception. I.79.3 supplies the actualizing
    principle once the proper operation on a phantasm is specified. -/
theorem abstraction_supplies_an_acquired_intelligible {Agent Form : Type}
    (image : Form) (potential understood received : Form → Prop) (abstracts : Agent → Form → Prop)
    (agentPower : Agent → Prop) (sensible : potential image) (act : understood image)
    (reduction : ∀ f, potential f → understood f → ∃ a, abstracts a f)
    (office : ∀ a f, abstracts a f → agentPower a)
    (receptive : ∀ a f, abstracts a f → received f) :
    ∃ a, agentPower a ∧ abstracts a image ∧ received image := by
  obtain ⟨a, faculty, works⟩ := Aquinas.Prima.an_actual_intelligible_requires_an_actualizing_principle
    Agent Form image potential understood abstracts agentPower sensible act reduction office
  exact ⟨a,faculty,works,receptive a image works⟩

/-- III.9.4 ad 1. Discovery and learning from a human master are distinct
    ways of acquiring knowledge. One can discover without such teaching. -/
theorem discovery_is_one_way_of_acquiring_knowledge :
    ∃ (discovers taught acquired : Bool → Prop),
      (∀ a, acquired a ↔ discovers a ∨ taught a) ∧ acquired true ∧ ¬ taught true :=
  ⟨fun a => a = true, fun a => a = false, fun a => a = true ∨ a = false,
    fun _ => Iff.rfl, Or.inl rfl, Bool.noConfusion⟩

/-- III.10.1. The subject sees the essence; the created character of the
    participating soul is preserved in personal union. Apply I.12.7 to
    exclude comprehensive vision while preserving actual vision. -/
theorem seeing_the_essence_without_comprehending_it {Soul : Type}
    (christ : Soul) (created sees comprehends unlimited : Soul → Prop)
    (soul : created christ) (vision : sees christ)
    (finite : ∀ s, created s → ¬ unlimited s) (adequacy : ∀ s, comprehends s → unlimited s) :
    sees christ ∧ ¬ comprehends christ :=
  ⟨vision, Aquinas.Prima.vision_falls_short_of_comprehension Soul created comprehends unlimited
    finite adequacy christ soul⟩

/-- III.10.2. The judge knows everything actual under his jurisdiction.
    Knowing every created potentiality still leaves a divine possibility
    outside that scope, by the non-exhaustion argument of I.12.8. -/
theorem the_judges_scope_and_unactualized_divine_possibilities {Soul Effect : Type}
    (christ : Soul) (created comprehends : Soul → Prop) (actual createdPossible possible : Effect → Prop)
    (judges : Effect → Prop) (knows : Soul → Effect → Prop) (soul : created christ)
    (jurisdiction : ∀ e, actual e → judges e) (office : ∀ e, judges e → knows christ e)
    (creature : ∀ e, createdPossible e → knows christ e)
    (exhaustive : ∀ s, (∀ e, possible e → knows s e) → comprehends s)
    (finite : ∀ s, created s → ¬ comprehends s) :
    (∀ e, actual e → knows christ e) ∧ (∀ e, createdPossible e → knows christ e) ∧
      ∃ e, possible e ∧ ¬ actual e ∧ ¬ createdPossible e ∧ ¬ knows christ e := by
  obtain ⟨e,p,unknown⟩ := Aquinas.Prima.all_possible_effects_would_comprehend_power
    Soul Effect created comprehends possible knows exhaustive finite christ soul
  exact ⟨fun x h => office x (jurisdiction x h),creature,e,p,
    fun h => unknown (office e (jurisdiction e h)),fun h => unknown (creature e h),unknown⟩

/-- III.10.3. Each finite list bound leaves further potential outcomes.
    Knowing a single power and the rule for its outcomes is different from
    inspecting an actually completed succession of occurrences. -/
theorem knowing_potentialities_through_a_single_power (knownPower : Prop)
    (knowsOutcome : Nat → Prop) (power : knownPower) (rule : ∀ n, knownPower → knowsOutcome n) :
    (∀ n, knowsOutcome n) ∧ (∀ bound, ∃ n, bound < n ∧ knowsOutcome n) :=
  ⟨fun n => rule n power, fun bound => ⟨bound+1,Nat.lt_succ_self _,rule _ power⟩⟩

/-- III.10.3 ad 3. An inexhaustible family can be properly contained in
    another domain. Indices paired with two tags represent the two number
    families of Aquinas's even-and-odd example; no cardinal inequality
    between countable sets is claimed. -/
theorem an_unbounded_family_can_be_properly_contained :
    ∃ family : Nat × Bool → Prop, (∀ n : Nat, family (n,true)) ∧
      (∀ n : Nat, ¬ family (n,false)) ∧ (∀ n : Nat, ∃ m, n < m ∧ family (m,true)) :=
  ⟨fun x => x.2 = true,fun _ => rfl,fun _ => Bool.noConfusion,
    fun n => ⟨n+1,Nat.lt_succ_self _,rfl⟩⟩

/-- III.10.4. The rank of a recipient's vision can derive from personal
    nearness to the Word via participated light, with the same essence as
    object for all. Strict superiority needs both strict comparison laws. -/
theorem greater_participated_light_and_more_perfect_vision {Soul : Type}
    (christ : Soul) (near light sight : Soul → Nat) (other : Soul → Prop)
    (closer : ∀ s, other s → near s < near christ)
    (influx : ∀ p q, near p < near q → light p < light q)
    (vision : ∀ p q, light p < light q → sight p < sight q) :
    ∀ s, other s → sight s < sight christ :=
  fun s h => vision s christ (influx s christ (closer s h))

/-- III.9.3. Taking an object within the receptive range, the perfection
    premise rules out leaving it merely potential. The impressed form
    actualizes the intellect in the mode proportionate to the human soul. -/
theorem an_impressed_form_actualizes_receptive_capacity {O F : Type}
    (within known : O → Prop) (impressed : F → Prop) (represents : F → O → Prop)
    (perfected : ∀ x, within x → ∃ f, impressed f ∧ represents f x)
    (actualizes : ∀ f x, impressed f → represents f x → known x) :
    ∀ x, within x → known x := by
  intro x range
  obtain ⟨f, received, object⟩ := perfected x range
  exact actualizes f x received object

/-- III.9.4. Retention of the agent intellect, the ban on an idle natural
    power, and specification of its proper operation force a genuinely
    abstracted form, independently of any teacher. -/
theorem the_agent_intellect_would_otherwise_be_idle {F : Type}
    (retained exercises : Prop) (abstracted received : F → Prop) (integrity : retained)
    (notIdle : retained → exercises) (proper : exercises → ∃ f, abstracted f)
    (reception : ∀ f, abstracted f → received f) : ∃ f, abstracted f ∧ received f := by
  obtain ⟨f, abstraction⟩ := proper (notIdle integrity)
  exact ⟨f, abstraction, reception f abstraction⟩

/-- III.10.3. Aquinas explicitly relies on a finite number of actually
    generated things across all time. Under an index bound for actuality
    and the availability of further potential cases, the two ranges differ. -/
theorem the_bound_on_actual_generation_leaves_potential_cases (limit : Nat)
    (occurs possible : Nat → Prop) (bounded : ∀ n, occurs n → n ≤ limit)
    (extension : ∀ b, ∃ n, b < n ∧ possible n) : ∃ n, possible n ∧ ¬ occurs n := by
  obtain ⟨n, greater, can⟩ := extension limit
  exact ⟨n,can,fun occurrence => Nat.lt_irrefl limit (Nat.lt_of_lt_of_le greater (bounded n occurrence))⟩

/-- III.10.4 ad 1. Sameness of object and medium does not settle sameness
    in the receiving power: two minds can see through the very same medium
    and participate in the light in different degrees. -/
theorem a_common_medium_can_leave_unequal_vision :
    ∃ (medium : Bool → Unit) (degree : Bool → Nat),
      medium false = medium true ∧ degree false < degree true :=
  ⟨fun _ => (), fun s => if s then 1 else 0, rfl, by decide⟩

end Aquinas.KnowledgeInChrist
