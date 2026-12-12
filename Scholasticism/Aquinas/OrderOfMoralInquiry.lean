import Scholasticism.Aquinas.AttainmentOfTheEnd
import Scholasticism.Aquinas.MoralAcquisition
import Scholasticism.Aquinas.MoralObjects
import Scholasticism.Aquinas.MoralCounsel

namespace Aquinas.OrderOfMoralInquiry

/-- I-II.2 prologue. Even a uniquely identified final object leaves open
    whether the subject attained it. Happiness names the latter actuality. -/
theorem even_a_fixed_final_object_leaves_open_who_is_happy :
    ∃ (goal : Bool → Unit) (happy : Bool → Prop),
      (∀ x y, goal x = goal y) ∧ happy true ∧ ¬ happy false := by
  obtain ⟨goal, reaches, _, lacks, attained⟩ :=
    Aquinas.AttainmentOfTheEnd.the_thing_sought_can_be_constant_while_its_attainment_varies
  exact ⟨goal, fun x => reaches x (goal x), fun _ _ => Subsingleton.elim _ _, attained, lacks⟩

/-- I-II.6 prologue. In the ordained course of acquisition, some act
    bears on the attainment. The premise identifying relevant acts is
    explicit, with no claim that bare performance suffices for happiness. -/
theorem a_creatures_attainment_calls_for_a_practical_inquiry {P A : Type}
    (creature natural attains : P → Prop) (performs contributes : P → A → Prop) (p : P)
    (order : ∀ x, attains x → ¬ (∃ a, performs x a ∧ contributes x a) → natural x)
    (beyond : ∀ x, creature x → ¬ natural x) (created : creature p) (h : attains p) :
    ∃ a, performs p a ∧ contributes p a :=
  Aquinas.MoralAcquisition.preceding_action_in_the_ordained_order creature natural attains
    (fun x => ∃ a, performs x a ∧ contributes x a) p order beyond created h

/-- I-II.6 prologue. A judgment about a kind of act can settle all
    singular cases only if their verdicts are constant within that kind. -/
theorem general_descriptions_do_not_settle_divergent_particular_verdicts {A K : Type}
    (kind : A → K) (promotes : A → Prop) (a b : A)
    (same : kind a = kind b) (helps : promotes a) (impedes : ¬ promotes b) :
    ¬ ∃ byKind : K → Prop, ∀ x, promotes x ↔ byKind (kind x) := by
  rintro ⟨byKind, adequate⟩
  have ha := (adequate a).mp helps
  exact impedes ((adequate b).mpr (same ▸ ha))

/-- I-II.6 prologue. The ground of the priority given to properly
    human acts is the fit between their principle and the distinctively
    human good. Mere possession of a passion supplies no such principle. -/
theorem a_rational_principle_supplies_a_proximity_that_shared_passion_alone_leaves_open
    {A : Type} (a b : A) (fromRationalWill sharedPassion proportionate : A → Prop)
    (proper : fromRationalWill a) (shared : sharedPassion b) (unreasoned : ¬ fromRationalWill b)
    (ground : ∀ x, proportionate x ↔ fromRationalWill x) :
    proportionate a ∧ sharedPassion b ∧ ¬ proportionate b :=
  ⟨(ground a).mpr proper, shared, fun h => unreasoned ((ground b).mp h)⟩

/-- I-II.6 and 8 prologues. The same voluntary source can have two
    manners of producing acts. Here "immediate" is reserved for acts
    of the will itself, and "through" marks exercise by another power. -/
theorem the_voluntary_source_can_be_common_to_elicited_and_commanded_acts {A : Type}
    (el cmd : A) (immediate through voluntary : A → Prop)
    (direct : immediate el) (mediated : through cmd) (distinct : ∀ x, through x → ¬ immediate x)
    (elicited : ∀ x, immediate x → voluntary x) (commanded : ∀ x, through x → voluntary x) :
    voluntary el ∧ voluntary cmd ∧ el ≠ cmd :=
  ⟨elicited _ direct, commanded _ mediated, fun h => distinct _ mediated (h ▸ direct)⟩

/-- I-II.8 prologue. A means is reached under a derivative aspect of
    good. This leaves open its being willed for its own sake. -/
theorem the_scope_of_will_extends_to_means_with_only_derivative_goodness {G : Type}
    (last means : G) (intrinsic useful good withinWill : G → Prop)
    (endGood : intrinsic last) (usable : useful means) (derivativeOnly : ¬ intrinsic means)
    (own : ∀ x, intrinsic x → good x) (derived : ∀ x, useful x → good x)
    (faculty : ∀ x, good x → withinWill x) :
    withinWill last ∧ withinWill means ∧ means ≠ last := by
  obtain ⟨willEnd, willMeans⟩ := Aquinas.MoralObjects.faculty_reaches_means_and_ends
    intrinsic useful good withinWill last means endGood usable own derived faculty
  exact ⟨willEnd, willMeans, fun eq => derivativeOnly (eq ▸ endGood)⟩

/-- I-II.13 prologue and I-II.14.1. Counsel enters a treatment of
    choice because a choice in an uncertain matter calls for inquiry
    and judgment. Their explanatory role does not dictate chapter order. -/
theorem deliberation_can_precede_a_choice_that_is_treated_first_in_the_book {G : Type}
    (g : G) (chosen judged uncertain investigated : G → Prop)
    (choice : ∀ x, chosen x → judged x) (inquiry : ∀ x, judged x → uncertain x → investigated x)
    (decision : chosen g) (doubt : uncertain g) (timeCounsel timeChoice pageChoice pageCounsel : Nat)
    (prior : investigated g → timeCounsel < timeChoice) (arrangement : pageChoice < pageCounsel) :
    investigated g ∧ timeCounsel < timeChoice ∧ pageChoice < pageCounsel := by
  have examined := Aquinas.MoralCounsel.uncertainty_calls_for_inquiry chosen judged uncertain investigated
    g choice inquiry doubt decision
  exact ⟨examined, prior examined, arrangement⟩

end Aquinas.OrderOfMoralInquiry
