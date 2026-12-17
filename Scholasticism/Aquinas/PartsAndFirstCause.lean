import Scholasticism.Aquinas.GenusAndAccident

namespace Aquinas.PartsAndFirstCause

/-- I.3.7 co., second and third routes. Parts precede their composite.
    To unite diverse constituents into one whole also requires a cause.
    Either priority of the first being or its lack of an efficient cause
    suffices for the corresponding exclusion. -/
theorem composition_would_require_prior_parts_and_a_cause_of_unity {E : Type}
    (g : E) (composite : E → Prop) (prior unites : E → E → Prop)
    (parts : ∀ x, composite x → ∃ p, prior p x) (unity : ∀ x, composite x → ∃ c, unites c x) :
    ((¬ ∃ p, prior p g) → ¬ composite g) ∧ ((¬ ∃ c, unites c g) → ¬ composite g) :=
  ⟨fun first h => first (parts g h), fun uncaused h => uncaused (unity g h)⟩

/-- I.3.7 co., fourth route. The parts may be related as potency and
    act to each other, or taken together as material for the whole. Both
    alternatives introduce a potency somewhere in the alleged composite. -/
theorem both_senses_of_potential_parts_conflict_with_pure_act {E : Type}
    (g : E) (composite internalPotency : E → Prop) (actualizes : E → E → E → Prop)
    (partsPotentialForWhole : E → Prop)
    (division : composite g → (∃ p q, actualizes p q g) ∨ partsPotentialForWhole g)
    (first : ∀ p q, actualizes p q g → internalPotency g)
    (second : partsPotentialForWhole g → internalPotency g) (pure : ¬ internalPotency g) : ¬ composite g := by
  intro h
  rcases division h with ⟨p, q, hp⟩ | hw
  · exact pure (first p q hp)
  · exact pure (second hw)

/-- I.3.7 co., fifth route. Even when a homogeneous part and its whole
    are both water, being two cubits long need not hold of the part.
    Sameness of kind does not amount to identity of all predications. -/
theorem a_homogeneous_part_can_lack_the_extent_of_its_whole {E K : Type}
    (whole part : E) (kind : E → K) (length : E → Nat) (water : kind whole = kind part)
    (twoCubits : length whole = 2) (shorter : length part < 2) :
    kind whole = kind part ∧ ¬ (∀ P : E → Prop, P whole → P part) := by
  refine ⟨water, ?_⟩
  intro all
  have same := all (fun x => length x = 2) twoCubits
  exact Nat.lt_irrefl 2 (same ▸ shorter)

/-- I.3.7 arg. 1 and ad 1. In a caused being, receiving existence can
    introduce composition while the caused being imitates an uncaused
    source. Transfer of this feature to the source would erase the very
    distinction between participant and principle used here. -/
theorem a_caused_imitator_can_be_composite_while_its_source_is_simple {E : Type}
    (g effect : E) (imitates : E → E → Prop) (received composite : E → Prop)
    (likeness : imitates effect g) (borrowed : received effect)
    (distinctAct : ∀ x, received x → composite x) (simple : ¬ composite g) :
    composite effect ∧ ¬ (∀ a b, imitates a b → composite a → composite b) :=
  ⟨distinctAct _ borrowed, fun transfer => simple (transfer _ _ likeness (distinctAct _ borrowed))⟩

/-- I.3.7 arg. 2 and ad 2. Perfections requiring different bearers in a
    finite case can belong together to one subject in a different order.
    The comparison among finite constituents cannot establish that
    gathering parts is necessary for every possession of both goods. -/
theorem dispersed_created_perfections_do_not_require_divine_composition {E : Type}
    (g a b : E) (P Q composite : E → Prop) (one : P a ∧ ¬ Q a) (two : Q b ∧ ¬ P b)
    (full : P g ∧ Q g) (simple : ¬ composite g) :
    a ≠ b ∧ ¬ (∀ x, P x → Q x → composite x) :=
  ⟨fun eq => two.2 (eq ▸ one.1), fun all => simple (all g full.1 full.2)⟩

/-- I.3.7 s.c. Augustine attributes supreme simplicity to God. When
    simplicity excludes each of the listed modes, the testimony can be
    applied to any particular proposed composition. -/
theorem augustines_attribution_of_simplicity_excludes_each_proposed_mode {M : Type}
    (simple : Prop) (hasMode : M → Prop) (augustine : simple)
    (sense : simple → ∀ m, ¬ hasMode m) : ¬ ∃ m, hasMode m :=
  fun ⟨m, hm⟩ => sense augustine m hm

/-- I.3.8 arg. 1 and ad 1. Being a source and exemplar for every
    creature does not entail being its immanent essence. One source can
    confer being on two creatures whose essential constituents differ. -/
theorem universal_efficient_and_exemplary_causality_need_not_be_immanent_form :
    ∃ (source : Option Bool) (causes models : Option Bool → Bool → Prop) (form : Bool → Option Bool),
      (∀ x, causes source x ∧ models source x ∧ source ≠ form x) ∧ form true ≠ form false := by
  refine ⟨none, fun _ _ => True, fun _ _ => True, some, ?_, ?_⟩
  · intro x
    exact ⟨True.intro, True.intro, by simp⟩
  · simp

/-- I.3.8 arg. 2 and ad 2. Both an exemplar and an intrinsic form can
    be called form. Only the latter enters as a constituent by this
    distinction; the exemplar can determine a work from outside it. -/
theorem an_exemplar_can_be_form_of_a_work_without_being_a_constituent {E : Type}
    (model work : E) (exemplar constituent directs : E → E → Prop) (pattern : exemplar model work)
    (order : ∀ x y, exemplar x y → directs x y) (outside : ¬ constituent model work) :
    directs model work ∧ ¬ (∀ x y, exemplar x y → constituent x y) :=
  ⟨order _ _ pattern, fun all => outside (all _ _ pattern)⟩

/-- I.3.8 arg. 3 and ad 3. A pair of simple terms can be primitively
    diverse without superadded differentiating features. Requiring a
    further difference at each step would apply even to the differences
    'rational' and 'irrational'. -/
theorem primitive_diversity_does_not_require_an_added_specific_difference :
    ∃ distinguishes : Bool → Bool → Unit → Prop, true ≠ false ∧
      ¬ ∃ feature, distinguishes true false feature :=
  ⟨fun _ _ _ => False, Bool.noConfusion, fun ⟨_, h⟩ => h⟩

/-- I.3.8 s.c. 1 and 2. Governance and admixture are two relations.
    The Book of Causes grants universal governance without admixture.
    Dionysius rules out the communication that would mix the divine
    principle among the parts. -/
theorem governing_a_whole_without_admixture_excludes_membership_as_a_part {E : Type}
    (g : E) (governs mixed partOf : E → E → Prop) (rule : ∀ x, governs g x)
    (separate : ∀ x, ¬ mixed g x) (composition : ∀ p x, partOf p x → mixed p x) :
    ∀ x, governs g x ∧ ¬ partOf g x :=
  fun x => ⟨rule x, fun h => separate x (composition _ _ h)⟩

/-- I.3.8 co., first route. Specific likeness between the producer and
    what is produced need not be numerical identity. Matter as potency
    cannot occupy the very same role as the actual productive principle. -/
theorem the_producer_can_share_the_specific_form_without_being_the_products_constituent {E K : Type}
    (agent form matter : E) (species : E → K) (actual potential : E → Prop)
    (produces : E → E → Prop) (generation : produces agent form) (irreflexive : ∀ x, ¬ produces x x)
    (like : species agent = species form) (active : actual agent)
    (receptive : potential matter) (opposition : ∀ x, actual x → ¬ potential x)
    (sameMaterialKind : species agent = species matter → potential agent) :
    species agent = species form ∧ agent ≠ form ∧ agent ≠ matter ∧ species agent ≠ species matter :=
  ⟨like, fun eq => irreflexive form (eq ▸ generation),
    fun eq => opposition matter (eq ▸ active) receptive,
    fun same => opposition agent active (sameMaterialKind same)⟩

/-- I.3.8 co., third route. Material potency is posterior to actuality
    and a received form posterior to that which is formal by essence.
    Thus neither of the two kinds of intrinsic constituent can be first. -/
theorem firstness_excludes_material_and_participated_formal_constituency {E : Type}
    (g : E) (material formedPart potency participates : E → Prop)
    (prior : E → E → Prop) (matter : ∀ x, material x → potency x)
    (actFirst : ∀ x, potency x → ∃ a, prior a x) (form : ∀ x, formedPart x → participates x)
    (essenceFirst : ∀ x, participates x → ∃ a, prior a x) (first : ¬ ∃ a, prior a g) :
    ¬ material g ∧ ¬ formedPart g :=
  ⟨fun m => first (actFirst g (matter g m)), fun f => first (essenceFirst g (form g f))⟩

/-- I.3.7 co., fifth route. Every composite contains something outside the
    account by which the whole is what it is. What is its own subsistent
    form and being admits no such constituent. -/
theorem being_itself_admits_no_part_extraneous_to_what_it_is {E F : Type}
    (g : E) (composite : E → Prop) (inSubject inFormalAccount : E → F → Prop)
    (witness : ∀ x, composite x → ∃ f, inSubject x f ∧ ¬ inFormalAccount x f)
    (beingItself : ∀ f, inSubject g f → inFormalAccount g f) : ¬ composite g := by
  intro h
  obtain ⟨f, hs, hf⟩ := witness g h
  exact hf (beingItself f hs)

/-- I.3.7 co., first route. Apply the exclusions of I.3.2–6 and the
    divisibility argument to the division of possible compositions. -/
theorem the_preceding_exclusions_together_establish_simplicity {E G : Type}
    (c : Aquinas.Prima.Composition E G)
    (division : c.quantitative → c.potential) (pure : ¬ c.potential)
    (reception : c.matter → c.potential) (individual : c.substance ≠ c.essence → c.matter)
    (cause : c.essence ≠ c.actOfBeing → c.selfGivesBeing ∨ ∃ x, c.efficient x)
    (noSelf : ¬ c.selfGivesBeing) (first : ∀ x, ¬ c.efficient x)
    (generic : ∀ g, c.species g → c.potential)
    (restricted : ∀ g, c.principleByReduction g → ¬ c.extendsBeyond g)
    (universal : ∀ g, c.extendsBeyond g) (inheres : ∀ a, c.accident a → c.potential) :
    ¬ Aquinas.Prima.HasComposition c :=
  Aquinas.Prima.absolutely_simple c (fun q => pure (division q))
    (Aquinas.Prima.no_material_composition c reception pure)
    (Aquinas.Prima.subsistent_nature c reception pure individual)
    (Aquinas.Prima.essence_is_existence c cause noSelf first)
    (Aquinas.Prima.outside_every_genus c generic pure restricted universal)
    (Aquinas.Prima.no_inhering_accident c inheres pure)

end Aquinas.PartsAndFirstCause
