import Scholasticism.Suarez.IntegratedPredication
import Scholasticism.Suarez.Substances32
import Scholasticism.Suarez.Substances33
import Scholasticism.Suarez.Substances37

namespace Suarez.Integrated

variable {α : Type u} {κ : Type v} {W : World α} {domain : α → Prop} {apt : α → α → Prop}

/-- The selected domain consists of created substantial items and real intrinsic
    accidents. Aptitude here takes the ultimate substantial bearer as its second
    argument. An accident can have another accident as its proximate subject. -/
structure SubstantialOrder (W : World α) (domain : α → Prop) (apt : α → α → Prop) : Prop where
  suitableBearer : ∀ a s, apt a s → W.canExist a ∧ W.canExist s ∧ ¬ W.substance a ∧ W.substance s
  requiresBearer : ∀ x, domain x → ¬ W.substance x → ∃ s, apt x s

/-- XXXII.1–2. A real accident has its own being, while its aptitude refers it
    to substance. The same division applies to one conserved apart from its bearer. -/
theorem intrinsic_accident_and_substantial_order (L : SubstantialOrder W domain apt) {x : α}
    (member : domain x) :
    (W.substance x ∨ ∃ s, apt x s) ∧ ¬ (W.substance x ∧ ∃ s, apt x s) ∧
    ∀ s, apt x s → (W.canExist x ∧ W.canExist s) ∧ (apt x s ∧ ¬ apt s x) := by
  have noBearer : (¬ ∃ s, apt x s) ↔ W.substance x := by
    constructor
    · intro noneFit
      exact Classical.byContradiction fun notSub => noneFit (L.requiresBearer x member notSub)
    · exact fun sub ⟨s, fits⟩ => (L.suitableBearer x s fits).2.2.1 sub
  have div := DMXXXII.division_by_accidental_affection apt W.substance (fun a => ∃ s, apt a s)
    x noBearer Iff.rfl
  refine ⟨div.1, div.2, fun s fit => ?_⟩
  exact DMXXXII.the_priority_internal_to_attribution apt apt W.canExist x s fit
    (fun a b h => ⟨(L.suitableBearer a b h).1, h⟩)
    (fun a b h reverse => (L.suitableBearer b a reverse).2.2.1 (L.suitableBearer a b h).2.2.2)
    (L.suitableBearer x s fit).2.1

/-- XXXVII.2 §§8–11 and XXXII.2. Extraordinary conservation of an accidental
    entity removes its present inherence when the subject is absent. The entity
    retains its real accidental nature and its aptitude toward the bearer. -/
theorem conserved_accident_retains_its_order (L : SubstantialOrder W domain apt)
    {presented : α → Prop} (reception : AccidentLaws W apt presented)
    {a s : α} (chosen : domain a) (remains : W.existsHere a) (gone : ¬ W.existsHere s) (fit : apt a s) :
    W.existsHere a ∧ ¬ W.substance a ∧ ¬ W.isBorneBy a s ∧
    (W.canExist a ∧ W.canExist s) ∧ (apt a s ∧ ¬ apt s a) := by
  have order := intrinsic_accident_and_substantial_order L chosen
  exact ⟨remains, fun sub => order.2.1 ⟨sub, s, fit⟩,
    fun inh => gone (reception.reception a s inh).2.1, order.2.2 s fit⟩

/-- XXXVII.2 §§11–17. The act of a faculty can belong to its substantial bearer
    through the faculty. The priority in XXXII.2 applies to this mediate order. -/
theorem affection_through_substantial_bearer (L : SubstantialOrder W domain apt)
    (facultyOf : α → α → Prop)
    (mediation : ∀ a f s, W.isBorneBy a f → facultyOf f s → apt a s)
    {a f s : α} (inside : domain a) (received : W.isBorneBy a f) (faculty : facultyOf f s)
    (proximate : ¬ W.isBorneBy a s) :
    (W.canExist a ∧ W.canExist s) ∧ (apt a s ∧ ¬ apt s a) ∧ ¬ W.isBorneBy a s := by
  have mediated := DMXXXVII.affection_through_a_power W.isBorneBy facultyOf apt a f s
    received faculty proximate mediation
  have order := (intrinsic_accident_and_substantial_order L inside).2.2 s mediated.1
  exact ⟨order.1, order.2, mediated.2⟩

/-- Immediate subsistence belongs to the complete individual bearing the nature.
    A specific description signifies what is predicable of individuals. -/
def immediatelySubsistsAs (W : World α) (own : α → Prop) (d : Description α κ) : Prop :=
  ∃ x, d = .individual x ∧ W.existsHere x ∧ W.substance x ∧ own x

/-- XXXIII.2. A realized second substance has an actual singular bearer. The
    specific description can be predicated of that bearer without acquiring its
    immediate subsistence. The interpretation picks kinds of complete substances
    whose actual members subsist in their own right. -/
theorem realized_species_has_singular_bearer (W : World α) (K : α → κ → Prop) (own : α → Prop)
    (k : κ) (complete : ∀ x, W.existsHere x → K x k → W.substance x ∧ own x) :
    ¬ immediatelySubsistsAs W own (.specific k) ∧
    ((∃ x, exemplifies W K (.specific k) x) ↔
      ∃ x, immediatelySubsistsAs (κ := κ) W own (.individual x) ∧ exemplifies W K (.specific k) x) := by
  let singular : Description α κ → Prop := fun d => ∃ x, d = .individual x
  let inst := fun (i d : Description α κ) => ∃ x,
    i = .individual x ∧ immediatelySubsistsAs W own i ∧ exemplifies W K d x
  have priority := DMXXXIII.priority_of_singular_substances (immediatelySubsistsAs W own) singular
    (fun d => d = .specific k) (fun d => ∃ x, exemplifies W K d x) inst (.specific k)
    (fun _ ⟨x, eq, _⟩ => ⟨x, eq⟩) (by rintro _ rfl ⟨x, eq⟩; contradiction) rfl (by
      rintro _ rfl ⟨x, ax, kind⟩
      have hx := complete x ax kind
      exact ⟨.individual x, ⟨x, rfl⟩, x, rfl, ⟨x, rfl, ax, hx⟩, ax, kind⟩)
  refine ⟨priority.1, ?_, fun ⟨x, _, exemplar⟩ => ⟨x, exemplar⟩⟩
  intro real
  obtain ⟨_, _, x, rfl, individual, member⟩ := priority.2 real
  exact ⟨x, individual, member⟩

/-- The two tree descriptions in the example are taken from one species of tree. -/
def treeNature (x : Topic) (_ : Unit) : Prop := x = .tree ∨ x = .possibleTree

theorem quantity_substantial_order (separated : Bool) :
    SubstantialOrder (quantityCircumstance separated) (fun x => sample.canExist x ∧ x ≠ .god) sizeAptitude where
  suitableBearer := by
    rintro _ _ ⟨rfl, rfl⟩
    cases separated <;> simp [quantityCircumstance, separatedQuantity, sample]
  requiresBearer := by
    intro x hx no
    have size : x = .quantity := by
      cases x <;> cases separated <;> simp_all [quantityCircumstance, separatedQuantity, sample]
    exact ⟨.tree, size, rfl⟩

/-- Ordinary inherence, the species realized by its singular bearer, and the
    exceptional conservation of that very accident. The two tree descriptions
    in this finite interpretation exhaust the individuals of the tree kind. -/
theorem size_survives_loss_of_the_only_actual_tree :
    sample.isBorneBy .quantity .tree ∧
    immediatelySubsistsAs (κ := Unit) sample (fun x => x = .tree) (.individual .tree) ∧
    exemplifies sample treeNature (.specific ()) .tree ∧
    ¬ immediatelySubsistsAs sample (fun x => x = .tree) (.specific ()) ∧
    separatedQuantity.existsHere .quantity ∧ ¬ separatedQuantity.substance .quantity ∧
    sizeAptitude .quantity .tree ∧ ¬ sizeAptitude .tree .quantity ∧
    ¬ (∃ s, separatedQuantity.isBorneBy .quantity s) ∧
    ¬ (∃ x, exemplifies separatedQuantity treeNature (.specific ()) x) := by
  have nat := realized_species_has_singular_bearer sample treeNature (fun x => x = .tree) () (by
    intro x ax hx
    rcases hx with rfl | rfl <;> simp_all [sample])
  have tree : exemplifies sample treeNature (.specific ()) .tree := ⟨by simp [sample], Or.inl rfl⟩
  obtain ⟨x, hx, _⟩ := nat.2.mp ⟨.tree, tree⟩
  have eq : x = .tree := by
    obtain ⟨y, ident, _, _, own⟩ := hx
    cases ident
    exact own
  subst x
  have conserved := conserved_accident_retains_its_order (quantity_substantial_order true)
    separated_accident_laws (a := .quantity) (s := .tree) (by simp [sample])
    (by simp [quantityCircumstance, separatedQuantity, sample]) (by simp [quantityCircumstance, separatedQuantity]) ⟨rfl, rfl⟩
  exact ⟨⟨rfl, rfl⟩, hx, tree, nat.1, conserved.1, conserved.2.1, conserved.2.2.2.2.1,
    conserved.2.2.2.2.2, by simp [separatedQuantity],
    by rintro ⟨y, ⟨ay, present⟩, (rfl | rfl)⟩ <;> simp_all [sample]⟩

end Suarez.Integrated
