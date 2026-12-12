import Scholasticism.Suarez.IntegratedCauses
import Scholasticism.Suarez.CausesXIII
import Scholasticism.Suarez.CausesXIV
import Scholasticism.Suarez.CausesXV
import Scholasticism.Suarez.CausesXVI
import Scholasticism.Suarez.Substances36

namespace Suarez.Integrated

variable {α : Type u} {W : World α}

/-- Unions selected under two respects. The first concerns the primary matter and
    substantial form constituting a natural body. The second concerns a subject,
    an accidental form and the subject considered under that qualification.
    Production in an already existing subject is recorded separately from inherence. -/
structure Constitution (W : World α) where
  body : α → α → α → Prop
  qualification : α → α → α → Prop
  firstMatter : α → Prop
  producedIn : α → α → Prop
  presupposesSubject : α → α → Prop
  bodyRoles : ∀ {m f b}, body m f b → W.materiallySupports m b ∧ W.givesFormTo f b ∧
    W.substance m ∧ W.substance f ∧ W.substance b ∧ W.existsHere m ∧
    firstMatter m ∧ ¬ firstMatter f
  unformed : ∀ {m}, firstMatter m → ¬ ∃ n f, body n f m
  accidentalRoles : ∀ {s a q}, qualification s a q →
    W.isBorneBy a s ∧ W.givesFormTo a q ∧ ¬ W.substance a
  naturalSupport : ∀ {a s}, W.isBorneBy a s → W.materiallySupports s a
  productionInSubject : ∀ {a s}, producedIn a s → presupposesSubject a s ∧ W.isBorneBy a s

namespace Constitution

variable (C : Constitution W)

def essentialPart (p b : α) : Prop := (∃ f, C.body p f b) ∨ ∃ m, C.body m p b

def constituent (p b : α) : Prop :=
  C.essentialPart p b ∨ (∃ a, C.qualification p a b) ∨ ∃ s, C.qualification s p b

def simpleForm (a : α) : Prop := ¬ (∃ m f, C.body m f a) ∧ ¬ ∃ s f, C.qualification s f a

/-- XIII.5 and XV.5. Matter actually exists in this union. Its receptive office
    does not include an informing act as a constituent of matter itself.
    The substantial form is a substantial part and cannot be the accidental form
    of this body. -/
theorem substantial_act_and_reception {m f b : α} (union : C.body m f b) :
    W.existsHere m ∧ (C.firstMatter m ∧ ¬ ∃ n k, C.body n k m) ∧
    (W.substance f ∧ C.essentialPart f b) ∧ ¬ C.firstMatter f ∧
    ¬ ∃ q, C.qualification b f q := by
  obtain ⟨_, _, _, sf, _, am, first, other⟩ := C.bodyRoles union
  have matter := Causes.dm_13_05_pure_receptive_potency
    (fun x => C.firstMatter x ∧ W.existsHere x) C.firstMatter W.existsHere
    (fun x => C.firstMatter x ∧ ¬ ∃ n k, C.body n k x) (fun x n => ∃ k, C.body n k x)
    m ⟨⟨first, am⟩, first⟩ And.right (fun h => C.unformed h) Iff.rfl
  have form := Causes.dm_15_05_substantial_form (fun k n => ∃ z, C.body n k z)
    (fun k _ => C.firstMatter k) (fun k z => ∃ q, C.qualification z k q)
    (fun k n z => C.body n k z) (fun k => W.substance k ∧ C.essentialPart k b)
    f m b ⟨⟨b, union⟩, union⟩
    (fun _ => ⟨⟨sf, Or.inr ⟨m, union⟩⟩, other⟩)
    (fun ⟨_, qual⟩ _ => (C.accidentalRoles qual).2.2 sf)
  exact ⟨matter.1, matter.2, form⟩

/-- XXXVI.2 and XIV.1. The subject which materially supports an accident is a
    constituent of the qualified whole. Its own essential parts are earlier in the
    account. Neither the accident nor the bearer enters the other's essence here. -/
theorem substantial_and_accidental_parts {m f b a q : α} (union : C.body m f b)
    (qual : C.qualification b a q) (simple : C.simpleForm a) :
    C.essentialPart m b ∧ C.essentialPart f b ∧ ¬ (∀ p, C.essentialPart p b → p = f) ∧
    ¬ C.essentialPart a b ∧ W.materiallySupports b a ∧ C.constituent b q ∧ ¬ C.constituent b a := by
  have roles := C.bodyRoles union
  have distinct : m ≠ f := fun eq => roles.2.2.2.2.2.2.2 (eq ▸ roles.2.2.2.2.2.2.1)
  have parts := DMXXXVI.matter_belongs_to_the_essential_whole
    (fun n z => ∃ k, C.body n k z) (fun k z => ∃ n, C.body n k z)
    C.essentialPart C.essentialPart m f b ⟨f, union⟩ ⟨m, union⟩ distinct
    (fun _ => Or.inl) (fun _ => Or.inr) (fun _ => id)
  have excludes : ¬ C.essentialPart a b := by
    rintro (⟨k, hk⟩ | ⟨n, hn⟩)
    · exact (C.accidentalRoles qual).2.2 (C.bodyRoles hk).2.2.1
    · exact (C.accidentalRoles qual).2.2 (C.bodyRoles hn).2.2.2.1
  have accidental := Causes.dm_14_01_subject_of_an_accident W.isBorneBy W.materiallySupports C.constituent
    (fun x s v => C.qualification s v x) C.simpleForm b a q (C.accidentalRoles qual).1
    C.naturalSupport qual (fun h => Or.inr (Or.inl ⟨a, h⟩)) simple (by
      rintro ⟨hs, hq⟩ ((⟨k, hk⟩ | ⟨n, hn⟩) | ⟨v, hv⟩ | ⟨s, hv⟩)
      · exact hs ⟨b, k, hk⟩
      · exact hs ⟨n, b, hn⟩
      · exact hq ⟨b, v, hv⟩
      · exact hq ⟨s, b, hv⟩)
  exact ⟨parts.1, parts.2.1, parts.2.2, excludes, accidental⟩

/-- XVI.2 and XII.2. A proper production in a subject needs that subject in becoming
    and receives being from it as material cause. Mere inherence, by itself, supplies
    no premise asserting how the form was originally produced. -/
theorem eduction_in_supported_subject (communication : Communication W) {a s : α}
    (production : C.producedIn a s) :
    (C.producedIn a s ∧ C.presupposesSubject a s ∧ W.dependsOn a s) ∧
    ¬ ((∃ e, W.produces e a) ∧ ¬ ∃ x, C.presupposesSubject a x) := by
  apply Causes.dm_16_02_eduction_of_accidents C.producedIn C.presupposesSubject W.dependsOn
    (fun x y => C.producedIn x y ∧ C.presupposesSubject x y ∧ W.dependsOn x y)
    (fun x => (∃ e, W.produces e x) ∧ ¬ ∃ y, C.presupposesSubject x y) a s production
  · intro h
    obtain ⟨prior, inh⟩ := C.productionInSubject h
    exact ⟨prior, (proper_cause_iff_received_dependence communication s a).mp
      (Or.inl (Or.inl (C.naturalSupport inh)))⟩
  · exact id
  · exact fun ⟨_, absent⟩ prior => absent ⟨s, prior⟩

end Constitution

/-- The qualified fruit is considered through the real union of subject and
    warmth (I.1 §5, XIV.1, XVI.1). It is not a second complete substance. The
    end is the good of propagation to which the tree's fruiting is directed. -/
inductive BodyTopic where
  | old (t : Topic) | matter | fruitForm | warmth | warmFruit | propagation
  deriving DecidableEq

namespace BodyTopic

def liftPred (P : Topic → Prop) (Q : BodyTopic → Prop) : BodyTopic → Prop
  | .old t => P t
  | x => Q x

def liftRel (R : Topic → Topic → Prop) : BodyTopic → BodyTopic → Prop
  | .old x, .old y => R x y
  | _, _ => False

def materialRole (x y : BodyTopic) : Prop :=
  liftRel sample.materiallySupports x y ∨ (x = matter ∧ y = old .fruit) ∨
    (x = old .fruit ∧ (y = warmth ∨ y = warmFruit))

def formalRole (x y : BodyTopic) : Prop :=
  (x = fruitForm ∧ y = old .fruit) ∨ (x = warmth ∧ y = warmFruit)

def efficientRole (x y : BodyTopic) : Prop :=
  liftRel sample.produces x y ∨ (x = old .god ∧ liftPred (fun _ => False) (fun _ => True) y)

def finalRole (x y : BodyTopic) : Prop := x = propagation ∧ y = old .fruit

def naturalWorld : World BodyTopic where
  actual := liftPred sample.existsHere (fun _ => True)
  real := liftPred sample.canExist (fun _ => True)
  substance := liftPred sample.substance (fun x => x = matter ∨ x = fruitForm)
  immaterial := liftPred sample.immaterial (fun _ => False)
  categorized := liftPred sample.categorized (fun _ => True)
  ofReason := liftPred sample.isThoughtConstruct (fun _ => False)
  aggregate := liftPred sample.aggregate (fun _ => False)
  direct := liftPred sample.inScope (fun _ => True)
  producible := liftPred sample.producible (fun _ => True)
  intelligible := liftPred sample.conceivedAsPossible (fun _ => True)
  god := old .god
  material := materialRole
  formal := formalRole
  efficient := efficientRole
  finalCause := finalRole
  inheres x y := liftRel sample.isBorneBy x y ∨ (x = warmth ∧ y = old .fruit)
  dependsOn y x := (materialRole x y ∨ formalRole x y) ∨ efficientRole x y ∨ finalRole x y

def naturalCommunication : Communication naturalWorld where
  principle := naturalWorld.properCause
  givesBeing := naturalWorld.properCause
  characterizes _ _ := ⟨fun h => ⟨h, h⟩, And.left⟩
  reception _ _ := Iff.rfl
  origin _ _ := id

/-- Restriction to the original descriptions preserves all four roles, inherence,
    and received dependence. New causes can act on the original fruit. -/
theorem preserves_original_relations (x y : Topic) :
    (naturalWorld.materiallySupports (old x) (old y) ↔ sample.materiallySupports x y) ∧
    (naturalWorld.givesFormTo (old x) (old y) ↔ sample.givesFormTo x y) ∧
    (naturalWorld.produces (old x) (old y) ↔ sample.produces x y) ∧
    (naturalWorld.isEndFor (old x) (old y) ↔ sample.isEndFor x y) ∧
    (naturalWorld.isBorneBy (old x) (old y) ↔ sample.isBorneBy x y) ∧
    (naturalWorld.dependsOn (old x) (old y) ↔ sample.dependsOn x y) := by
  simp [naturalWorld, materialRole, formalRole, efficientRole, finalRole, liftPred, liftRel, sample]
  aesop

def naturalConstitution : Constitution naturalWorld where
  body m f b := m = matter ∧ f = fruitForm ∧ b = old .fruit
  qualification s a q := s = old .fruit ∧ a = warmth ∧ q = warmFruit
  firstMatter m := m = matter
  producedIn a s := a = warmth ∧ s = old .fruit
  presupposesSubject a s := a = warmth ∧ s = old .fruit
  bodyRoles := by
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    simp [naturalWorld, materialRole, formalRole, liftPred, sample]
  unformed := by simp
  accidentalRoles := by
    rintro _ _ _ ⟨rfl, rfl, rfl⟩
    simp [naturalWorld, formalRole, liftPred]
  naturalSupport := by
    rintro a s (h | ⟨rfl, rfl⟩)
    · left
      cases a <;> cases s <;> simp_all [liftRel, sample, and_comm]
    · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
  productionInSubject := fun ⟨ha, hs⟩ => ⟨⟨ha, hs⟩, Or.inr ⟨ha, hs⟩⟩

/-- Four causes of the fruit under its substantial description, followed by the
    different subject, form and effect of its becoming warm. -/
theorem fruit_constitution_and_warmth :
    naturalWorld.materiallySupports matter (old .fruit) ∧ naturalWorld.givesFormTo fruitForm (old .fruit) ∧
    naturalWorld.produces (old .tree) (old .fruit) ∧ naturalWorld.isEndFor propagation (old .fruit) ∧
    naturalConstitution.essentialPart matter (old .fruit) ∧ naturalConstitution.essentialPart fruitForm (old .fruit) ∧
    ¬ naturalConstitution.essentialPart warmth (old .fruit) ∧
    naturalWorld.givesFormTo warmth warmFruit ∧ naturalWorld.materiallySupports (old .fruit) warmth ∧
    naturalConstitution.constituent (old .fruit) warmFruit ∧
    ¬ naturalConstitution.constituent (old .fruit) warmth ∧ naturalWorld.dependsOn warmth (old .fruit) := by
  have body : naturalConstitution.body matter fruitForm (old .fruit) := ⟨rfl, rfl, rfl⟩
  have qual : naturalConstitution.qualification (old .fruit) warmth warmFruit := ⟨rfl, rfl, rfl⟩
  have simple : naturalConstitution.simpleForm warmth := by simp [Constitution.simpleForm, naturalConstitution]
  have parts := naturalConstitution.substantial_and_accidental_parts body qual simple
  have eduction := naturalConstitution.eduction_in_supported_subject naturalCommunication
    (a := warmth) (s := old .fruit) ⟨rfl, rfl⟩
  exact ⟨(naturalConstitution.bodyRoles body).1, (naturalConstitution.bodyRoles body).2.1,
    Or.inl (Or.inr ⟨rfl, rfl⟩), ⟨rfl, rfl⟩, parts.1, parts.2.1, parts.2.2.2.1,
    (naturalConstitution.accidentalRoles qual).2.1, parts.2.2.2.2.1, parts.2.2.2.2.2.1,
    parts.2.2.2.2.2.2, eduction.1.2.2⟩

end BodyTopic
end Suarez.Integrated
