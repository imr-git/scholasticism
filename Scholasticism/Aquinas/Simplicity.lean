import Scholasticism.Aquinas.Existence

namespace Aquinas.Prima

/-- Predicates describe explanatory features of one candidate first principle.
    The articles supply distinct accounts of what each mode of composition requires. -/
structure Composition (E G : Type) where
  body : Prop
  matter : Prop
  potential : Prop
  quantitative : Prop
  substance : E
  essence : E
  actOfBeing : E
  selfGivesBeing : Prop
  efficient : E → Prop
  species : G → Prop
  principleByReduction : G → Prop
  extendsBeyond : G → Prop
  accident : E → Prop
  partOf : E → Prop
  actsThroughAnother : Prop

variable {E G : Type} (c : Composition E G)

/-- I.3.1, second argument. Continuous magnitude admits division and hence
    potency for division. -/
theorem first_is_incorporeal (divisibility : c.body → c.quantitative)
    (canBeDivided : c.quantitative → c.potential) (pureAct : ¬ c.potential) : ¬ c.body :=
  fun body => pureAct (canBeDivided (divisibility body))

/-- I.3.2. Matter receives the determination given by form. -/
theorem no_material_composition (receptivity : c.matter → c.potential)
    (pureAct : ¬ c.potential) : ¬ c.matter :=
  fun matter => pureAct (receptivity matter)

/-- I.3.3. Individuating matter accounts for what the concrete suppositum adds
    to its specific nature in Aquinas's comparison with a human individual. -/
theorem subsistent_nature (receptivity : c.matter → c.potential) (pureAct : ¬ c.potential)
    (individuation : c.substance ≠ c.essence → c.matter) :
    c.substance = c.essence :=
  Classical.byContradiction (fun diff => no_material_composition c receptivity pureAct (individuation diff))

/-- I.3.4, first argument. A distinct and received act of existence would
    require an internal or external source of the thing's existence. -/
theorem essence_is_existence
    (source : c.essence ≠ c.actOfBeing → c.selfGivesBeing ∨ ∃ x, c.efficient x)
    (noSelfCause : ¬ c.selfGivesBeing) (uncaused : ∀ x, ¬ c.efficient x) :
    c.essence = c.actOfBeing := by
  apply Classical.byContradiction
  intro diff
  cases source diff with
  | inl self => exact noSelfCause self
  | inr other => obtain ⟨x, h⟩ := other; exact uncaused x h

/-- I.3.5. A genus is determinable by its differentia. A principle reduced
    to a genus has efficacy restricted to the genus. -/
theorem outside_every_genus (genusPotency : ∀ g, c.species g → c.potential)
    (pureAct : ¬ c.potential) (restricted : ∀ g, c.principleByReduction g → ¬ c.extendsBeyond g)
    (universal : ∀ g, c.extendsBeyond g) :
    ∀ g, ¬ c.species g ∧ ¬ c.principleByReduction g :=
  fun g => ⟨fun h => pureAct (genusPotency g h), fun h => restricted g h (universal g)⟩

/-- I.3.6. The subject stands to an accident as potency to its act. -/
theorem no_inhering_accident (reception : ∀ a, c.accident a → c.potential)
    (pureAct : ¬ c.potential) : ∀ a, ¬ c.accident a :=
  fun a h => pureAct (reception a h)

/-- I.3.7, first argument. Six alternatives in the text, now joined. -/
def HasComposition : Prop :=
  c.quantitative ∨ c.matter ∨ c.substance ≠ c.essence ∨ c.essence ≠ c.actOfBeing ∨
  (∃ g, c.species g) ∨ ∃ a, c.accident a

theorem absolutely_simple (noParts : ¬ c.quantitative) (immaterial : ¬ c.matter)
    (nature : c.substance = c.essence) (being : c.essence = c.actOfBeing)
    (noGenus : ∀ g, ¬ c.species g ∧ ¬ c.principleByReduction g)
    (noAccident : ∀ a, ¬ c.accident a) : ¬ HasComposition c := by
  intro decomposition
  rcases decomposition with parts | matter | diff | received | ⟨g, hg⟩ | ⟨a, ha⟩
  · exact noParts parts
  · exact immaterial matter
  · exact diff nature
  · exact received being
  · exact (noGenus g).1 hg
  · exact noAccident a ha

/-- I.3.8, second argument. A part acts by virtue of the whole. The first
    efficient cause exercises agency through itself. -/
theorem first_agent_is_no_part (instrumental : ∀ w, c.partOf w → c.actsThroughAnother)
    (firstAgency : ¬ c.actsThroughAnother) : ∀ w, ¬ c.partOf w :=
  fun w part => firstAgency (instrumental w part)

end Aquinas.Prima
