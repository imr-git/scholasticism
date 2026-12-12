import Scholasticism.Suarez.IntegratedSystem

namespace Suarez.Integrated

variable {α : Type u} {w : World α}

/-- Conditions in the vocabulary of a world for it to admit an expansion to the
    shared system. The scope catalogue is represented by its proved extension. -/
structure WorldBasis (w : World α) : Prop where
  scope : Adequate w.inScope w.canExist
  sourceSubstance : w.substance w.god
  sourceOutsideCategories : ¬ w.categorized w.god
  feature : ∃ x, w.inScope x ∧ ¬ w.substance x
  aggregate : ∃ x, w.aggregate x ∧ ¬ w.inScope x
  actualReal : ∀ x, w.existsHere x → w.canExist x
  producibleReal : ∀ x, w.producible x → w.canExist x
  intelligibility : ∀ x, w.producible x → w.conceivedAsPossible x
  intentional : ∀ x, w.isThoughtConstruct x → ¬ w.canExist x
  sourceActual : w.existsHere w.god
  sourceUnproducible : ¬ w.producible w.god
  ancestry : CommonAncestry w
  endpoints : ∀ c x, w.produces c x → w.existsHere c ∧ w.existsHere x ∧ w.producible x
  contribution : ∀ c x, w.properCause c x ↔ w.dependsOn x c
  inherence : ∀ f b, w.isBorneBy f b →
    w.existsHere f ∧ w.existsHere b ∧ ¬ w.substance f ∧ w.materiallySupports b f

theorem System.worldBasis {a : Attributes α} {Act : Type v} (s : System w a Act) : WorldBasis w where
  scope := real_being_adequate_of_tests s.scope s.catalogue
  sourceSubstance := s.scope.god_substance
  sourceOutsideCategories := s.scope.god_outside_categories
  feature := s.scope.real_accident
  aggregate := s.scope.mere_aggregate
  actualReal := s.actualReal
  producibleReal := s.aptitudeReal
  intelligibility := s.intelligibility
  intentional x hx := ((s.intentional x).mp hx).2
  sourceActual := s.firstActual
  sourceUnproducible := s.firstUnproducible
  ancestry := s.common
  endpoints c x e := ⟨s.actualProducer c x e, s.production c x e⟩
  contribution := proper_cause_iff_received_dependence s.communication
  inherence f b h := ⟨(s.reception f b h).1, (s.reception f b h).2.1,
    (s.reception f b h).2.2.1, s.support f b h⟩

/-- One expansion uses the product itself to index the exercised act. This permits
    several producers to participate in producing the same product. -/
def WorldBasis.expansion (h : WorldBasis w) : System w
    ⟨fun _ => False, fun _ => True, fun _ _ => True,
     fun x _ => w.existsHere x, fun _ _ => True⟩ α where
  communication := {
    principle := w.properCause
    givesBeing := w.properCause
    characterizes := fun _ _ => ⟨fun e => ⟨e,e⟩, And.left⟩
    reception := fun x y => (h.contribution x y).symm
    origin := fun _ _ => id }
  actions := {
    proceedsFrom := fun k c => w.produces c k
    occurs := fun k => ∃ c, w.produces c k
    effect := id
    realizes := by
      intro c x
      constructor
      · intro e
        exact ⟨x, ⟨c,e⟩, e, rfl⟩
      · rintro ⟨k, _, edge, rfl⟩
        exact edge }
  actualProducer := fun c x e => (h.endpoints c x e).1
  common := h.ancestry
  attributes := {
    undivided := fun _ _ => id
    continuum := ⟨w.god, h.sourceActual, trivial⟩
    knowable := fun x _ => ⟨x, trivial⟩
    perfection := fun x hx => ⟨x, hx⟩
    bearer := fun _ _ => id
    suitability := fun x _ => ⟨x, trivial⟩ }
  scope := ⟨(h.scope _).mp (h.actualReal _ h.sourceActual), h.sourceSubstance,
    h.sourceOutsideCategories, h.feature, h.aggregate⟩
  catalogue := ⟨.realBeing, h.scope⟩
  actualReal := h.actualReal
  aptitudeReal := h.producibleReal
  intelligibility := h.intelligibility
  firstActual := h.sourceActual
  firstUnproducible := h.sourceUnproducible
  production := fun c x e => (h.endpoints c x e).2
  presented := w.isThoughtConstruct
  aptitude := w.isBorneBy
  intentional := fun x => ⟨fun t => ⟨t, h.intentional x t⟩, And.left⟩
  reception := fun f b e => ⟨(h.inherence f b e).1, (h.inherence f b e).2.1,
    (h.inherence f b e).2.2.1, e⟩
  support := fun f b e => (h.inherence f b e).2.2.2

/-- Necessity holds for any action type. For sufficiency an action type of the
    same cardinality as the topic domain always works. -/
theorem world_admits_system_iff :
    (∃ a : Attributes α, Nonempty (System w a α)) ↔ WorldBasis w :=
  ⟨fun ⟨_, ⟨s⟩⟩ => s.worldBasis, fun h => ⟨_, ⟨h.expansion⟩⟩⟩

end Suarez.Integrated
