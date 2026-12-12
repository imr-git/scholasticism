import Scholasticism.Suarez.Metaphysics

/-! Consequences of the elementary world laws and of explicitly retained premises from
disputations XVIII–XXXVI. The world laws do not specify an interpretation of the extra
predicates for metaphysical dependence, perfection, power, or an intellect's knowledge. -/

namespace Suarez.Integrated

variable {α : Type u} {w : World α}

private theorem ancestors_stay_in_closed_domain {D : α → Prop}
    (closed : ∀ c x, D x → w.produces c x → D c) {a b : α}
    (p : ProductionPath w a b) (member : D b) : D a := by
  induction p with
  | same _ => exact member
  | step edge _ before => exact closed _ _ (before member) edge

/-- XX.1(d) and XXIX.1(a). The graph alternative in XX.1 follows without supposing
that its ancestors give an effect its entire being without a material subject. -/
theorem core_actual_witness_and_collection (h : WorldBasis w) :
    (∃ x, w.existsHere x ∧ w.canExist x) ∧ CommonAncestry w ∧
    (∀ S : α → Prop, (∃ x, S x) → (∀ x, S x → w.existsHere x) →
      (∀ x, S x → ∃ c, w.produces c x) →
      ∃ c x, ¬ S c ∧ S x ∧ w.produces c x) := by
  refine ⟨⟨w.god, h.sourceActual, h.actualReal _ h.sourceActual⟩, h.ancestry, ?_⟩
  intro S nonempty actual produced
  let laws := h.expansion.totality
  exact laws.externalSource S (laws.fromMembers S nonempty actual produced)

/-- XX.1(c). Given a direct producer that is itself unproduced, the shared
laws determine its identity. Its direct production and any absence of matter are premises. -/
theorem core_identifies_direct_unproduced_producer (h : WorldBasis w) {x : α}
    (origin : ∃ c, w.produces c x ∧ Unproduced w c) :
    w.produces w.god x := by
  obtain ⟨c, edge, root⟩ := origin
  have eq := ((source_identification h.expansion).2 c (h.endpoints c x edge).1).mp root
  exact eq ▸ edge

/-- XXIX.2. A nonempty region closed upwards under efficient producers contains
the designated source. A source unproduced within the region is the same individual.
No comparison of the orders authored by two independent sources is needed. -/
theorem core_closed_domain_source (h : WorldBasis w) {D : α → Prop}
    (nonempty : ∃ x, D x) (actual : ∀ x, D x → w.existsHere x)
    (closed : ∀ c x, D x → w.produces c x → D c) :
    D w.god ∧ (∀ x, D x → ((¬ ∃ c, D c ∧ w.produces c x) ↔ x = w.god)) := by
  obtain ⟨a, ha⟩ := nonempty
  have roots := source_identification h.expansion
  refine ⟨ancestors_stay_in_closed_domain closed (roots.1 a (actual a ha)) ha, ?_⟩
  intro x hx
  constructor
  · intro internalRoot
    apply (roots.2 x (actual x hx)).mp
    rintro ⟨c, edge⟩
    exact internalRoot ⟨c, closed c x hx edge, edge⟩
  · rintro rfl ⟨c, _, edge⟩
    exact h.sourceUnproducible (h.endpoints c _ edge).2.2

theorem core_collection_inside_observable_domain (h : WorldBasis w) {D S : α → Prop}
    (closed : ∀ c x, D x → w.produces c x → D c)
    (sub : ∀ x, S x → D x) (nonempty : ∃ x, S x)
    (actual : ∀ x, S x → w.existsHere x) (produced : ∀ x, S x → ∃ c, D c ∧ w.produces c x) :
    ∃ c x, D c ∧ ¬ S c ∧ S x ∧ w.produces c x :=
  collection_in_closed_domain h.expansion.totality closed sub nonempty actual produced

/-- XXXI.2. Producibility and current absence of a producer suffice for nonactuality.
The neutral predicate for conceivability does not identify an intellect as thinker. -/
theorem core_unproduced_producible_case (h : WorldBasis w) {x : α}
    (canProduce : w.producible x) (unproduced : Unproduced w x) :
    ¬ w.existsHere x ∧ w.canExist x ∧ w.conceivedAsPossible x := by
  refine ⟨?_, h.producibleReal _ canProduce, h.intelligibility _ canProduce⟩
  intro actual
  have eq := ((source_identification h.expansion).2 x actual).mp unproduced
  exact h.sourceUnproducible (eq ▸ canProduce)

/-- XXX.5(b). Absence of unfulfilled capacity follows from XXX.1's two positive
premises and XXX.3's account of unfulfilled receptivity. It does not require partlessness. -/
theorem actuality_from_perfection_hypotheses
    (positive : α → Prop) (confers formally eminently : α → α → Prop) (g : α)
    (unfulfilled : Prop)
    (universalPower : ∀ p, positive p → confers g p)
    (adequacy : ∀ p, confers g p → formally g p ∨ eminently g p)
    (missing : unfulfilled → ∃ p, positive p ∧ ¬ (formally g p ∨ eminently g p)) :
    ¬ unfulfilled := by
  obtain all := Suarez.DMXXX.perfections_formally_or_eminently positive confers formally eminently g universalPower adequacy
  rintro u
  obtain ⟨p, pos, absent⟩ := missing u
  exact absent (all p pos)

/-- XXX.12(a). A limiting giver would be a giver of divine existence, as in XXX.2(b).
Aseity in this explanatory respect and exclusion of a limited recipient give unlimitedness. -/
theorem unlimited_from_earlier_bounds {bounded : Prop} {giver recipient givesExistence : α → Prop}
    (alternatives : bounded → (∃ x, giver x) ∨ (∃ x, recipient x))
    (gives : ∀ x, giver x → givesExistence x)
    (aseity : ∀ x, ¬ givesExistence x) (noRecipient : ∀ x, ¬ recipient x) : ¬ bounded := by
  intro limit
  rcases alternatives limit with ⟨x, present⟩ | ⟨x, present⟩
  · exact aseity x (gives x present)
  · exact noRecipient x present

/-- XXXI.2. The subject of knowledge is identified by XXX.15, not by the neutral
conceivability law. XXX.17 supplies realizability of the effect and the scope of divine power. -/
theorem divine_intelligibility_of_producible
    (producible realizable coherent withinDivinePower knownToGod : α → Prop)
    (realization : ∀ x, producible x → realizable x) (consistency : ∀ x, realizable x → coherent x)
    (power : ∀ x, coherent x → withinDivinePower x)
    (knowledge : ∀ x, withinDivinePower x → knownToGod x) :
    ∀ x, producible x → knownToGod x :=
  fun x hx => knowledge x (power x (consistency x (realization x hx)))

/-- VI.10 and XXXI.2. Instantiating a complete specific account instantiates
its essential components, whether or not anything currently belongs to that species. -/
theorem animality_from_essential_components
    (human animal : α → Prop) (specifiedByDifference : α → Prop)
    (account : ∀ x, human x → animal x ∧ specifiedByDifference x) :
    ∀ x, human x → animal x :=
  fun x member => (account x member).1

/-- XXX.17 and XXXI.14. The object of power includes the designated recipient in
its specification. The possible determination alone would not identify that recipient. -/
theorem power_for_coherent_determination {δ : Type v}
    (coherent withinDivinePower : α → δ → Prop)
    (scope : ∀ subject determination, coherent subject determination → withinDivinePower subject determination)
    {x : α} {d : δ} (receivable : coherent x d) : withinDivinePower x d :=
  scope x d receivable

/-- XXXI.13 and XXXII.1. Keep the domain of the earlier division explicit. -/
theorem substance_from_exhaustive_division
    (inDomain substantial accidental canQualify : α → Prop)
    (division : ∀ x, inDomain x → substantial x ∨ accidental x)
    (criterion : ∀ x, inDomain x → (accidental x ↔ canQualify x)) :
    ∀ x, inDomain x → ¬ canQualify x → substantial x := by
  intro x member cannot
  rcases division x member with hs | ha
  · exact hs
  · exact (cannot ((criterion x member).mp ha)).elim

/-- XXXII.2. An actual inherence supplies the reality of both terms and the
feature's nonsubstantiality. A substantial bearer must still be specified. -/
theorem core_inherence_case (h : WorldBasis w) {f b : α} (borne : w.isBorneBy f b) :
    w.canExist f ∧ w.canExist b ∧ ¬ w.substance f ∧ w.dependsOn f b := by
  obtain ⟨feature, bearer, nonSubstance, material⟩ := h.inherence _ _ borne
  exact ⟨h.actualReal _ feature, h.actualReal _ bearer, nonSubstance,
    (h.contribution b f).mp (Or.inl (Or.inl material))⟩

/-- XXXIV.1. Interpret the six section predicates on the same full world and
put their only possible positive instances at its actual, produced tree. Each
omission leaves the other three clauses true everywhere and falsifies the
section conclusion at that tree. No rule identifying primary substance with
every actual substance is included in this expansion. -/
theorem personhood_irredundant_over_shared_world (omitted : Suarez.DMXXXIV.PersonhoodClause) :
    WorldBasis sample ∧ ∃ primary singular incommunicable subject person intellectual : Topic → Prop,
      (∀ z, primary z → sample.existsHere z ∧ sample.substance z ∧ ∃ c, sample.produces c z) ∧
      (∀ cl, cl ≠ omitted → ∀ z, Suarez.DMXXXIV.PersonhoodClause.holds cl
        primary singular incommunicable subject person intellectual z) ∧
      ¬ ((primary .tree ↔ subject .tree) ∧ (person .tree ↔ primary .tree ∧ intellectual .tree)) := by
  obtain ⟨p, s, i, u, r, t, laws, fails⟩ := Suarez.DMXXXIV.personhood_clauses_irredundant omitted
  let lift (P : Unit → Prop) (z : Topic) := z = .tree ∧ P ()
  refine ⟨sampleSystem.worldBasis, lift p, lift s, lift i, lift u, lift r, lift t, ?_, ?_, ?_⟩
  · intro z hz
    rcases hz with ⟨rfl, _⟩
    exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), .god, Or.inl ⟨rfl, Or.inl rfl⟩⟩
  · intro cl kept z
    have old := (laws cl).mpr kept
    by_cases atTree : z = .tree
    · cases cl <;> simpa [lift, atTree, Suarez.DMXXXIV.PersonhoodClause.holds] using old
    · cases cl <;> simp [lift, atTree, Suarez.DMXXXIV.PersonhoodClause.holds]
  · simpa [lift] using fails

/-- XXXI.14. A snapshot of XXX.7 is insufficient for a withdrawal counterfactual.
If the immediate-conservation premise applies at every admitted stage, it
already rules out the persistence of the creature at a stage without support. -/
theorem conservation_under_stagewise_earlier_premise {σ : Type v}
    (actual supported : σ → α → Prop) (creature : α → Prop)
    (conservation : ∀ t x, creature x → actual t x → supported t x) :
    ∀ t x, creature x → ¬ supported t x → ¬ actual t x :=
  fun t x created withdrawn existsAt => withdrawn (conservation t x created existsAt)

/-- XXVI.1 uses one instrument in its comparative example. XVIII.2(b) supplies
the witness. A specified instrument and product must be identified separately. -/
theorem earlier_instrument_for_power_comparison (beyond : α → α → Prop)
    {property form : α} (eighteenth : beyond property form) :
    (∃ instrument effect, beyond instrument effect) ∧
    (∀ instrument effect, instrument = property → effect = form → beyond instrument effect) := by
  exact ⟨⟨property, form, eighteenth⟩, fun _ _ hp hf => hp ▸ hf ▸ eighteenth⟩

/-- XXVII.1(a,b). Apply XXVI.2's priority rule in two specified respects.
A formal role into this recipient and a final role moving this agent give
dependence in their respective applications of the rule. -/
theorem role_priority_from_earlier_dependence (h : WorldBasis w)
    (priorInKind priorInIntention : α → α → Prop)
    (kindRule : ∀ source recipient, w.givesFormTo source recipient →
      w.dependsOn recipient source → priorInKind source recipient)
    (intentionRule : ∀ motive agent, w.isEndFor motive agent →
      w.dependsOn agent motive → priorInIntention motive agent) :
    (∀ source recipient, w.givesFormTo source recipient → priorInKind source recipient) ∧
    (∀ motive agent, w.isEndFor motive agent → priorInIntention motive agent) := by
  refine ⟨?_, ?_⟩
  · intro source recipient role
    exact kindRule _ _ role ((h.contribution _ _).mp (Or.inl (Or.inr role)))
  · intro motive agent role
    exact intentionRule _ _ role ((h.contribution _ _).mp (Or.inr (Or.inr role)))

/-- XXVII.2(d). XV.6(b) requires actual union to exercise the informing role.
For presence of the entire living body one also applies XV.7's constitutive
conclusion to that very union, with its exhaustiveness hypothesis retained. -/
theorem soul_informing_requires_its_body {σ : Type v}
    (informs unitedToItsMatter bodyExists : σ → Prop)
    (informingRequiresUnion : ∀ t, informs t → unitedToItsMatter t)
    (constitutedBody : ∀ t, informs t → unitedToItsMatter t → bodyExists t) :
    ∀ t, informs t → unitedToItsMatter t ∧ bodyExists t :=
  fun t ex => ⟨informingRequiresUnion t ex, constitutedBody t ex (informingRequiresUnion t ex)⟩

/-- XXXIV.2. The generic case in XXXI.5 and the humanity in XXXI.12 can be
combined if the two nature-designations refer to the same nature. -/
theorem incarnation_requires_same_nature
    (existsHere ownSubsistence : α → Prop) (sustains : α → α → Prop)
    {generic humanity word : α} (genericCase : existsHere generic ∧ ¬ ownSubsistence generic)
    (wordCase : sustains word humanity) (sameNature : generic = humanity) :
    existsHere humanity ∧ sustains word humanity ∧ ¬ ownSubsistence humanity := by
  subst generic
  exact ⟨genericCase.1, wordCase, genericCase.2⟩

/-- XXXIV.4. The designated determination is a mode of this nature. If it were
identical to the nature, co-presence would follow by substitution; otherwise
the distinct-mode condition of XXXI.6 applies. No separability witness is needed. -/
theorem own_subsistence_presupposes_its_nature {σ : Type v}
    (present : σ → α → Prop) (modeOf : α → α → Prop) {mode nature : α}
    (designation : modeOf mode nature)
    (distinctMode : ∀ t m n, modeOf m n → m ≠ n → present t m → present t n) :
    ∀ t, present t mode → present t nature := by
  intro t occurs
  by_cases eq : mode = nature
  · exact eq ▸ occurs
  · exact distinctMode t mode nature designation eq occurs

/-- XXXV.1. An admitted circumstance containing the earlier created thinker
can witness coherent finite immaterial intelligence. Describing such a thinker
hypothetically does not alone furnish that admitted circumstance. -/
theorem coherent_spirit_from_admitted_witness {σ : Type v}
    (admitted : σ → Prop) (intellect immaterial created finite : σ → α → Prop)
    (caseInRange : ∃ t x, admitted t ∧ intellect t x ∧ immaterial t x ∧ created t x)
    (earlierBound : ∀ t x, intellect t x → created t x → finite t x) :
    ∃ t x, admitted t ∧ intellect t x ∧ immaterial t x ∧ created t x ∧ finite t x := by
  obtain ⟨t, x, accessible, thinks, freeOfMatter, creature⟩ := caseInRange
  exact ⟨t, x, accessible, thinks, freeOfMatter, creature, earlierBound t x thinks creature⟩

end Suarez.Integrated
