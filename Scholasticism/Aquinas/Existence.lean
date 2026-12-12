namespace Aquinas.Prima

/-- ST I.2.1. Identity makes the predicate essential. Evidence through the terms
    for a particular knower also requires acquaintance with the subject's essence. -/
theorem evidence_in_itself_and_for_us {Term : Type} (subject predicate : Term)
    (essential : Term → Term → Prop) (understood : Term → Prop)
    (selfEssential : ∀ t, essential t t) (identity : subject = predicate)
    (hiddenEssence : ¬ understood subject) :
    essential subject predicate ∧ ¬ (essential subject predicate ∧ understood subject ∧ understood predicate) :=
  ⟨identity ▸ selfEssential subject, fun evidence => hiddenEssence evidence.2.1⟩

/-- ST I.2.2. The known effect singles out its proper cause under a description.
    No premise supplies a definition of that cause's essence. -/
theorem proper_cause_from_effect {E : Type} (existsNow : E → Prop)
    (causes : E → E → Prop) (proper : E → Prop) (effect : E)
    (observed : existsNow effect)
    (depends : existsNow effect → ∃ c, causes c effect)
    (prior : ∀ c, causes c effect → existsNow c)
    (description : ∀ c, causes c effect → proper c) :
    ∃ c, existsNow c ∧ proper c := by
  obtain ⟨c, hc⟩ := depends observed
  exact ⟨c, prior c hc, description c hc⟩

/-- Membership in the reflexive chain of predecessors of an observed item. -/
def InSeries {E : Type} (precedes : E → E → Prop) (a b : E) : Prop :=
  ∀ S : E → Prop, S b → (∀ p c, precedes p c → S c → S p) → S a

theorem series_has_first {E : Type} {R : E → E → Prop} (ordered : WellFounded R) (x : E) :
    ∃ r, InSeries R r x ∧ ¬ ∃ p, R p r := by
  induction x using ordered.induction with
  | h x ih =>
    by_cases incoming : ∃ p, R p x
    · obtain ⟨p, hp⟩ := incoming
      obtain ⟨r, chain, first⟩ := ih p hp
      exact ⟨r, fun S hx step => chain S (step p x hp hx) step, first⟩
    · exact ⟨x, fun _ hx _ => hx, incoming⟩

/-- Actuality in the mover and unactualized potency in the moved must concern the
    same respect, at the same time, for the exclusion of self-motion to follow. -/
theorem no_self_actualization {E F : Type} (moves : E → E → F → Prop)
    (actual potential : E → F → Prop)
    (transition : ∀ m x f, moves m x f → actual m f ∧ potential x f)
    (exclusive : ∀ x f, actual x f → ¬ potential x f) :
    ∀ x f, ¬ moves x x f := by
  intro x f motion
  exact exclusive x f (transition x x f motion).1 (transition x x f motion).2

/-- First way. Start with the mover of a perceived change, so the conclusion
    includes an active mover even when the chain back from it has length zero. -/
theorem first_way {E : Type} (moves : E → E → Prop) (changed : E)
    (moving : ∃ m, moves m changed) (order : WellFounded moves) :
    ∃ r, (∃ y, moves r y) ∧ InSeries moves r changed ∧ ¬ ∃ p, moves p r := by
  obtain ⟨m, hm⟩ := moving
  obtain ⟨r, chain, first⟩ := series_has_first order m
  exact ⟨r, chain (fun x => ∃ y, moves x y) ⟨changed, hm⟩ (fun p c h _ => ⟨c, h⟩),
    fun S hx step => chain S (step m changed hm hx) step, first⟩

/-- Second way. Explanatory priority excludes self-causation. The ban on regress
    in the essentially ordered series is the separate well-foundedness premise. -/
theorem second_way {E : Type} (causes prior : E → E → Prop) (effect : E)
    (observed : ∃ c, causes c effect) (priority : ∀ c x, causes c x → prior c x)
    (irreflexive : ∀ x, ¬ prior x x) (order : WellFounded causes) :
    (∀ x, ¬ causes x x) ∧
    ∃ r, (∃ y, causes r y) ∧ InSeries causes r effect ∧ ¬ ∃ p, causes p r :=
  ⟨fun x h => irreflexive x (priority x x h), first_way causes effect observed order⟩

/-- Third way. The common past time is an explicit collective premise.
    A source of another's necessity is itself necessary. -/
theorem third_way {E T : Type} (existsAt : E → T → Prop) (contingent : E → Prop)
    (borrowsFrom : E → E → Prop) (past : T → Prop) (now : T)
    (present : ∃ x, existsAt x now)
    (commonLapse : (∀ x, contingent x) → ∃ t, past t ∧ ∀ x, ¬ existsAt x t)
    (noNewBeingFromNothing : ∀ t, past t → (∀ x, ¬ existsAt x t) → ∀ x, ¬ existsAt x now)
    (lenderNecessary : ∀ p x, borrowsFrom p x → ¬ contingent p)
    (order : WellFounded borrowsFrom) :
    ∃ r, ¬ contingent r ∧ ¬ ∃ p, borrowsFrom p r := by
  have someNecessary : ∃ x, ¬ contingent x := by
    apply Classical.byContradiction
    intro none
    obtain ⟨t, before, empty⟩ := commonLapse (fun x => Classical.byContradiction (fun h => none ⟨x, h⟩))
    obtain ⟨x, hx⟩ := present
    exact noNewBeingFromNothing t before empty x hx
  obtain ⟨n, necessary⟩ := someNecessary
  obtain ⟨r, chain, first⟩ := series_has_first order n
  exact ⟨r, chain (fun x => ¬ contingent x) necessary (fun p c h _ => lenderNecessary p c h), first⟩

/-- Fourth way. Comparison is relative to a common exemplar of transcendental
    perfections. Its causal status is a second metaphysical principle. -/
theorem fourth_way {E F : Type} (more : E → E → F → Prop) (perfect : E → F → Prop)
    (exceeds : E → E → F → Prop) (imparts : E → E → F → Prop)
    (degrees : ∃ a b f, more a b f)
    (exemplar : ∀ a b f, more a b f → ∃ m, ∀ x k, perfect x k → exceeds m x k)
    (causalMax : ∀ m x k, exceeds m x k → perfect x k → imparts m x k) :
    ∃ m, ∀ x k, perfect x k → exceeds m x k ∧ imparts m x k := by
  obtain ⟨a, b, f, gradation⟩ := degrees
  obtain ⟨m, maximal⟩ := exemplar a b f gradation
  exact ⟨m, fun x k hx => ⟨maximal x k hx, causalMax m x k (maximal x k hx) hx⟩⟩

/-- Fifth way. The arrow analogy licenses intelligent direction of a process.
    The passage to one governor of the whole order requires a premise about
    the natural processes taken jointly. -/
theorem fifth_way {E : Type} (natural : E → Prop) (order : E)
    (knows regular purposive : E → Prop) (directs member : E → E → Prop)
    (unknowing : ¬ knows order) (regularity : regular order)
    (byAnEnd : ∀ x, regular x → purposive x)
    (director : ∀ x, ¬ knows x → purposive x → ∃ d, knows d ∧ directs d x)
    (whole : ∀ x, natural x → member x order)
    (ordersParts : ∀ d x, directs d order → member x order → directs d x) :
    ∃ d, knows d ∧ ∀ x, natural x → directs d x := by
  obtain ⟨d, intelligent, governs⟩ := director order unknowing (byAnEnd order regularity)
  exact ⟨d, intelligent, fun x hx => ordersParts d x governs (whole x hx)⟩

end Aquinas.Prima
