import Aesop

namespace Suarez.Causes

/-- DM XIV.1, §§1–5. A property such as warmth ordinarily needs a subject in which to exist. The
    subject is part of the whole we describe as a warm body. To analyze warmth itself, however,
    we need not treat the body as one of the constituents of warmth. -/
theorem dm_14_01_subject_of_an_accident {α : Type u}
    (inheres materiallySupports constituentOf : α → α → Prop)
    (constitutedBy : α → α → α → Prop)
    (simpleForm : α → Prop)
    (s f whole : α)
    (inherence : inheres f s)
    (support : inheres f s → materiallySupports s f)
    (whole_rule : constitutedBy whole s f)
    (component : constitutedBy whole s f → constituentOf s whole)
    (simple_form : simpleForm f)
    (simplicity : simpleForm f → ¬ constituentOf s f) :
    materiallySupports s f ∧ constituentOf s whole ∧ ¬ constituentOf s f := by
  aesop

/-- DM XIV.2, §§4–8, 11–12. If a substance already has the capacity to bear a property, no extra
    feature is needed to give it that same capacity. The property’s actual presence in the
    substance realizes the capacity. For particular properties a further property can still serve
    as the immediate bearer. -/
theorem dm_14_02_immediate_reception {α : Type u}
    (canReceiveThroughItsOwnNature requiresAnAdditionalCapacity actuallyInheres directlyReceives : α → α → Prop)
    (s f : α)
    (capacity : canReceiveThroughItsOwnNature s f)
    (addition : requiresAnAdditionalCapacity s f → ¬ canReceiveThroughItsOwnNature s f)
    (inherence : actuallyInheres f s)
    (immediacy : actuallyInheres f s ∧ ¬ requiresAnAdditionalCapacity s f → directlyReceives s f) :
    directlyReceives s f := by
  aesop

/-- DM XIV.3, §§2, 15–16, 36–44, 60. Suárez treats bodily dimensions as something the human
    body’s matter bears. The soul is spiritual, and the whole human being can be called extended
    because its matter has dimensions. Created spirits can bear properties appropriate to them.
    Compatible bodily properties may survive a change of substantial form. -/
theorem dm_14_03_subject_of_quantity {α : Type u}
    (inheres inheresInPartIn givesDimensionsTo : α → α → Prop)
    (extended : α → Prop)
    (compositeOf : α → α → α → Prop)
    (q m soul body : α)
    (subjects : inheres q m ∨ inheresInPartIn q soul)
    (incorporeal : inheresInPartIn q soul → extended soul)
    (spirit : ¬ extended soul)
    (whole : compositeOf body m soul)
    (denomination : inheres q m ∧ compositeOf body m soul → givesDimensionsTo q body) :
    inheres q m ∧ givesDimensionsTo q body ∧ ¬ inheresInPartIn q soul := by
  aesop

/-- DM XIV.3, §§36–41, 44, 60. Suppose the material subject persists and the new form introduces
    nothing that would displace its quantity. Suárez then sees no obstacle to the very same
    quantity persisting across the change. He presents actual persistence under those conditions
    as the more probable natural account. -/
theorem dm_14_03_persistence_of_quantity {α : Type u}
    (sameMaterialSubject compatibleDisposition destroyedIn otherCauseOfLoss remainsTheSameIndividualThrough : α → α → Prop)
    (q m change : α)
    (identity : sameMaterialSubject m change ∧ compatibleDisposition q change)
    (loss : destroyedIn q change → ¬ sameMaterialSubject m change ∨ ¬ compatibleDisposition q change ∨ otherCauseOfLoss q change)
    (no_other : ¬ otherCauseOfLoss q change)
    (continuity : ¬ destroyedIn q change → remainsTheSameIndividualThrough q change) :
    remainsTheSameIndividualThrough q change := by
  aesop

/-- DM XIV.4, §§6–12. One property may directly support another when it suffices for the specific
    difference the second makes to its subject. The substance can then support the second
    property indirectly. At least one link in the sequence must be a property borne directly by
    the substance. -/
theorem dm_14_04_proximate_accidental_subject {α : Type u}
    (immediatelyInheres sufficientForEffect indirectlySupportsAsSubject : α → α → Prop)
    (supportedThroughAnIntermediateBearer : α → α → α → Prop)
    (color quantity body : α)
    (proximate : immediatelyInheres color quantity)
    (root : immediatelyInheres quantity body)
    (mediation : immediatelyInheres color quantity ∧ immediatelyInheres quantity body → supportedThroughAnIntermediateBearer color quantity body)
    (sufficiency : sufficientForEffect quantity color)
    (remoteness : supportedThroughAnIntermediateBearer color quantity body ∧ sufficientForEffect quantity color → indirectlySupportsAsSubject body color) :
    supportedThroughAnIntermediateBearer color quantity body ∧ indirectlySupportsAsSubject body color := by
  aesop

end Suarez.Causes
