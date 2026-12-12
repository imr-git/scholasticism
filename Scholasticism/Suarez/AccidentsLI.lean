import Batteries.Tactic.Classical
import Aesop

namespace Suarez.Accidents

/-- DM LI.1 §§14–21. Moving a body can change its location while preserving its substance, size and
    qualities. Location consequently varies independently of those features. Suárez takes it to be at
    least a distinct mode of the body and allows local presence without an enclosure. -/
theorem dm_51_1_intrinsic_local_presence {Body : Type u}
    (unchangedQuantity changedPresence presenceIdenticalToQuantity unenclosedOuterBody locallyPresent
        externallyEnclosed : Body → Prop)
    (body b : Body)
    (translation : unchangedQuantity body ∧ changedPresence body)
    (identity_test : presenceIdenticalToQuantity body → (unchangedQuantity body → ¬ changedPresence body))
    (unenclosed_location : unenclosedOuterBody b → locallyPresent b ∧ ¬ externallyEnclosed b)
    : ¬ presenceIdenticalToQuantity body ∧ (unenclosedOuterBody b → locallyPresent b ∧ ¬ externallyEnclosed
        b) := by
  classical
  aesop

/-- DM LI.2 §§4–10. Being somewhere requires location. Being in a containing place also requires another
    body’s enclosing surface. The outermost sphere of Suárez’s cosmological example has a location even
    though no further body encloses it. -/
theorem dm_51_2_somewhere_without_a_container {Body : Type u}
    (outermost hasIntrinsicLocation enclosed occupiesEnclosingPlace somewhere : Body → Prop)
    (b : Body)
    (outermost_case : outermost b → hasIntrinsicLocation b ∧ ¬ enclosed b)
    (enclosure_required : occupiesEnclosingPlace b → enclosed b)
    (location_suffices : hasIntrinsicLocation b → somewhere b)
    : outermost b → somewhere b ∧ ¬ occupiesEnclosingPlace b := by
  classical
  aesop

/-- DM LI.3 §§8–13, 17–23. Suárez allows a finite spirit to change where it is. The change concerns the
    spirit itself and can leave its substance intact. Merely acting on a different body would not
    account for a change in the spirit’s own location. -/
theorem dm_51_3_created_spiritual_presence {Spirit : Type u}
    (changesItsOwnLocation intrinsicChangeOfPresence hasIntrinsicLocation finiteSpiritMoves
        lacksBodilyQuantity : Spirit → Prop)
    (s : Spirit)
    (change_of_location : changesItsOwnLocation s → intrinsicChangeOfPresence s)
    (intrinsic_location : intrinsicChangeOfPresence s → hasIntrinsicLocation s)
    (finite_spirit_case : finiteSpiritMoves s → changesItsOwnLocation s ∧ lacksBodilyQuantity s)
    : finiteSpiritMoves s → hasIntrinsicLocation s ∧ lacksBodilyQuantity s := by
  classical
  aesop

/-- DM LI.4 §§2–7, 19–23, 27, 37. A finite spirit can be present at a determinate place without having
    spatial parts or acting on a surrounding body. A body occupies a region through the spatial
    distribution of its parts. Suárez distinguishes both kinds of presence from God’s essential
    omnipresence. -/
theorem dm_51_4_two_modes_of_presence {Entity : Type u}
    (finiteSpiritPresent determinateLocation lacksQuantity locatedByDistributionOfParts quantitativelyPresent
        essentiallyOmnipresent hasFiniteLocalMode : Entity → Prop)
    (s b g : Entity)
    (presence_of_spirit : finiteSpiritPresent s → determinateLocation s ∧ lacksQuantity s)
    (distributed_parts : locatedByDistributionOfParts s → ¬ lacksQuantity s)
    (bodily_presence : quantitativelyPresent b → locatedByDistributionOfParts b)
    (divine_presence : essentiallyOmnipresent g → ¬ hasFiniteLocalMode g)
    : (finiteSpiritPresent s → determinateLocation s ∧ ¬ locatedByDistributionOfParts s) ∧
        (quantitativelyPresent b → locatedByDistributionOfParts b) ∧ (essentiallyOmnipresent g → ¬
        hasFiniteLocalMode g) := by
  classical
  aesop

/-- DM LI.5 §§2–12. On Suárez’s Eucharistic premise, the bread ceases to exist while its particular
    quantity remains at a location. That quantity therefore has a local presence distinguishable from
    the bread’s. He extends the argument to other finite features insofar as they have existence of
    their own. -/
theorem dm_51_5_accidents_have_presence_from_separation {Entity : Type u}
    (quantitySurvives substanceSurvives preservesPresence particularFiniteFeature intrinsicExistence
        hasItsOwnLocation : Entity → Prop)
    (q b x : Entity)
    (separation_case : quantitySurvives q ∧ ¬ substanceSurvives b)
    (location_of_quantity : quantitySurvives q → preservesPresence q)
    (bearer_needed_for_bodily_location : preservesPresence b → substanceSurvives b)
    (existence_of_feature : particularFiniteFeature x → intrinsicExistence x)
    (finite_existence_is_located : intrinsicExistence x → hasItsOwnLocation x)
    : (preservesPresence q ∧ ¬ preservesPresence b ∧
        (particularFiniteFeature x → hasItsOwnLocation x)) ∧ q ≠ b := by
  have present : preservesPresence q := location_of_quantity separation_case.1
  have absent : ¬ preservesPresence b := fun hb =>
    separation_case.2 (bearer_needed_for_bodily_location hb)
  have distinct : q ≠ b := fun same => absent (same ▸ present)
  exact ⟨⟨present, absent, fun hx => finite_existence_is_located (existence_of_feature hx)⟩, distinct⟩

/-- The original statement of LI.5, with the separation test available as an explicit premise. -/
theorem dm_51_5_accidents_have_presence {Entity : Type u}
    (quantitySurvives substanceSurvives preservesPresence particularFiniteFeature intrinsicExistence
        hasItsOwnLocation : Entity → Prop)
    (q b x : Entity)
    (separation_case : quantitySurvives q ∧ ¬ substanceSurvives b)
    (location_of_quantity : quantitySurvives q → preservesPresence q)
    (bearer_needed_for_bodily_location : preservesPresence b → substanceSurvives b)
    (existence_of_feature : particularFiniteFeature x → intrinsicExistence x)
    (finite_existence_is_located : intrinsicExistence x → hasItsOwnLocation x)
    (persistence_test : preservesPresence q ∧ ¬ preservesPresence b → (q ≠ b))
    : (preservesPresence q ∧ ¬ preservesPresence b ∧ (particularFiniteFeature x → hasItsOwnLocation x)) ∧ ((q
        ≠ b)) := by
  clear persistence_test
  exact dm_51_5_accidents_have_presence_from_separation quantitySurvives substanceSurvives preservesPresence
    particularFiniteFeature intrinsicExistence hasItsOwnLocation q b x separation_case
    location_of_quantity bearer_needed_for_bodily_location existence_of_feature finite_existence_is_located

/-- DM LI.6 §§2–8, 11–12. Quantity gives ordinary bodies a presence with different parts in different
    places. Suárez distinguishes this from the determinate presence of the substance considered in
    itself. Divine omnipresence falls outside the categories, and sacramental presence leaves room for
    an exceptional way of being present. -/
theorem dm_51_6_ordering_local_modes {Entity : Type u}
    (materialSubstanceWithQuantity intrinsicSubstantialPresence quantitativelyExtended hasDeterminateLocation
        locatedByDistributedParts divineOmnipresence accidentalMode hasFiniteLocalMode sacramentalPresence
        finiteAccidentalPresence ordinaryDistributionOfParts : Entity → Prop)
    (b g c : Entity)
    (bodily_extension : materialSubstanceWithQuantity b → intrinsicSubstantialPresence b ∧
        quantitativelyExtended b)
    (substantial_presence : intrinsicSubstantialPresence b → hasDeterminateLocation b)
    (distribution_of_parts : quantitativelyExtended b → locatedByDistributedParts b)
    (divine_omnipresence : divineOmnipresence g → ¬ accidentalMode g)
    (categorical_location : hasFiniteLocalMode g → accidentalMode g)
    (sacramental_exception : sacramentalPresence c → finiteAccidentalPresence c ∧ ¬
        ordinaryDistributionOfParts c)
    (exceptional_finite_presence : finiteAccidentalPresence c → hasFiniteLocalMode c)
    : ((materialSubstanceWithQuantity b → hasDeterminateLocation b ∧ locatedByDistributedParts b) ∧
        (divineOmnipresence g → ¬ hasFiniteLocalMode g)) ∧ (sacramentalPresence c → hasFiniteLocalMode c ∧ ¬
        ordinaryDistributionOfParts c) := by
  classical
  aesop

end Suarez.Accidents
