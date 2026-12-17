import Batteries.Tactic.Classical
import Aesop

namespace Suarez.Accidents

/-- DM LII.1 §§7–11. Where a body is depends on the locations of its parts. Its posture or orientation
    also depends on how those parts are ordered. A body can change the arrangement of its parts within
    the same region, so knowing the region alone need not determine its posture. -/
theorem dm_52_1_position_and_presence {Body : Type u} {Stage : Type v} {Part : Type w}
    (wholePlaceSuffices : Body → Prop)
    (postureOfPart localModeOfPart : Part → Prop)
    (partsOrderedAsWhole postureAccount partsMerelyLocated localPresenceAccount : Body → Prop)
    (sameWholePlace rearrangedParts changedPosture : Body → Stage → Stage → Prop)
    (body : Body)
    (before after : Stage)
    (p : Part)
    (rearrangement : sameWholePlace body before after ∧ rearrangedParts body before after)
    (ordering_changes_posture : rearrangedParts body before after → changedPosture body before after)
    (determination_test : wholePlaceSuffices body → (sameWholePlace body before after → ¬ changedPosture body
        before after))
    (posture_of_part : postureOfPart p → localModeOfPart p)
    (account_of_order : partsOrderedAsWhole body → postureAccount body)
    (account_of_location : partsMerelyLocated body → localPresenceAccount body)
    : (changedPosture body before after ∧ ¬ wholePlaceSuffices body) ∧ ((postureOfPart p → localModeOfPart p)
        ∧ (partsOrderedAsWhole body ∧ partsMerelyLocated body → postureAccount body ∧ localPresenceAccount
        body)) := by
  classical
  aesop

/-- DM LII.2 §§2–4. A posture requires parts that can be spatially ordered. Sitting and standing apply
    most directly to bodies with differentiated parts arranged for those activities. A homogeneous body
    can still have an orientation relative to other bodies. -/
theorem dm_52_2_subjects_of_posture {Body : Type u}
    (sitting standing arrangementOfDifferentiatedParts position hasSpatialParts : Body → Prop)
    (b : Body)
    (articulated_positions : sitting b ∨ standing b → arrangementOfDifferentiatedParts b)
    (arrangement_is_position : arrangementOfDifferentiatedParts b → position b)
    (position_requires_parts : position b → hasSpatialParts b)
    : (sitting b ∨ standing b → position b) ∧ (¬ hasSpatialParts b → ¬ position b) := by
  classical
  aesop

end Suarez.Accidents
