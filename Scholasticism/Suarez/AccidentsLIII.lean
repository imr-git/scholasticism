import Batteries.Tactic.Classical
import Aesop

namespace Suarez.Accidents

/-- DM LIII.1 §§3–7. Putting an existing cloak on someone makes it true that the person is clothed. The
    change can be accounted for by the cloak’s position relative to the wearer, with no further
    intrinsic change in the person. This is the category Suárez calls having. -/
theorem dm_53_1_clothing_as_extrinsic_form {Entity : Type u}
    (newIntrinsicMode : Entity → Prop)
    (properlyPlacedOn clothedBy intrinsicModeRequired : Entity → Entity → Prop)
    (cloak wearer : Entity)
    (placement_without_internal_change : properlyPlacedOn cloak wearer ∧ ¬ newIntrinsicMode wearer)
    (wearing_condition : properlyPlacedOn cloak wearer → clothedBy wearer cloak)
    (intrinsic_requirement : intrinsicModeRequired wearer cloak → (clothedBy wearer cloak → newIntrinsicMode
        wearer))
    : clothedBy wearer cloak ∧ ¬ intrinsicModeRequired wearer cloak := by
  classical
  aesop

/-- DM LIII.2 §§1–6. A horse can be equipped and a statue or building adorned. These cases extend the
    account of dress to objects placed by human design. An animal’s own feathers are parts of it. An
    outer garment can still count as worn when another garment intervenes. -/
theorem dm_53_2_artificial_adornment {Entity : Type u}
    (artificialOrnament externalAdornment makesItTrueThatBearerIsEquipped naturalPlumage partOfBearer
        layeredOnGarment wornBy : Entity → Entity → Prop)
    (a s f b c : Entity)
    (artifact_placement : artificialOrnament a s → externalAdornment a s)
    (adornment_predication : externalAdornment a s → makesItTrueThatBearerIsEquipped a s)
    (feathers_are_parts : naturalPlumage f b → partOfBearer f b)
    (integral_part : partOfBearer f b → ¬ externalAdornment f b)
    (layered_clothing : layeredOnGarment c a ∧ wornBy a s → wornBy c s)
    (wearing_predication : wornBy c s → makesItTrueThatBearerIsEquipped c s)
    : ((artificialOrnament a s → makesItTrueThatBearerIsEquipped a s) ∧ (naturalPlumage f b → ¬
        externalAdornment f b)) ∧ (layeredOnGarment c a ∧ wornBy a s → makesItTrueThatBearerIsEquipped c s)
        := by
  classical
  aesop

end Suarez.Accidents
