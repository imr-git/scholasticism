theory AccidentsLIII
  imports Main
begin

text \<open>DM LIII.1, paragraphs 3–7. Putting an existing cloak on someone makes it true that the
    person is clothed. The change can be accounted for by the cloak’s position relative to the wearer,
    with no further intrinsic change in the person. This is the category Suárez calls having.\<close>
lemma dm_53_1_clothing_as_extrinsic_form:
  fixes newIntrinsicMode :: "'a \<Rightarrow> bool"
    and properlyPlacedOn clothedBy intrinsicModeRequired :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and cloak wearer :: "'a"
  assumes placement_without_internal_change: "properlyPlacedOn cloak wearer \<and> \<not> newIntrinsicMode wearer"
    and wearing_condition: "properlyPlacedOn cloak wearer \<longrightarrow> clothedBy wearer cloak"
    and intrinsic_requirement: "intrinsicModeRequired wearer cloak \<longrightarrow> (clothedBy wearer cloak \<longrightarrow>
        newIntrinsicMode wearer)"
  shows "clothedBy wearer cloak \<and> \<not> intrinsicModeRequired wearer cloak"
  using assms by blast

text \<open>DM LIII.2, paragraphs 1–6. A horse can be equipped and a statue or building adorned. These
    cases extend the account of dress to objects placed by human design. An animal’s own feathers are
    parts of it. An outer garment can still count as worn when another garment intervenes.\<close>
lemma dm_53_2_artificial_adornment:
  fixes artificialOrnament externalAdornment makesItTrueThatBearerIsEquipped naturalPlumage partOfBearer
        layeredOnGarment wornBy :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and a s f b c :: "'a"
  assumes artifact_placement: "artificialOrnament a s \<longrightarrow> externalAdornment a s"
    and adornment_predication: "externalAdornment a s \<longrightarrow> makesItTrueThatBearerIsEquipped a s"
    and feathers_are_parts: "naturalPlumage f b \<longrightarrow> partOfBearer f b"
    and integral_part: "partOfBearer f b \<longrightarrow> \<not> externalAdornment f b"
    and layered_clothing: "layeredOnGarment c a \<and> wornBy a s \<longrightarrow> wornBy c s"
    and wearing_predication: "wornBy c s \<longrightarrow> makesItTrueThatBearerIsEquipped c s"
  shows "((artificialOrnament a s \<longrightarrow> makesItTrueThatBearerIsEquipped a s) \<and> (naturalPlumage f b \<longrightarrow> \<not>
        externalAdornment f b)) \<and> (layeredOnGarment c a \<and> wornBy a s \<longrightarrow> makesItTrueThatBearerIsEquipped c s)"
  using assms by blast

end
