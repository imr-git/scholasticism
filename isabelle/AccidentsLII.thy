theory AccidentsLII
  imports Main
begin

text \<open>DM LII.1, paragraphs 7–11. Where a body is depends on the locations of its parts. Its
    posture or orientation also depends on how those parts are ordered. A body can change the
    arrangement of its parts within the same region, so knowing the region alone need not determine its
    posture.\<close>
lemma dm_52_1_position_and_presence:
  fixes wholePlaceSuffices :: "'body \<Rightarrow> bool"
    and postureOfPart localModeOfPart :: "'part \<Rightarrow> bool"
    and partsOrderedAsWhole postureAccount partsMerelyLocated localPresenceAccount :: "'body \<Rightarrow> bool"
    and sameWholePlace rearrangedParts changedPosture :: "'body \<Rightarrow> 'stage \<Rightarrow> 'stage \<Rightarrow> bool"
    and body :: "'body"
    and before after :: "'stage"
    and p :: "'part"
  assumes rearrangement: "sameWholePlace body before after \<and> rearrangedParts body before after"
    and ordering_changes_posture: "rearrangedParts body before after \<longrightarrow> changedPosture body before after"
    and determination_test: "wholePlaceSuffices body \<longrightarrow> (sameWholePlace body before after \<longrightarrow> \<not> changedPosture
        body before after)"
    and posture_of_part: "postureOfPart p \<longrightarrow> localModeOfPart p"
    and account_of_order: "partsOrderedAsWhole body \<longrightarrow> postureAccount body"
    and account_of_location: "partsMerelyLocated body \<longrightarrow> localPresenceAccount body"
  shows "(changedPosture body before after \<and> \<not> wholePlaceSuffices body) \<and> ((postureOfPart p \<longrightarrow> localModeOfPart
        p) \<and> (partsOrderedAsWhole body \<and> partsMerelyLocated body \<longrightarrow> postureAccount body \<and> localPresenceAccount
        body))"
  using assms by blast

text \<open>DM LII.2, paragraphs 2–4. A posture requires parts that can be spatially ordered. Sitting
    and standing apply most directly to bodies with differentiated parts arranged for those activities.
    A homogeneous body can still have an orientation relative to other bodies.\<close>
lemma dm_52_2_subjects_of_posture:
  fixes sitting standing arrangementOfDifferentiatedParts position hasSpatialParts :: "'body \<Rightarrow> bool"
    and b :: "'body"
  assumes articulated_positions: "sitting b \<or> standing b \<longrightarrow> arrangementOfDifferentiatedParts b"
    and arrangement_is_position: "arrangementOfDifferentiatedParts b \<longrightarrow> position b"
    and position_requires_parts: "position b \<longrightarrow> hasSpatialParts b"
  shows "(sitting b \<or> standing b \<longrightarrow> position b) \<and> (\<not> hasSpatialParts b \<longrightarrow> \<not> position b)"
  using assms by blast

end
