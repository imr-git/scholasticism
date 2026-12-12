theory AccidentsLI
  imports Main
begin

text \<open>DM LI.1, paragraphs 14–21. Moving a body can change its location while preserving its
    substance, size and qualities. Location consequently varies independently of those features. Suárez
    takes it to be at least a distinct mode of the body and allows local presence without an enclosure.\<close>
lemma dm_51_1_intrinsic_local_presence:
  fixes unchangedQuantity changedPresence presenceIdenticalToQuantity unenclosedOuterBody locallyPresent
        externallyEnclosed :: "'body \<Rightarrow> bool"
    and body b :: "'body"
  assumes translation: "unchangedQuantity body \<and> changedPresence body"
    and identity_test: "presenceIdenticalToQuantity body \<longrightarrow> (unchangedQuantity body \<longrightarrow> \<not> changedPresence body)"
    and unenclosed_location: "unenclosedOuterBody b \<longrightarrow> locallyPresent b \<and> \<not> externallyEnclosed b"
  shows "\<not> presenceIdenticalToQuantity body \<and> (unenclosedOuterBody b \<longrightarrow> locallyPresent b \<and> \<not>
        externallyEnclosed b)"
  using assms by blast

text \<open>DM LI.2, paragraphs 4–10. Being somewhere requires location. Being in a containing place
    also requires another body’s enclosing surface. The outermost sphere of Suárez’s cosmological
    example has a location even though no further body encloses it.\<close>
lemma dm_51_2_somewhere_without_a_container:
  fixes outermost hasIntrinsicLocation enclosed occupiesEnclosingPlace somewhere :: "'body \<Rightarrow> bool"
    and b :: "'body"
  assumes outermost_case: "outermost b \<longrightarrow> hasIntrinsicLocation b \<and> \<not> enclosed b"
    and enclosure_required: "occupiesEnclosingPlace b \<longrightarrow> enclosed b"
    and location_suffices: "hasIntrinsicLocation b \<longrightarrow> somewhere b"
  shows "outermost b \<longrightarrow> somewhere b \<and> \<not> occupiesEnclosingPlace b"
  using assms by blast

text \<open>DM LI.3, paragraphs 8–13, 17–23. Suárez allows a finite spirit to change where it is. The
    change concerns the spirit itself and can leave its substance intact. Merely acting on a different
    body would not account for a change in the spirit’s own location.\<close>
lemma dm_51_3_created_spiritual_presence:
  fixes changesItsOwnLocation intrinsicChangeOfPresence hasIntrinsicLocation finiteSpiritMoves
        lacksBodilyQuantity :: "'spirit \<Rightarrow> bool"
    and s :: "'spirit"
  assumes change_of_location: "changesItsOwnLocation s \<longrightarrow> intrinsicChangeOfPresence s"
    and intrinsic_location: "intrinsicChangeOfPresence s \<longrightarrow> hasIntrinsicLocation s"
    and finite_spirit_case: "finiteSpiritMoves s \<longrightarrow> changesItsOwnLocation s \<and> lacksBodilyQuantity s"
  shows "finiteSpiritMoves s \<longrightarrow> hasIntrinsicLocation s \<and> lacksBodilyQuantity s"
  using assms by blast

text \<open>DM LI.4, paragraphs 2–7, 19–23, 27, 37. A finite spirit can be present at a determinate
    place without having spatial parts or acting on a surrounding body. A body occupies a region through
    the spatial distribution of its parts. Suárez distinguishes both kinds of presence from God’s
    essential omnipresence.\<close>
lemma dm_51_4_two_modes_of_presence:
  fixes finiteSpiritPresent determinateLocation lacksQuantity locatedByDistributionOfParts
        quantitativelyPresent essentiallyOmnipresent hasFiniteLocalMode :: "'a \<Rightarrow> bool"
    and s b g :: "'a"
  assumes presence_of_spirit: "finiteSpiritPresent s \<longrightarrow> determinateLocation s \<and> lacksQuantity s"
    and distributed_parts: "locatedByDistributionOfParts s \<longrightarrow> \<not> lacksQuantity s"
    and bodily_presence: "quantitativelyPresent b \<longrightarrow> locatedByDistributionOfParts b"
    and divine_presence: "essentiallyOmnipresent g \<longrightarrow> \<not> hasFiniteLocalMode g"
  shows "(finiteSpiritPresent s \<longrightarrow> determinateLocation s \<and> \<not> locatedByDistributionOfParts s) \<and>
        (quantitativelyPresent b \<longrightarrow> locatedByDistributionOfParts b) \<and> (essentiallyOmnipresent g \<longrightarrow> \<not>
        hasFiniteLocalMode g)"
  using assms by blast

text \<open>DM LI.5, paragraphs 2–12. On Suárez’s Eucharistic premise, the bread ceases to exist while
    its particular quantity remains at a location. That quantity therefore has a local presence
    distinguishable from the bread’s. He extends the argument to other finite features insofar as they
    have existence of their own.\<close>
lemma dm_51_5_accidents_have_presence_from_separation:
  fixes quantitySurvives substanceSurvives preservesPresence particularFiniteFeature intrinsicExistence
        hasItsOwnLocation :: "'a \<Rightarrow> bool"
    and q b x :: "'a"
  assumes separation_case: "quantitySurvives q \<and> \<not> substanceSurvives b"
    and location_of_quantity: "quantitySurvives q \<longrightarrow> preservesPresence q"
    and bearer_needed_for_bodily_location: "preservesPresence b \<longrightarrow> substanceSurvives b"
    and existence_of_feature: "particularFiniteFeature x \<longrightarrow> intrinsicExistence x"
    and finite_existence_is_located: "intrinsicExistence x \<longrightarrow> hasItsOwnLocation x"
  shows "(preservesPresence q \<and> \<not> preservesPresence b \<and> (particularFiniteFeature x \<longrightarrow> hasItsOwnLocation x)) \<and>
        ((q \<noteq> b))"
proof -
  have present: "preservesPresence q" using separation_case location_of_quantity by blast
  have absent: "\<not> preservesPresence b" using separation_case bearer_needed_for_bodily_location by blast
  have distinct: "q \<noteq> b" using present absent by auto
  from present absent distinct existence_of_feature finite_existence_is_located show ?thesis by blast
qed

lemma dm_51_5_accidents_have_presence:
  fixes quantitySurvives substanceSurvives preservesPresence particularFiniteFeature intrinsicExistence
        hasItsOwnLocation :: "'a \<Rightarrow> bool"
    and q b x :: "'a"
  assumes separation_case: "quantitySurvives q \<and> \<not> substanceSurvives b"
    and location_of_quantity: "quantitySurvives q \<longrightarrow> preservesPresence q"
    and bearer_needed_for_bodily_location: "preservesPresence b \<longrightarrow> substanceSurvives b"
    and existence_of_feature: "particularFiniteFeature x \<longrightarrow> intrinsicExistence x"
    and finite_existence_is_located: "intrinsicExistence x \<longrightarrow> hasItsOwnLocation x"
    and persistence_test: "preservesPresence q \<and> \<not> preservesPresence b \<longrightarrow> (q \<noteq> b)"
  shows "(preservesPresence q \<and> \<not> preservesPresence b \<and> (particularFiniteFeature x \<longrightarrow> hasItsOwnLocation x)) \<and>
        ((q \<noteq> b))"
  by (rule dm_51_5_accidents_have_presence_from_separation[where q=q and b=b and x=x
        and quantitySurvives=quantitySurvives and substanceSurvives=substanceSurvives
        and preservesPresence=preservesPresence and particularFiniteFeature=particularFiniteFeature
        and intrinsicExistence=intrinsicExistence and hasItsOwnLocation=hasItsOwnLocation,
        OF separation_case location_of_quantity
        bearer_needed_for_bodily_location existence_of_feature finite_existence_is_located])

text \<open>DM LI.6, paragraphs 2–8, 11–12. Quantity gives ordinary bodies a presence with different
    parts in different places. Suárez distinguishes this from the determinate presence of the substance
    considered in itself. Divine omnipresence falls outside the categories, and sacramental presence
    leaves room for an exceptional way of being present.\<close>
lemma dm_51_6_ordering_local_modes:
  fixes materialSubstanceWithQuantity intrinsicSubstantialPresence quantitativelyExtended
        hasDeterminateLocation locatedByDistributedParts divineOmnipresence accidentalMode hasFiniteLocalMode
        sacramentalPresence finiteAccidentalPresence ordinaryDistributionOfParts :: "'a \<Rightarrow> bool"
    and b g c :: "'a"
  assumes bodily_extension: "materialSubstanceWithQuantity b \<longrightarrow> intrinsicSubstantialPresence b \<and>
        quantitativelyExtended b"
    and substantial_presence: "intrinsicSubstantialPresence b \<longrightarrow> hasDeterminateLocation b"
    and distribution_of_parts: "quantitativelyExtended b \<longrightarrow> locatedByDistributedParts b"
    and divine_omnipresence: "divineOmnipresence g \<longrightarrow> \<not> accidentalMode g"
    and categorical_location: "hasFiniteLocalMode g \<longrightarrow> accidentalMode g"
    and sacramental_exception: "sacramentalPresence c \<longrightarrow> finiteAccidentalPresence c \<and> \<not>
        ordinaryDistributionOfParts c"
    and exceptional_finite_presence: "finiteAccidentalPresence c \<longrightarrow> hasFiniteLocalMode c"
  shows "((materialSubstanceWithQuantity b \<longrightarrow> hasDeterminateLocation b \<and> locatedByDistributedParts b) \<and>
        (divineOmnipresence g \<longrightarrow> \<not> hasFiniteLocalMode g)) \<and> (sacramentalPresence c \<longrightarrow> hasFiniteLocalMode c \<and> \<not>
        ordinaryDistributionOfParts c)"
  using assms by blast

end
