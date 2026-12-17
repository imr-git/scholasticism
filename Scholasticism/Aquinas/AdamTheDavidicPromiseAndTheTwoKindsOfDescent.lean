import Scholasticism.Lombard.SanctificationAndDivineAgencyArguments
import Scholasticism.Aquinas.BodilyVisionInquiryAndAssentAtTheAnnunciation

namespace Aquinas.AdamTheDavidicPromiseAndTheTwoKindsOfDescent

/-- III.31.1, arg. 1. The objection reads the second man from heaven in 1 Corinthians 15 as assigning heavenly matter. The dispute concerns the respect according to which origin is predicated. -/
theorem a_contrast_of_heavenly_and_earthly_origin_excludes_shared_matter_only_if_both_descriptions_answer_the_material_question
    {P : Type}
    (heavenly earthlyMatter : P → Prop)
    (christ : P)
    (paul : heavenly christ)
    (sameRespect : ∀ p, heavenly p → ¬ earthlyMatter p) :
    ¬ earthlyMatter christ := sameRespect _ paul

/-- III.31.1, ad 1. Aquinas distinguishes the matter of Christ’s body from its formative power and from his divinity. Interpreting Paul’s description by the second respect preserves the first. The instance prevents the term heavenly from universally excluding earthly matter. -/
theorem an_earthly_bodily_origin_can_accompany_the_heavenly_agency_to_which_paul_refers
    {P : Type}
    (materialEarthly powerFromHeaven calledHeavenly : P → Prop)
    (christ : P)
    (matter : materialEarthly christ)
    (agent : powerFromHeaven christ)
    (usage : ∀ p, powerFromHeaven p → calledHeavenly p) :
    (materialEarthly christ ∧ calledHeavenly christ) ∧ ¬ (∀ p, calledHeavenly p → ¬ materialEarthly p) := by
  have name := usage _ agent
  exact ⟨⟨matter,name⟩,fun all => all _ name matter⟩

/-- III.31.1, arg. 2. The objection treats a new formation from earth as a greater wonder than using matter already human. The comparative judgment yields the proposed choice only if maximal wonder is the governing criterion. -/
theorem the_proposal_of_earth_in_place_of_descended_matter_depends_on_choosing_every_detail_by_the_greatest_wonder
    {M : Type}
    (moreWonderful preferred : M → M → Prop)
    (earth human : M)
    (comparison : moreWonderful earth human)
    (measure : ∀ a b, moreWonderful a b → preferred a b) :
    preferred earth human := measure _ _ comparison

/-- III.31.1, ad 2. Aquinas recalls III.29.1 ad 2 on miracles believed and miracles confirming belief. Add his stated end of healing the lineage which needs healing. The earlier distinction and this end together explain the preference for matter from Adam even if another origin were more striking. -/
theorem the_incarnation_as_an_article_of_faith_is_evaluated_by_its_redemptive_end_without_a_rule_maximizing_public_wonder
    {E : Type}
    (believed confirms manifest servesHealing fitting : E → Prop)
    (embodiment sign : E)
    (confession : believed embodiment ∧ ¬ manifest embodiment)
    (publicSign : confirms sign)
    (office : ∀ e, confirms e → manifest e)
    (healing : servesHealing embodiment)
    (wisdom : ∀ e, servesHealing e → fitting e) :
    fitting embodiment ∧ ¬ (∀ e, believed e → manifest e) := by
  have prior := Aquinas.BetrothalMutualConsentAndTheEducationOfTheChild.an_event_proposed_as_an_object_of_faith_need_not_have_the_publicity_required_of_a_sign_confirming_faith believed confirms manifest embodiment sign confession publicSign office
  exact ⟨wisdom _ healing,prior.2⟩

/-- III.31.1, arg. 3. The objection reads participation in Adam in Romans 5 as extensionally identical with bodily descent. Given that rule and Christ’s innocence, a denial of bodily descent follows. The reply contests the identification. -/
theorem taking_every_material_descendant_to_share_in_adams_fault_would_exclude_every_material_link_to_the_sinless_christ
    {P : Type}
    (descended contracts : P → Prop)
    (christ : P)
    (innocent : ¬ contracts christ)
    (inherited : ∀ p, descended p → contracts p) :
    ¬ descended christ := fun d => innocent (inherited _ d)

/-- III.31.1, ad 3. The text distinguishes bodily substance from seminal origin and attaches the inheritance of fault to the latter. Christ’s bodily derivation and his extraordinary conception can therefore be affirmed together without transferring the ancestor’s fault. -/
theorem a_common_bodily_lineage_does_not_in_aquinass_account_transmit_fault_apart_from_the_further_manner_of_origin
    {P : Type}
    (material seminal inherits : P → Prop)
    (christ : P)
    (lineage : material christ)
    (exception : ¬ seminal christ)
    (transmission : ∀ p, inherits p → seminal p) :
    (material christ ∧ ¬ inherits christ) ∧ ¬ (∀ p, material p → inherits p) := by
  have pure : ¬ inherits christ := fun guilt => exception (transmission _ guilt)
  exact ⟨⟨lineage,pure⟩,fun all => pure (all _ lineage)⟩

/-- III.31.1, s. c.. Hebrews 2 names the seed of Abraham as assumed. Since the line of Abraham is itself traced to Adam, transitivity carries the material descent through Abraham to Adam. -/
theorem the_descent_named_in_hebrews_extends_from_abraham_to_adam_by_transitivity_of_lineage
    {P : Type}
    (descends : P → P → Prop)
    (christ abraham adam : P)
    (hebrews : descends christ abraham)
    (patriarch : descends abraham adam)
    (trans : ∀ x y z, descends x y → descends y z → descends x z) :
    descends christ adam := trans _ _ _ hebrews patriarch

/-- III.31.2, arg. 1. Faustus notes Matthew’s written succession through Joseph and the exclusion of generation by Joseph. The denial of all Davidic origin would follow if the written line represented the only possible vehicle of descent. -/
theorem faustuss_objection_turns_a_genealogy_ending_with_joseph_into_an_exclusive_condition_for_davidic_origin
    {P : Type}
    (davidic generatedByJoseph : P → Prop)
    (christ : P)
    (virginal : ¬ generatedByJoseph christ)
    (exclusive : ∀ p, davidic p → generatedByJoseph p) :
    ¬ davidic christ := fun line => virginal (exclusive _ line)

/-- III.31.2, ad 1. Aquinas quotes Augustine, Against Faustus XXIII. The earlier article distinguished Matthew’s line to Joseph from descent actually transmitted through Mary. Lombard III.4 c.3 likewise distinguishes Davidic matter from generation by a man. The two results preserve the written line, the child’s descent, and virgin conception. -/
theorem augustines_answer_to_faustus_allows_matthews_marital_genealogy_and_davidic_flesh_received_through_mary
    {P : Type}
    (davidic listed fromMale : P → Prop)
    (mother : P → P → Prop)
    (mary joseph christ : P)
    (spouses : davidic mary ∧ davidic joseph)
    (register : listed joseph)
    (birth : mother mary christ)
    (descent : ∀ p c, davidic p → mother p c → davidic c)
    (virginal : ¬ fromMale christ) :
    (listed joseph ∧ davidic christ) ∧ ¬ (∀ p, davidic p → fromMale p) := by
  have written := Aquinas.JosephsPaternityTheDavidicLineAndVirginConception.a_davidic_mother_can_transmit_descent_to_her_child_without_a_second_descent_through_joseph davidic listed mother mary joseph christ spouses register birth descent
  have earlier := Lombard.davidic_material_descent_is_compatible_with_absence_of_a_human_father_at_conception mary christ davidic fromMale (fun c p => mother p c) spouses.1 birth (fun c p m d => descent p c d m) virginal
  exact ⟨⟨written.1.1,written.2⟩,earlier.2⟩

/-- III.31.2, arg. 2. The objection relates Elizabeth to Aaron, Mary to Elizabeth, and David to Judah. The decisive step excludes any family connection to both orders, although a marriage between families can allow it. -/
theorem the_kinship_of_mary_and_elizabeth_would_exclude_davidic_descent_only_given_an_exclusivity_of_families
    {P : Type}
    (relatedToAaron davidic : P → Prop)
    (mary : P)
    (kinship : relatedToAaron mary)
    (exclusivity : ∀ p, relatedToAaron p → ¬ davidic p) :
    ¬ davidic mary := exclusivity _ kinship

/-- III.31.2, ad 2. The reply offers alternative family reconstructions. A person with parents linked to different lines is sufficient to make both kinds of relationship possible. The conclusion establishes consistency rather than selecting a uniquely attested family tree. -/
theorem intermarriage_makes_connection_to_the_priestly_line_compatible_with_descent_from_the_royal_line
    {P : Type}
    (parent : P → P → Prop)
    (royal priestly relatedRoyal relatedPriestly : P → Prop)
    (person father mother : P)
    (family : parent father person ∧ parent mother person)
    (lines : royal father ∧ priestly mother)
    (kings : ∀ p c, royal p → parent p c → relatedRoyal c)
    (priests : ∀ p c, priestly p → parent p c → relatedPriestly c) :
    (relatedRoyal person ∧ relatedPriestly person) ∧ ¬ (∀ p, relatedPriestly p → ¬ relatedRoyal p) := by
  have r := kings _ _ lines.1 family.1
  have p := priests _ _ lines.2 family.2
  exact ⟨⟨r,p⟩,fun all => all _ p r⟩

/-- III.31.2, arg. 3. The objector sets the exclusion of Jechoniah’s descendants from the throne beside Isaiah’s promise of David’s throne to Christ. A contradiction depends on univocal use of throne and on reading Jeremiah’s exclusion as unrestricted. -/
theorem the_jechoniah_objection_requires_christ_to_occupy_the_same_kind_of_throne_that_jeremiah_excludes
    {P : Type}
    (descendant takesThrone : P → Prop)
    (christ : P)
    (isaiah : takesThrone christ)
    (jeremiah : ∀ p, descendant p → ¬ takesThrone p) :
    ¬ descendant christ := fun heir => jeremiah _ heir isaiah

/-- III.31.2, ad 3. Ambrose construes Jeremiah’s barrenness as excluding temporal kingship. Christ’s statement that his kingdom is not of this world leaves that exclusion intact while permitting both descent and the kingship at issue in Isaiah. -/
theorem the_absence_of_a_temporal_successor_to_jechoniah_need_not_exclude_descendants_or_the_kingship_professed_in_john
    {P : Type}
    (descendant worldlyKing reigns : P → Prop)
    (christ : P)
    (lineage : descendant christ)
    (jeremiah : ∀ p, descendant p → ¬ worldlyKing p)
    (promise : reigns christ) :
    (descendant christ ∧ reigns christ ∧ ¬ worldlyKing christ) ∧ ¬ (∀ p, reigns p → worldlyKing p) := by
  have temporal := jeremiah _ lineage
  exact ⟨⟨lineage,promise,temporal⟩,fun all => temporal (all _ promise)⟩

/-- III.31.2, s. c.. Romans 1:3 refers the Davidic statement to Christ according to the flesh. Reading the clause according to its named subject matter supports bodily descent without any determination of the divine origin. -/
theorem the_pauline_qualification_according_to_the_flesh_assigns_davidic_descent_to_the_human_origin
    {P : Type}
    (namedOfDavidsSeed bodilyDescent : P → Prop)
    (christ : P)
    (romans : namedOfDavidsSeed christ)
    (flesh : ∀ p, namedOfDavidsSeed p → bodilyDescent p) :
    bodilyDescent christ := flesh _ romans

end Aquinas.AdamTheDavidicPromiseAndTheTwoKindsOfDescent
