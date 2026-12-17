import Scholasticism.Aquinas.TertiaBaptismalReception
import Scholasticism.Aquinas.TheActOfTheMinisterAndTheCareOfTheSponsor

namespace Aquinas.TheObligationToSeekBaptismAndTheAbsenceOfItsOutwardAct

/-- III.68.1, arg. 1. The objection relies on continuity of the way to salvation and on people saved before Christian baptism. Its conclusion requires carrying the conditions on the earlier visible signs across the historical change. -/
theorem the_possibility_of_salvation_before_the_coming_of_christ_implies_no_later_baptismal_obligation_only_if_the_same_visible_sign_is_required_in_both_periods
    {T : Type}
    (earlier later : T)
    (baptismRequired : T → Prop)
    (former : ¬ baptismRequired earlier)
    (invariance : baptismRequired later → baptismRequired earlier) :
    ¬ baptismRequired later := fun h => former (invariance h)

/-- III.68.1, ad 1. Aquinas interprets Acts 4 and Ephesians 3 through incorporation into Christ by faith. Romans 4 calls circumcision a seal for the earlier faith. A constant need for faith need not imply persistence of the same visible institution. His comparison with past and present tenses explains that distinction. -/
theorem the_requirement_of_faith_can_persist_while_the_visible_sign_of_future_or_present_fulfillment_changes
    {T : Type}
    (earlier later : T)
    (requiresFaith requiresBaptism : T → Prop)
    (continuity : requiresFaith earlier ∧ requiresFaith later)
    (signs : ¬ requiresBaptism earlier ∧ requiresBaptism later) :
    (requiresFaith earlier ∧ requiresFaith later) ∧ ¬ (∀ t, requiresFaith t → requiresBaptism t) ∧ earlier ≠ later := ⟨continuity,fun all => signs.1 (all _ continuity.1),fun eqn => signs.1 (eqn ▸ signs.2)⟩

/-- III.68.1, arg. 2. The objection assumes that if a parent has no inherited guilt personally then nothing associated with the inherited condition can pass to a child. It transfers the state of the renewed parent across the relation of natural descent. -/
theorem the_inference_from_the_parents_remission_to_the_childs_exemption_requires_renewal_in_the_same_respect_as_generation
    {P : Type}
    (parent child : P)
    (remitted owesRemedy : P → Prop)
    (descends : P → P → Prop)
    (baptizedParent : remitted parent)
    (generation : descends child parent)
    (transfer : ∀ p c, remitted p → descends c p → ¬ owesRemedy c) :
    ¬ owesRemedy child := transfer _ _ baptizedParent generation

/-- III.68.1, ad 2. Aquinas invokes Romans 8 and Augustine against Julian. He distinguishes the spiritual renewal of the parent from natural descent. The earlier result about the baptismal effect therefore applies to the objection about the children of baptized parents. -/
theorem the_parents_renewal_in_spirit_and_generation_according_to_flesh_distinguish_remission_from_the_end_of_transmission
    {P : Type}
    (parent : P)
    (freed transmits : P → Prop)
    (remission : freed parent)
    (generation : transmits parent) :
    ¬ (∀ p, freed p → ¬ transmits p) := Aquinas.OneWashingItsModesAndItsNonrepetition.the_person_freed_from_inherited_guilt_can_still_transmit_the_inherited_condition_to_a_child parent freed transmits remission generation

/-- III.68.1, arg. 3. Aquinas’s objector invokes exceptional sanctification in the womb. The inference to release from baptism depends on treating this prior gift as supplying everything for which the rite is received. -/
theorem prior_sanctification_could_obviate_baptism_only_if_cleansing_from_guilt_exhausted_its_effects
    {P : Type}
    (prophet : P)
    (alreadySanctified baptismOwed : P → Prop)
    (gift : alreadySanctified prophet)
    (exhaustive : ∀ p, alreadySanctified p → ¬ baptismOwed p) :
    ¬ baptismOwed prophet := exhaustive _ gift

/-- III.68.1, ad 3. The Master IV.6 distinguishes prenatal sanctification from reception of the outward rite. Aquinas adds the character by which the recipient is conformed to Christ’s members. In a case with sanctification before birth the character restricted to baptism cannot be inferred from sanctification alone. -/
theorem prematurely_identifying_inward_sanctification_with_the_baptismal_mark_would_erase_the_distinction_in_the_case_of_the_prophet
    {P : Type}
    (prophet : P)
    (born baptized sanctified marked : P → Prop)
    (unborn : ¬ born prophet)
    (grace : sanctified prophet)
    (priorBirth : ∀ p, baptized p → born p)
    (markRule : ∀ p, marked p → baptized p) :
    (sanctified prophet ∧ ¬ marked prophet) ∧ ¬ (∀ p, sanctified p → marked p) := by
  have prior := Lombard.exceptional_prenatal_sanctification_does_not_establish_prenatal_baptism prophet born baptized sanctified unborn grace priorBirth
  have noMark : ¬ marked prophet := fun h => prior.2 (markRule _ h)
  exact ⟨⟨prior.1,noMark⟩,fun all => noMark (all _ prior.1)⟩

/-- III.68.1, s. c.. John 3 and the beginning of Gennadius’s chapter 74 here supply a necessity premise. Together with the principle that what is necessary for union with Christ must be sought, the determination derives a duty. Its scope is not yet the assertion that actual washing occurs in every case. -/
theorem the_claim_about_the_way_of_salvation_has_to_be_read_with_the_following_articles_distinction_between_act_and_desire
    {P : Type}
    (person : P)
    (needsUnion appointed owesBaptism : P → Prop)
    (salvation : needsUnion person)
    (sacrament : appointed person)
    (duty : ∀ p, needsUnion p → appointed p → owesBaptism p) :
    owesBaptism person := Aquinas.Tertia.the_need_for_incorporation_and_the_institution_of_baptism_ground_an_obligation P person needsUnion appointed owesBaptism salvation sacrament duty

/-- III.68.2, arg. 1. The objection reads John 3 as mentioning only bodily reception. Its inference requires a third step besides the need for rebirth and the necessity of entry into the kingdom, namely the identification of every relevant rebirth with actual washing. -/
theorem the_exclusion_from_the_kingdom_yields_an_absolute_requirement_of_visible_washing_if_new_birth_has_only_that_sense
    {P : Type}
    (saved enters reborn washed : P → Prop)
    (salvation : ∀ p, saved p → enters p)
    (john : ∀ p, enters p → reborn p)
    (physicalOnly : ∀ p, reborn p → washed p) :
    ∀ p, saved p → washed p := fun p h => physicalOnly p (john p (salvation p h))

/-- III.68.2, ad 1. Aquinas combines the comparison of 1 Samuel 16 between the human and divine regard with Romans 2 on inward circumcision. Under the article’s premise concerning desire informed by charity, a person can already be inwardly united while the washing has not occurred. -/
theorem the_circumcision_of_the_heart_in_romans_two_supports_distinguishing_inward_union_from_actual_washing
    {P : Type}
    (catechumen : P)
    (hasWashing desiresInCharity united : P → Prop)
    (absence : ¬ hasWashing catechumen)
    (desire : desiresInCharity catechumen)
    (inwardUnion : ∀ p, desiresInCharity p → united p) :
    united catechumen ∧ ¬ hasWashing catechumen := Aquinas.Tertia.want_of_the_rite_is_compatible_with_a_desire_that_unites_to_christ P catechumen hasWashing desiresInCharity united absence desire inwardUnion

/-- III.68.2, arg. 2. Gennadius’s chapter 74 speaks of a catechumen dying with good works and makes an exception for martyrdom. The objection treats the denied attainment as exclusion from all eventual salvation. The interpretation of the denial is part of the inference. -/
theorem the_exception_for_martyrdom_in_gennadius_would_exclude_other_catechumens_if_failure_to_enter_immediately_meant_final_loss
    {P : Type}
    (catechumen : P)
    (immediate eventual : P → Prop)
    (authority : ¬ immediate catechumen)
    (noDelay : ∀ p, eventual p → immediate p) :
    ¬ eventual catechumen := fun h => authority (noDelay _ h)

/-- III.68.2, ad 2. The reply interprets the catechumen’s case with 1 Corinthians 3. The desired sacrament need not have brought the full release from penalty that Aquinas ascribes to water baptism and martyrdom. The inference distinguishes final salvation from immediate entrance. -/
theorem eventual_salvation_with_a_remaining_debt_is_distinct_from_immediate_entrance_after_full_release
    {P : Type}
    (catechumen : P)
    (finallySaved hasRemainingDebt immediateEntry : P → Prop)
    (conversion : finallySaved catechumen)
    (debt : hasRemainingDebt catechumen)
    (purity : ∀ p, immediateEntry p → ¬ hasRemainingDebt p) :
    finallySaved catechumen ∧ ¬ immediateEntry catechumen := ⟨conversion,fun h => purity _ h debt⟩

/-- III.68.2, arg. 3. The objection appeals to Metaphysics V on that without which an end is impossible. Its inference to bodily reception uses the additional identification of what is necessary as the actual outward act in every case. -/
theorem aristotles_definition_of_the_necessary_yields_actual_washing_only_after_the_necessary_item_has_been_identified
    {P : Type}
    (saved hasNecessaryCondition actuallyWashed : P → Prop)
    (definitionGiven : ∀ p, saved p → hasNecessaryCondition p)
    (identification : ∀ p, hasNecessaryCondition p → actuallyWashed p) :
    ∀ p, saved p → actuallyWashed p := fun p h => identification p (definitionGiven p h)

/-- III.68.2, ad 3. Aquinas qualifies the necessary means as present at least in the will in the exceptional case. The denied actual washing and the necessary disjunction then yield the inward condition, without weakening the disjunction itself. -/
theorem necessity_of_baptism_in_act_or_in_desire_leaves_open_which_disjunct_is_present
    {P : Type}
    (catechumen : P)
    (saved washed desires : P → Prop)
    (means : ∀ p, saved p → washed p ∨ desires p)
    (caseGiven : saved catechumen ∧ ¬ washed catechumen) :
    desires catechumen ∧ ¬ (∀ p, saved p → washed p) := ⟨(means _ caseGiven.1).elim (fun h => (caseGiven.2 h).elim) id,fun all => caseGiven.2 (all _ caseGiven.1)⟩

/-- III.68.2, s. c.. Aquinas quotes Augustine on Leviticus. The same contrast occurs in Lombard IV.5 c.3 in the comparison of Moses’s visible work with God’s inward work. This proves the visible-without-fruit half of the testimony; the inward-without-visible half is instantiated separately from Ambrose in the determination. -/
theorem augustines_distinction_on_leviticus_allows_the_outward_consecration_without_its_saving_fruit_when_the_inward_gift_is_absent
    {R A : Type}
    (god moses : A)
    (rite : R)
    (outward inward : A → R → Prop)
    (fruit : R → Prop)
    (minister : outward moses rite)
    (benefit : ∀ r, fruit r → inward god r)
    (noInward : ¬ inward god rite) :
    outward moses rite ∧ ¬ fruit rite ∧ ¬ (∀ r, outward moses r → fruit r) := Lombard.the_visible_sanctification_attributed_to_moses_yields_no_spiritual_fruit_without_the_inward_gift god moses rite outward inward fruit minister benefit noInward

/-- III.68.2, co.. Aquinas quotes Ambrose’s funeral oration that Valentinian did not lose the grace for which he had asked. Lombard IV.4 c.4 sets this witness beside Augustine’s correction concerning the thief. This proof uses the independent witness with the premise that the candidate was prevented from reception; it does not assume that the thief lacked baptism. -/
theorem ambroses_witness_to_valentinian_supplies_the_inward_gift_without_water_independently_of_the_thiefs_baptismal_history
    {P : Type}
    (valentinian : P)
    (desired prevented receivedGrace baptized : P → Prop)
    (intention : desired valentinian)
    (unfulfilled : prevented valentinian)
    (testimony : ∀ p, desired p → prevented p → receivedGrace p)
    (absence : ∀ p, prevented p → ¬ baptized p) :
    ∃ p, receivedGrace p ∧ ¬ baptized p := Lombard.uncertainty_about_the_thiefs_baptism_does_not_remove_the_independent_case_of_valentinian valentinian desired prevented receivedGrace baptized intention unfulfilled testimony absence

end Aquinas.TheObligationToSeekBaptismAndTheAbsenceOfItsOutwardAct
