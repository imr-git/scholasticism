import Scholasticism.Lombard.BaptismalMinistryAndConfirmationArguments
import Scholasticism.Aquinas.TertiaMotherAndAnnunciation

namespace Aquinas.TheTimeAndSubjectOfTheVirginsSanctification

/-- III.27.1, arg. 1. The objection reads natural first in 1 Corinthians 15 and birth from God in John 1 as an order between delivery and sanctification. The identification of the first term is its additional premise. -/
theorem identifying_natural_birth_with_delivery_would_postpone_spiritual_birth_under_the_pauline_order
    {S : Type}
    (prenatal : S)
    (sanctified spirituallyBorn naturallyBorn : S → Prop)
    (stage : ¬ naturallyBorn prenatal)
    (john : ∀ t, sanctified t → spirituallyBorn t)
    (reading : ∀ t, spirituallyBorn t → naturallyBorn t) :
    ¬ sanctified prenatal := fun h => stage (reading prenatal (john prenatal h))

/-- III.27.1, ad 1. Aquinas counts conception in the flesh as the natural beginning. The objection counts delivery as the beginning. The offered chronology satisfies the priority of nature with sanctification before delivery. -/
theorem the_natural_can_precede_sanctifying_grace_even_when_that_grace_precedes_delivery
    {T : Type}
    (conception grace birth : T)
    (before : T → T → Prop)
    (nature : before conception grace)
    (womb : before grace birth)
    (order : ∀ a b, before a b → ¬ before b a) :
    (before conception grace ∧ before grace birth) ∧ ¬ before birth grace := ⟨⟨nature,womb⟩,order grace birth womb⟩

/-- III.27.1, arg. 2. Augustine’s letter to Dardanus is taken to connect sanctification with rebirth. Prior bodily birth is then made a condition of any such rebirth. -/
theorem the_argument_from_rebirth_depends_on_taking_prior_delivery_as_necessary_for_every_mode_of_sanctification
    {P : Type}
    (mary : P)
    (sanctified reborn born : P → Prop)
    (stage : ¬ born mary)
    (augustine : ∀ p, sanctified p → reborn p)
    (ordinary : ∀ p, reborn p → born p) :
    ¬ sanctified mary := fun h => stage (ordinary mary (augustine mary h))

/-- III.27.1, ad 2. The Master and Aquinas both distinguish baptismal administration from a prenatal gift of grace. Aquinas applies this distinction to the ordinary rule in Augustine’s letter. -/
theorem grace_outside_the_ordinary_sacramental_order_is_compatible_with_prior_birth_as_a_condition_of_baptism
    {P : Type}
    (recipient : P)
    (born baptized sanctified : P → Prop)
    (unborn : ¬ born recipient)
    (gift : sanctified recipient)
    (order : ∀ p, baptized p → born p) :
    (sanctified recipient ∧ ¬ baptized recipient) ∧ ¬ (∀ p, sanctified p → baptized p) := by
  have distinction := Lombard.exceptional_prenatal_sanctification_does_not_establish_prenatal_baptism recipient born baptized sanctified unborn gift order
  exact ⟨distinction,fun all => distinction.2 (all recipient distinction.1)⟩

/-- III.27.1, arg. 3. Hebrews locates access in Christ’s blood. The objection argues by supposing Mary’s prior death and treating a personal stain as the sole obstacle to entry. -/
theorem a_closed_gate_opposes_prenatal_cleansing_only_if_removing_personal_stain_already_opens_it
    {P : Type}
    (mary : P)
    (holy clean couldEnterIfDead : P → Prop)
    (hebrews : ¬ couldEnterIfDead mary)
    (cleansing : ∀ p, holy p → clean p)
    (soleObstacle : ∀ p, clean p → couldEnterIfDead p) :
    ¬ holy mary := fun h => hebrews (soleObstacle mary (cleansing mary h))

/-- III.27.1, ad 3. The patriarchs supply the comparison. A personally cleansed person before the sacrifice can still await the entry contingent on that sacrifice. -/
theorem a_remitted_personal_stain_and_an_awaited_opening_for_the_whole_nature_have_different_conditions
    {P : Type}
    (mary patriarch : P)
    (cleansed beforeSacrifice canEnter : P → Prop)
    (remission : cleansed mary ∧ cleansed patriarch)
    (waiting : beforeSacrifice mary ∧ beforeSacrifice patriarch)
    (gate : ∀ p, beforeSacrifice p → ¬ canEnter p) :
    (cleansed mary ∧ ¬ canEnter mary) ∧ (cleansed patriarch ∧ ¬ canEnter patriarch) ∧ ¬ (∀ p, cleansed p → canEnter p) := ⟨⟨remission.1,gate mary waiting.1⟩,⟨remission.2,gate patriarch waiting.2⟩,fun all => gate mary waiting.1 (all mary remission.1)⟩

/-- III.27.1, arg. 4. The objection treats transmission of nature as ongoing for as long as the child remains in the womb. This supplies the point of comparison with an ongoing personal act. -/
theorem the_analogy_with_an_ongoing_actual_sin_requires_the_origin_to_continue_for_the_whole_time_in_the_womb
    {T : Type}
    (prenatal : T)
    (inWomb receivingNature canCleanse : T → Prop)
    (present : inWomb prenatal)
    (duration : ∀ t, inWomb t → receivingNature t)
    (analogy : ∀ t, receivingNature t → ¬ canCleanse t) :
    ¬ canCleanse prenatal := analogy prenatal (duration prenatal present)

/-- III.27.1, ad 4. Within Aquinas’s account, at animation the subject has received the nature whose perfections develop later. The continued prenatal presence therefore cannot suffice to make transmission of nature still ongoing. -/
theorem continued_growth_after_animation_does_not_prolong_the_initial_reception_of_nature_on_the_medieval_account
    {T : Type}
    (later : T)
    (inWomb hasNature receivingNature : T → Prop)
    (stage : inWomb later ∧ hasNature later)
    (completion : ∀ t, hasNature t → ¬ receivingNature t) :
    (inWomb later ∧ ¬ receivingNature later) ∧ ¬ (∀ t, inWomb t → receivingNature t) := by
  have h := completion later stage.2
  exact ⟨⟨stage.1,h⟩,fun all => h (all later stage.1)⟩

/-- III.27.1, s. c.. The feast honors Mary at her nativity. The liturgical premise concerns holiness at the stage honored; the antecedent sanctification inference also requires a premise concerning the source of that holiness. -/
theorem the_nativity_feast_supports_holiness_at_birth_given_the_liturgical_rule_and_the_stage_at_which_its_subject_is_celebrated
    {P : Type}
    (mary : P)
    (natalFeast holyAtBirth hallowedInWomb : P → Prop)
    (celebration : natalFeast mary)
    (worship : ∀ p, natalFeast p → holyAtBirth p)
    (source : ∀ p, holyAtBirth p → hallowedInWomb p) :
    holyAtBirth mary ∧ hallowedInWomb mary := ⟨worship mary celebration,source mary (worship mary celebration)⟩

/-- III.27.2, arg. 1. The objection takes Jeremiah’s foreknowledge and Ambrose’s statement about John as examples of personal sanctification before animation, then argues from Mary’s greater privilege. -/
theorem the_priority_of_marys_privilege_would_extend_to_preanimation_grace_if_the_prophetic_examples_established_it
    {P : Type}
    (mary prophet : P)
    (standsAbove : P → P → Prop)
    (beforeAnimation : P → Prop)
    (comparison : standsAbove mary prophet)
    (reading : beforeAnimation prophet)
    (privileges : ∀ p q, standsAbove p q → beforeAnimation q → beforeAnimation p) :
    beforeAnimation mary := privileges mary prophet comparison reading

/-- III.27.2, ad 1. The two verbs of Jeremiah have different temporal clauses. The proof exhibits an order satisfying both clauses while sanctification remains later than formation. -/
theorem jeremiahs_predestination_precedes_formation_while_the_sanctification_promised_to_him_precedes_birth
    {T : Type}
    (foreknowledge formation grace birth : T)
    (before : T → T → Prop)
    (jeremiah : before foreknowledge formation ∧ before grace birth)
    (orderInCase : before formation grace)
    (asymmetric : ∀ a b, before a b → ¬ before b a) :
    (before foreknowledge formation ∧ before grace birth) ∧ ¬ before grace formation := ⟨jeremiah,asymmetric formation grace orderInCase⟩

/-- III.27.2, arg. 2. The objection argues from the greatest purity beneath God by supposing a superior admissible case under the alternative of an acquired stain. The ensuing comparison depends on which cases are admissible. -/
theorem the_anselmian_maximum_of_purity_supports_the_objection_only_if_never_contracting_the_stain_is_an_admissible_greater_purity
    {C : Type}
    (mary : C)
    (contracts admissible : C → Prop)
    (purer : C → C → Prop)
    (maximum : ∀ c, admissible c → ¬ purer c mary)
    (alternative : contracts mary → ∃ c, admissible c ∧ purer c mary) :
    ¬ contracts mary := by
  intro h
  obtain ⟨c,a,p⟩ := alternative h
  exact maximum c a p

/-- III.27.2, ad 2. On Aquinas’s historical premise here, denying any contraction would remove the need for Christ’s saving work in her. Christ is the Savior; he and Mary can both be holy at birth while differing over prior contraction. -/
theorem aquinas_requires_a_redeemed_marys_prior_contraction_while_allowing_her_to_be_clean_at_birth
    {P : Type}
    (mary christ : P)
    (redeemed onceContracted cleanAtBirth : P → Prop)
    (salvation : redeemed mary)
    (premise : ∀ p, redeemed p → onceContracted p)
    (purification : cleanAtBirth mary)
    (savior : ¬ onceContracted christ ∧ cleanAtBirth christ) :
    (onceContracted mary ∧ cleanAtBirth mary) ∧ (¬ onceContracted christ ∧ cleanAtBirth christ) ∧ ¬ (∀ p, cleanAtBirth p → ¬ onceContracted p) := by
  have h := premise mary salvation
  exact ⟨⟨h,purification⟩,savior,fun all => all mary purification h⟩

/-- III.27.2, arg. 3. The objector invokes the existence of the feast in certain churches. A further premise makes a date assigned to that celebration the date the benefit itself was bestowed. -/
theorem the_conception_feast_would_establish_holiness_at_conception_if_its_date_were_identical_with_the_event_of_sanctification
    {D : Type}
    (conception : D)
    (observed sanctifiedThen beforeAnimation : D → Prop)
    (localFeast : observed conception)
    (dateRule : ∀ d, observed d → sanctifiedThen d)
    (chronology : beforeAnimation conception) :
    ∃ d, beforeAnimation d ∧ sanctifiedThen d := ⟨conception,chronology,dateRule conception localFeast⟩

/-- III.27.2, ad 3. Aquinas describes a local feast tolerated by Rome and an unknown time of sanctification. Two assignments of the gift can share the same commemoration date and differ about the date of the gift. -/
theorem a_calendar_date_chosen_for_an_undated_sanctification_does_not_locate_the_gift_on_that_date
    {C D : Type}
    (first other : C)
    (festival : D)
    (commemorates grant : C → D)
    (observance : commemorates first = festival ∧ commemorates other = festival)
    (alternatives : grant first = festival ∧ grant other ≠ festival) :
    commemorates first = commemorates other ∧ grant first ≠ grant other ∧ ¬ (∀ c, grant c = commemorates c) := ⟨observance.1.trans observance.2.symm,fun e => alternatives.2 (e ▸ alternatives.1),fun all => alternatives.2 ((all other).trans observance.2)⟩

/-- III.27.2, arg. 4. Romans 11 is taken to transmit the holiness of the root to its branches. The objection identifies parent and offspring under natural generation as such a pair. -/
theorem the_olive_tree_argument_transmits_parental_sanctity_only_if_the_figurative_rule_applies_to_bodily_generation
    {P : Type}
    (parent child : P)
    (rootOf : P → P → Prop)
    (holy : P → Prop)
    (descent : rootOf parent child)
    (sanctity : holy parent)
    (romans : ∀ p q, rootOf p q → holy p → holy q) :
    holy child := romans parent child descent sanctity

/-- III.27.2, ad 4. Aquinas distinguishes the personal cleansing of the mind from the restoration of nature at the resurrection. In his account inherited fault in this child can coexist with her parents’ personal cleansing. -/
theorem the_personal_reception_of_grace_by_parents_does_not_transfer_all_the_effects_of_the_future_resurrection_to_their_children
    {P : Type}
    (parent child : P)
    (parentOf : P → P → Prop)
    (personallyClean inheritsStain : P → Prop)
    (family : parentOf parent child)
    (grace : personallyClean parent)
    (mode : inheritsStain child) :
    (personallyClean parent ∧ inheritsStain child) ∧ ¬ (∀ p q, parentOf p q → personallyClean p → ¬ inheritsStain q) := ⟨⟨grace,mode⟩,fun all => all parent child family grace mode⟩

/-- III.27.2, s. c.. Exodus places completion before the glory fills the tabernacle. The figural interpretation transfers the order to Mary’s body and soul and sanctification. The identification of the figure is expressly assumed. -/
theorem the_completed_tabernacle_precedes_the_glory_on_the_typological_reading_of_exodus
    {T : Type}
    (completion glory bodyAndSoul grace : T)
    (figure : T → T)
    (before : T → T → Prop)
    (exodus : before completion glory)
    (application : figure completion = bodyAndSoul ∧ figure glory = grace)
    (order : ∀ a b, before a b → before (figure a) (figure b)) :
    before bodyAndSoul grace := by
  simpa only [application.1,application.2] using order completion glory exodus

end Aquinas.TheTimeAndSubjectOfTheVirginsSanctification
