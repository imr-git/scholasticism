import Scholasticism.Aquinas.ThePreceptItsOccasionsAndTheWholenessOfTheGift

namespace Aquinas.TheInstitutorAtTheSupperAndTheTwoOccasionsOfJudassBread

/-- III.81.1, arg. 1. The objection neither reports a denial nor shows the reading impossible. It requires an explicit scriptural report as a condition of assertion. -/
theorem the_argument_from_gospel_silence_requires_an_express_report_as_the_only_warrant_for_asserting_a_deed
    {A : Type}
    (deed : A)
    (expresslyReported assertible : A → Prop)
    (silence : ¬ expresslyReported deed)
    (restriction : ∀ a, assertible a → expresslyReported a) :
    ¬ assertible deed := fun h => silence (restriction _ h)

/-- III.81.1, ad 1. The narrative says Christ took, while the instruction says take and eat or drink. Aquinas infers more than taking in the hands from the correspondence of these two modes. -/
theorem the_reading_of_took_as_including_eating_depends_on_the_shared_mode_of_the_institutors_act_and_his_instruction
    {A M : Type}
    (institutor disciples : A)
    (eating : M)
    (mode : A → M)
    (instruction : mode disciples = eating)
    (parity : mode institutor = mode disciples) :
    mode institutor = eating := parity.trans instruction

/-- III.81.1, arg. 2. The objection applies the physical account of place to the whole Christ present under the species. Its conclusion depends on identifying inward sacramental reception with local containment according to his own dimensions. -/
theorem an_impossibility_of_local_self_containment_excludes_christ_receiving_his_body_only_if_every_mode_of_reception_implies_that_containment
    {P : Type}
    (christ : P)
    (receivesItself locatedInItself : P → Prop)
    (locality : ∀ p, receivesItself p → locatedInItself p)
    (physics : ¬ locatedInItself christ) :
    ¬ receivesItself christ := fun h => physics (locality _ h)

/-- III.81.1, ad 2. Aquinas distinguishes local reference by the dimensions of the species from local circumscription of the body in its own form. This yields a counterexample to the objection’s bridge. -/
theorem the_place_of_species_held_in_christs_hand_can_determine_a_sacramental_presence_without_his_own_dimensions_being_inside_that_hand
    {L : Type}
    (hand : L)
    (containsSpecies sacramentalPresence properContainment : L → Prop)
    (held : containsSpecies hand)
    (rule : ∀ l, containsSpecies l → sacramentalPresence l)
    (limit : ¬ properContainment hand) :
    (sacramentalPresence hand ∧ ¬ properContainment hand) ∧ ¬ (∀ l, sacramentalPresence l → properContainment l) := by
  have present := rule _ held
  exact ⟨⟨present,limit⟩,fun h => limit (h _ present)⟩

/-- III.81.1, arg. 3. The objection moves from Christ’s absence of a gain to absence of all spiritual reception and rejects merely imperfect sacramental reception. The intervening sufficiency claim needs examination. -/
theorem excluding_growth_in_grace_would_exclude_every_complete_reception_only_if_growth_were_the_only_spiritual_fruit
    {P : Type}
    (christ : P)
    (gains spiritual perfectUse : P → Prop)
    (fullness : ¬ gains christ)
    (exhaustion : ∀ p, spiritual p → gains p)
    (completeness : ∀ p, perfectUse p → spiritual p) :
    ¬ perfectUse christ := fun h => fullness (exhaustion _ (completeness _ h))

/-- III.81.1, ad 3. The desire of Luke 22 is read in relation to the new institution. Actual delight and an increase of habitual grace are distinct, and the delight can accompany his outward reception. -/
theorem actual_delight_at_the_institution_supplies_a_spiritual_effect_compatible_with_no_increase_in_christs_habitual_grace
    {P : Type}
    (christ : P)
    (receives delights grows spiritual : P → Prop)
    (meal : receives christ)
    (joy : delights christ)
    (fullness : ¬ grows christ)
    (fruition : ∀ p, delights p → spiritual p) :
    (receives christ ∧ spiritual christ) ∧ ¬ (∀ p, spiritual p → grows p) := by
  have actual := fruition _ joy
  exact ⟨⟨meal,actual⟩,fun h => fullness (h _ actual)⟩

/-- III.81.1, s. c.. The letter to Hedybia predicates eating and being eaten of Christ. A rule demanding distinct persons to fulfill those roles is contradicted by the testimony. -/
theorem jeromes_description_of_the_same_person_as_guest_and_food_allows_the_two_roles_at_one_supper
    {P : Type}
    (christ : P)
    (guest food : P → Prop)
    (testimony : guest christ ∧ food christ) :
    (∃ p, guest p ∧ food p) ∧ ¬ (∀ p, guest p → ¬ food p) := ⟨⟨christ,testimony⟩,fun h => h _ testimony.1 testimony.2⟩

/-- III.81.1, co.. The Acts premise and the precedent of Christ’s baptism support his observing his own institution. To conclude he received before the disciples needs the additional priority of the exemplary act. -/
theorem the_example_of_doing_before_teaching_applies_to_christs_instituting_a_rite_that_he_enjoins_upon_others
    {P A : Type}
    (christ : P)
    (meal : A)
    (enjoins exemplifies practices : P → A → Prop)
    (earlierThanDisciples : A → Prop)
    (institution : enjoins christ meal)
    (pattern : ∀ a, enjoins christ a → exemplifies christ a)
    (act : ∀ p a, exemplifies p a → practices p a)
    (priority : ∀ a, exemplifies christ a → earlierThanDisciples a) :
    practices christ meal ∧ earlierThanDisciples meal := ⟨Aquinas.Tertia.christs_prior_example_extends_the_rule_of_doing_before_teaching_to_his_own_reception P A christ meal enjoins exemplifies practices institution pattern act,priority _ (pattern _ institution)⟩

/-- III.81.2, arg. 1. The objection contraposes the universal reading of the promise of drinking together in Matthew 26. The reply challenges that reading of its addressees. -/
theorem hilarys_conclusion_about_judas_follows_if_every_person_served_at_the_supper_is_unconditionally_a_future_guest
    {P : Type}
    (judas : P)
    (served futureGuest : P → Prop)
    (promise : ∀ p, served p → futureGuest p)
    (repudiation : ¬ futureGuest judas) :
    ¬ served judas := fun h => repudiation (promise _ h)

/-- III.81.2, ad 1. Christ addresses the body of the disciples. Judas’s withdrawal is attributable to him. The proffered fellowship and its final acceptance thus have different extensions. -/
theorem a_genuine_offer_to_a_member_of_the_group_can_coexist_with_its_repudiation_by_that_member
    {P : Type}
    (judas : P)
    (addressed offered refuses joins : P → Prop)
    (member : addressed judas)
    (scope : ∀ p, addressed p → offered p)
    (rejection : refuses judas)
    (consequence : ∀ p, refuses p → ¬ joins p) :
    (offered judas ∧ ¬ joins judas) ∧ ¬ (∀ p, offered p → joins p) := by
  have yes := scope _ member
  have no := consequence _ rejection
  exact ⟨⟨yes,no⟩,fun h => no (h _ yes)⟩

/-- III.81.2, arg. 2. The objector joins Christ’s obedience to his precepts with his knowledge of Judas’s sin. The decisive intervening assumption is that such knowledge suffices to trigger public exclusion. -/
theorem applying_matthews_prohibition_to_judas_solely_from_christs_knowledge_of_his_fault_requires_ignoring_the_mode_of_that_knowledge
    {P : Type}
    (judas : P)
    (known withinBan receives : P → Prop)
    (knowledge : known judas)
    (transfer : ∀ p, known p → withinBan p)
    (command : ∀ p, withinBan p → ¬ receives p) :
    ¬ receives judas := fun h => command _ (transfer _ knowledge) h

/-- III.81.2, ad 2. The reply distinguishes divine knowledge from the human mode of establishing a fault. The reasoning on public discipline in III.80.6 bars the transfer from the former to the latter. -/
theorem christs_knowledge_of_treachery_supplies_no_precedent_for_a_public_refusal_without_public_evidence
    {P : Type}
    (judas : P)
    (known publicEvidence publicExclusion : P → Prop)
    (knowledge : known judas)
    (concealment : ¬ publicEvidence judas)
    (discipline : ∀ p, publicExclusion p → publicEvidence p) :
    ¬ (∀ p, known p → publicEvidence p) ∧ ¬ publicExclusion judas := Aquinas.TheGravityOfAnOffenseAndPublicGroundsForJudgment.a_minister_who_knows_a_fault_privately_cannot_infer_that_it_is_established_for_public_discipline judas known publicEvidence publicExclusion knowledge concealment discipline

/-- III.81.2, arg. 3. The objection quotes Augustine against identifying the morsel as Christ’s body and adds an exclusivity claim about the gospel narrative. That additional claim does the inferential work. -/
theorem denying_sacramental_reception_at_the_dipped_morsel_would_exclude_judass_receiving_only_if_that_were_his_only_possible_occasion
    {E : Type}
    (morsel : E)
    (receives : E → Prop)
    (john : ¬ receives morsel)
    (uniqueness : ∀ e, receives e → e = morsel) :
    ¬ (∃ e, receives e) := fun ⟨e,h⟩ => john (uniqueness e h ▸ h)

/-- III.81.2, ad 3. Augustine reads Luke’s distribution to the disciples before John’s identification of the betrayer. Lombard IV.11 c.6 likewise distinguishes the two occasions in an argument about intinction. -/
theorem judass_earlier_reception_with_the_disciples_and_the_later_dipped_morsel_are_two_distinct_occasions
    {E : Type}
    (supper morsel : E)
    (receivesBody dipped : E → Prop)
    (withOthers : receivesBody supper)
    (distinction : dipped morsel)
    (ordinaryBread : ¬ receivesBody morsel) :
    supper ≠ morsel ∧ (∃ e, dipped e ∧ ¬ receivesBody e) ∧ ¬ (∀ e, dipped e → receivesBody e) := Lombard.the_dipped_morsel_given_to_judas_does_not_supply_the_proposed_sacramental_precedent supper morsel receivesBody dipped withOthers distinction ordinaryBread

/-- III.81.2, s. c.. The counterauthority describes Judas approaching with his intent unchanged and failing to grow better despite the honor received. Both features aggravate the offense on Chrysostom’s reading. -/
theorem chrysostoms_account_of_participation_without_conversion_blocks_a_guarantee_of_conversion_from_outward_participation
    {P : Type}
    (judas : P)
    (participates converted persists : P → Prop)
    (witness : participates judas ∧ persists judas)
    (obstacle : ∀ p, persists p → ¬ converted p) :
    (participates judas ∧ ¬ converted judas) ∧ ¬ (∀ p, participates p → converted p) := by
  have no := obstacle _ witness.2
  exact ⟨⟨witness.1,no⟩,fun h => no (h _ witness.1)⟩

/-- III.81.2, co.. Aquinas reports Hilary’s different reading but argues from the public standard the act would set for later ministers. Real private guilt is compatible with lack of a warrant to exclude the disciple. -/
theorem judass_concealed_guilt_and_christs_example_of_justice_can_coexist_with_judass_admission_among_the_disciples
    {P : Type}
    (judas : P)
    (guilty manifest excluded among receives : P → Prop)
    (treachery : guilty judas)
    (hidden : ¬ manifest judas)
    (justice : ∀ p, excluded p → manifest p)
    (atSupper : among judas)
    (distribution : ∀ p, among p → ¬ excluded p → receives p) :
    guilty judas ∧ receives judas ∧ ¬ excluded judas := by
  have ruling := Aquinas.Tertia.concealed_treachery_does_not_supply_the_public_ground_for_excluding_judas P judas guilty manifest excluded treachery hidden justice
  exact ⟨ruling.1,distribution _ atSupper ruling.2,ruling.2⟩

end Aquinas.TheInstitutorAtTheSupperAndTheTwoOccasionsOfJudassBread
