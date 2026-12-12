import Scholasticism.Aquinas.NourishmentItsLivingSourceAndThePromiseOfGlory

namespace Aquinas.RemissionContritionAndTheScopeOfDailyFault

/-- III.79.3, arg. 1. The objector takes the collect’s appeal for cleansing to cover mortal faults. It also converts a liturgical petition to an assertion of the power invoked. -/
theorem the_collect_supports_a_claim_about_mortal_fault_only_through_the_interpretation_of_its_word_for_crimes
    {F : Type}
    (fault : F)
    (grave calledCrime requested possible : F → Prop)
    (instanceGiven : grave fault)
    (meaning : ∀ f, grave f → calledCrime f)
    (prayer : ∀ f, calledCrime f → requested f)
    (warrant : ∀ f, requested f → possible f) :
    possible fault := warrant _ (prayer _ (meaning _ instanceGiven))

/-- III.79.3, ad 1. Aquinas gives three readings of one petition, including the Psalm’s plea for hidden faults. None requires that actual reception purify a person who knowingly retains an attachment to grave fault. -/
theorem a_collect_asking_for_cleansing_can_address_a_hidden_fault_or_perfect_contrition_or_strengthen_against_future_fault
    {I : Type}
    (hidden contrition prevention : I)
    (allowed presupposesAttachment : I → Prop)
    (readings : allowed hidden ∧ allowed contrition ∧ allowed prevention)
    (noAttachment : ¬ presupposesAttachment hidden) :
    (allowed hidden ∧ allowed contrition ∧ allowed prevention) ∧ ¬ (∀ i, allowed i → presupposesAttachment i) := ⟨readings,fun h => noAttachment (h _ readings.1)⟩

/-- III.79.3, arg. 2. The objection takes Christ’s Passion and the remission clause as reason to assign baptism’s effect with respect to all mortal sins to eucharistic reception as well. -/
theorem a_shared_source_in_the_passion_would_give_baptism_and_eucharist_the_same_immediate_effect_only_if_the_mode_of_application_were_irrelevant
    {R : Type}
    (baptism meal : R)
    (fromPassion remitsAsFirstCleansing : R → Prop)
    (origin : fromPassion baptism ∧ fromPassion meal)
    (baptismal : remitsAsFirstCleansing baptism)
    (transfer : ∀ x y, fromPassion x → fromPassion y → remitsAsFirstCleansing x → remitsAsFirstCleansing y) :
    remitsAsFirstCleansing meal := transfer _ _ origin.1 origin.2 baptismal

/-- III.79.3, ad 2. Baptism is described as spiritual generation and washing. Food presupposes life. The analogy with their common source therefore does not give both the same ordinary starting condition. -/
theorem generation_and_nourishment_present_different_starting_conditions_for_a_spiritually_lifeless_recipient
    {R : Type}
    (baptism communion : R)
    (canBeginWithoutLife presupposesLife : R → Prop)
    (generation : canBeginWithoutLife baptism)
    (food : presupposesLife communion)
    (conditions : ∀ r, presupposesLife r → ¬ canBeginWithoutLife r) :
    baptism ≠ communion ∧ ¬ canBeginWithoutLife communion := ⟨fun h => conditions _ food (h ▸ generation),conditions _ food⟩

/-- III.79.3, arg. 3. The objector uses justification by grace and conferral of grace. The unqualified inference requires every such conferral to give the grace of initial justification. -/
theorem the_appeal_to_romans_would_imply_remission_in_every_reception_if_every_conferral_of_grace_were_its_first_conferral
    {P : Type}
    (person : P)
    (receivesGrace firstJustified acquitted : P → Prop)
    (grace : receivesGrace person)
    (universal : ∀ p, receivesGrace p → firstJustified p)
    (romans : ∀ p, firstJustified p → acquitted p) :
    acquitted person := romans _ (universal _ grace)

/-- III.79.3, ad 3. Aquinas distinguishes the sufficiency of grace to remit mortal fault from the occasion of its first bestowal. A growth after spiritual life has begun supplies a counterexample to a general first-bestowal rule. -/
theorem growth_in_grace_differs_from_its_first_gift_and_therefore_does_not_entail_a_new_initial_justification
    {T : Type}
    (reception : T)
    (graceIncreases graceAlreadyPresent firstGift : T → Prop)
    (growth : graceIncreases reception)
    (prior : graceAlreadyPresent reception)
    (firstRule : ∀ t, firstGift t → ¬ graceAlreadyPresent t) :
    ¬ firstGift reception ∧ ¬ (∀ t, graceIncreases t → firstGift t) := by
  have excluded := fun h => firstRule _ h prior
  exact ⟨excluded,fun h => excluded (h _ growth)⟩

/-- III.79.3, s. c.. The gloss identifies a person conscious of grave fault or handling the rite irreverently as receiving unworthily. First Corinthians 11 gives the judgment conditional upon that mode of reception. -/
theorem the_warning_about_judgment_in_paul_applies_to_the_case_in_the_gloss_by_the_further_premise_about_unworthy_reception
    {P : Type}
    (person : P)
    (grave irreverent unworthy judged : P → Prop)
    (caseGiven : grave person ∨ irreverent person)
    (gloss : ∀ p, grave p ∨ irreverent p → unworthy p)
    (paul : ∀ p, unworthy p → judged p) :
    judged person := paul _ (gloss _ caseGiven)

/-- III.79.3, co.. The determination names a devout person without awareness or attachment whose prior contrition may have been inadequate. Aquinas says sacramental charity may then perfect contrition. Ignorance by itself is not offered as a sufficient cause. -/
theorem the_possible_remission_of_an_unremembered_fault_requires_more_than_ignorance_in_the_case_of_actual_reception
    {P : Type}
    (person : P)
    (unaware attached devout perfected remitted : P → Prop)
    (forgetfulness : unaware person)
    (devotion : devout person)
    (disposition : ∀ p, unaware p → devout p → ¬ attached p ∧ perfected p)
    (contrition : ∀ p, perfected p → remitted p) :
    (¬ attached person ∧ perfected person) ∧ remitted person := by
  have changed := Aquinas.Tertia.a_forgotten_fault_and_an_attachment_to_recognized_fault_are_distinct_cases P person unaware attached devout perfected forgetfulness devotion disposition
  exact ⟨changed,contrition _ changed.2⟩

/-- III.79.4, arg. 1. The objection says that contraries remove each other while venial fault does not destroy charity. The reply distinguishes charity’s habit from the fervor of its act. -/
theorem a_venial_faults_compatibility_with_the_habit_of_charity_would_exclude_removal_only_if_the_habit_were_the_only_relevant_respect
    {F : Type}
    (fault : F)
    (opposesHabit removed : F → Prop)
    (compatibility : ¬ opposesHabit fault)
    (onlyHabit : ∀ f, removed f → opposesHabit f) :
    ¬ removed fault := fun h => compatibility (onlyHabit _ h)

/-- III.79.4, ad 1. The reply locates the opposition in the act aroused by the sacrament. A fault that checks fervor can be removed under this account without the standing habit having been absent. -/
theorem opposition_to_the_fervor_of_an_act_of_charity_does_not_entail_destruction_of_the_underlying_habit
    {F : Type}
    (fault : F)
    (impedesAct destroysHabit relievedByAct : F → Prop)
    (cooling : impedesAct fault)
    (coexistence : ¬ destroysHabit fault)
    (remedy : ∀ f, impedesAct f → relievedByAct f) :
    relievedByAct fault ∧ ¬ (∀ f, relievedByAct f → destroysHabit f) := ⟨remedy _ cooling,fun h => coexistence (h _ (remedy _ cooling))⟩

/-- III.79.4, arg. 2. If every instant of the present life necessarily carried an outstanding fault, it would be impossible for all debts to be cleared at one instant. The reply contests that quantifier pattern. -/
theorem the_objection_from_first_john_treats_a_lifelong_warning_as_excluding_any_particular_fault_free_instant
    {T : Type}
    (remission : T)
    (outstanding : T → Prop)
    (strongReading : ∀ t, outstanding t) :
    ¬ (¬ outstanding remission) := fun h => h (strongReading _)

/-- III.79.4, ad 2. Aquinas interprets 1 John 1:8 as a judgment about the course of life. A witness of fault at one stage and its absence at another separates that reading from the stronger reading of the objection. -/
theorem a_life_in_which_venial_fault_occurs_need_not_have_an_outstanding_venial_fault_at_every_instant
    {T : Type}
    (lapse absolved : T)
    (outstanding : T → Prop)
    (lifetime : outstanding lapse)
    (cleared : ¬ outstanding absolved) :
    (∃ t, outstanding t) ∧ ¬ (∀ t, outstanding t) ∧ lapse ≠ absolved := ⟨⟨lapse,lifetime⟩,fun h => cleared (h _),fun h => cleared (h ▸ lifetime)⟩

/-- III.79.4, arg. 3. Augustine distinguishes daily faults from deadly ones. The objector argues that a fault which fails to prevent reception cannot in turn be removed. This adds a symmetry of contraries. -/
theorem the_argument_from_access_to_the_altar_requires_a_symmetry_between_obstructing_a_rite_and_being_removed_by_its_effect
    {F : Type}
    (fault : F)
    (blocksReception removedByAct : F → Prop)
    (permitted : ¬ blocksReception fault)
    (symmetry : ∀ f, removedByAct f → blocksReception f) :
    ¬ removedByAct fault := fun h => permitted (symmetry _ h)

/-- III.79.4, ad 3. The reply compares unequal powers. A venial defect may chill the act while remaining compatible with an act strong enough to overcome it. Thus removal by the act need not imply complete prevention of the act. -/
theorem an_act_of_charity_can_remove_a_defect_that_lacks_the_power_to_prevent_every_such_act
    {F : Type}
    (fault : F)
    (removableByCharity preventsAllCharity : F → Prop)
    (force : removableByCharity fault)
    (finite : ¬ preventsAllCharity fault) :
    (removableByCharity fault ∧ ¬ preventsAllCharity fault) ∧ ¬ (∀ f, removableByCharity f → preventsAllCharity f) := ⟨⟨force,finite⟩,fun h => finite (h _ force)⟩

/-- III.79.4, s. c.. The counterauthority assigns deletion to venial faults and protection to mortal faults. Converting the preventive claim into remission of a past fault would require an additional premise. -/
theorem the_two_predicates_in_the_saying_ascribed_to_innocent_concern_different_relations_to_fault
    {F : Type}
    (venial grave : F)
    (removed prevented : F → Prop)
    (testimony : removed venial ∧ prevented grave)
    (distinction : venial ≠ grave) :
    (∃ x y, x ≠ y ∧ removed x ∧ prevented y) := ⟨venial,grave,distinction,testimony.1,testimony.2⟩

/-- III.79.4, co.. Aquinas compares repeated small losses with diminished fervor. An act of charity restores that deficiency. Ambrose’s exposition of daily bread supports the temporal pattern of the analogy. -/
theorem the_daily_food_analogy_requires_an_active_restoration_of_what_fault_has_dimmed_in_charity
    {P : Type}
    (person : P)
    (venialLoss renewedFervor defectRepaired : P → Prop)
    (daily : venialLoss person)
    (nourishment : renewedFervor person)
    (restores : ∀ p, venialLoss p → renewedFervor p → defectRepaired p) :
    ∃ p, venialLoss p ∧ defectRepaired p := ⟨person,daily,restores _ daily nourishment⟩

end Aquinas.RemissionContritionAndTheScopeOfDailyFault
