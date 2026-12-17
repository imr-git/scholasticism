import Scholasticism.Lombard.AvoidabilityAndOriginalVirtueArguments
namespace Lombard

/-- II.30.6–9. SCTA pl-l2d30c8-d1e108, pl-l2d30c8-d1e111, pl-l2d30c8-d1e114, pl-l2d30c9-d1e108, pl-l2d30c9-d1e114, pl-l2d30c9-d1e118. In the infant a disposition is distinguished from the actual movement that could follow it. -/
theorem inherited_fault_as_a_disposition_can_be_present_before_any_act_of_desiring {Person : Type}
    (infant : Person)
    (inherited desires actualSin : Person → Prop)
    (fault : inherited infant)
    (unacting : ¬ actualSin infant)
    (motion : ∀ p, desires p → actualSin p) :
    inherited infant ∧ ¬ (∀ p, inherited p → desires p) := by
  exact ⟨fault, fun all => unacting (motion infant (all infant fault))⟩

/-- II.30.10–13. SCTA pl-l2d30c10-d1e105, pl-l2d30c10-d1e108, pl-l2d30c10-d1e111, pl-l2d30c11-d1e108, pl-l2d30c11-d1e111, pl-l2d30c12-d1e105, pl-l2d30c13-d1e105. Romans predicates a causal relation without making every inheritor the agent of the original act. -/
theorem the_deed_causing_an_inherited_fault_is_distinct_from_the_fault_in_the_child {Person : Type}
    (adam child : Person)
    (didDeed affected : Person → Prop)
    (descends : Person → Person → Prop)
    (first : didDeed adam)
    (origin : descends child adam)
    (transmission : ∀ p q, descends q p → didDeed p → affected q)
    (infancy : ¬ didDeed child) :
    affected child ∧ ¬ (∀ p, affected p → didDeed p) := by
  have result := transmission adam child origin first
  exact ⟨result, fun all => infancy (all child result)⟩

/-- II.30.14 §§1–3. SCTA pl-l2d30c13-d1e110, pl-l2d30c14-d1e105. Material and causal presence are compatible with absence of the completed form. -/
theorem material_and_causal_origin_do_not_require_prior_possession_of_the_complete_form {Person : Type}
    (child : Person)
    (material causal formed : Person → Prop)
    (descent : material child)
    (principle : causal child)
    (later : ¬ formed child) :
    (material child ∧ causal child) ∧ ¬ (∀ p, material p → formed p) := by
  exact ⟨⟨descent, principle⟩, fun all => later (all child descent)⟩

/-- II.30.15 §1. SCTA pl-l2d30c15-d1e111. The case of the infant at resurrection defeats a universal necessity of intervening feeding, under the eschatological premises. -/
theorem the_child_resurrection_example_excludes_food_as_a_universal_condition_of_full_stature {Child : Type}
    (infant : Child)
    (rises fullStature fedToMaturity : Child → Prop)
    (resurrection : rises infant)
    (restored : ∀ p, rises p → fullStature p)
    (earlyDeath : ¬ fedToMaturity infant) :
    ¬ (∀ p, fullStature p → fedToMaturity p) := by
  exact fun all => earlyDeath (all infant (restored infant resurrection))

/-- II.31.1–3 §1 resumes II.18.7. SCTA pl-l2d31c1-d1e108, pl-l2d31c2-d1e105, pl-l2d31c3-d1e108. A bodily origin of the disorder does not license traducianism about the soul. -/
theorem bodily_transmission_of_the_disorder_does_not_require_a_parentally_derived_soul {Human : Type}
    (child : Human)
    (derivedBody derivedSoul immediate bodilyDisorder : Human → Prop)
    (generation : derivedBody child)
    (creation : immediate child)
    (fresh : ∀ p, immediate p → ¬ derivedSoul p)
    (condition : bodilyDisorder child) :
    bodilyDisorder child ∧ ¬ (∀ p, derivedBody p → derivedSoul p) := by
  exact ⟨condition, derivation_of_the_body_does_not_entail_derivation_of_the_soul child derivedBody derivedSoul immediate generation creation fresh⟩

/-- II.31.3 §2, 5–6, 7 final objection. SCTA pl-l2d31c3-d1e111, pl-l2d31c5-d1e108, pl-l2d31c5-d1e111, pl-l2d31c6-d1e108, pl-l2d31c6-d1e111, pl-l2d31c6-d1e118, pl-l2d31c7-d1e114, pl-l2d31c7-d1e120. Distinguish existence of the bodily condition from inherence in a rational subject. -/
theorem a_condition_in_the_body_can_precede_the_fault_attributed_to_the_ensouled_person {Stage : Type}
    (bodily : Stage)
    (condition rational fault : Stage → Prop)
    (prior : condition bodily)
    (preSoul : ¬ rational bodily)
    (subject : ∀ s, fault s → rational s) :
    condition bodily ∧ ¬ (∀ s, condition s → fault s) := by
  exact ⟨prior, fun direct => preSoul (subject bodily (direct bodily prior))⟩

/-- II.31.7 §§1–2. SCTA pl-l2d31c7-d1e108, pl-l2d31c7-d1e111. The case of Christ restricts the inference from Adamic flesh alone. -/
theorem christs_descent_defeats_an_unqualified_inference_from_adamic_flesh_to_inherited_fault {Person : Type}
    (christ : Person)
    (adamic disorderedMode inherited : Person → Prop)
    (flesh : adamic christ)
    (exception : ¬ disorderedMode christ)
    (law : ∀ p, inherited p → disorderedMode p) :
    ¬ inherited christ ∧ ¬ (∀ p, adamic p → inherited p) := by
  have exempt : ¬ inherited christ := fun h => exception (law christ h)
  exact ⟨exempt, fun transfer => exempt (transfer christ flesh)⟩

/-- II.30 c.7, SCTA pl-l2d30c7-d1e123. The conclusion uses the desert together with the penalty, not the mere occurrence of suffering. -/
theorem inherited_liability_and_its_desert_imply_fault_under_lombards_penal_premise {Person : Type}
    (bornByGeneration bearsPenalty bearsDesert inheritsFault : Person → Prop)
    (inheritance : ∀ p, bornByGeneration p → bearsPenalty p ∧ bearsDesert p)
    (penalDesert : ∀ p, bearsDesert p → inheritsFault p) :
    ∀ p, bornByGeneration p → bearsPenalty p ∧ inheritsFault p := by
  intro p born
  obtain ⟨penalty, desert⟩ := inheritance p born
  exact ⟨penalty, penalDesert p desert⟩

/-- II.31, SCTA pl-l2d31c6-d1e124. Augustine uses the recurrence of chaff in wheat grown from clean grain to defeat a universal rule of transmission. -/
theorem purification_in_regeneration_does_not_transmit_itself_by_carnal_generation {Grain : Type}
    (seed harvest : Grain)
    (clean : Grain → Prop)
    (givesRiseTo : Grain → Grain → Prop)
    (winnowed : clean seed)
    (newEar : givesRiseTo seed harvest)
    (chaff : ¬ clean harvest) :
    ¬ (∀ p q, givesRiseTo p q → clean p → clean q) := by
  exact fun rule => chaff (rule seed harvest newEar winnowed)

/-- II.30 c.4 §2. Augustine compares Paul’s Adam with the book of Wisdom’s explicit identification of imitators of the devil. SCTA pl-l2d30c4-d1e111. -/
theorem pauls_choice_of_adam_conflicts_with_the_prince_augustine_expects_on_an_imitation_only_reading {Person : Type}
    (adam devil : Person)
    (namedPrince : Person → Prop)
    (imitationOnly : Prop)
    (paul : namedPrince adam)
    (wisdom : imitationOnly → namedPrince devil)
    (unique : ∀ p q, namedPrince p → namedPrince q → p = q)
    (different : adam ≠ devil) :
    ¬ imitationOnly := by
  intro only
  exact different (unique adam devil paul (wisdom only))

/-- II.31. Augustine distinguishes regeneration of the parents from the way in which they generate offspring. Circumcision and renewed chaff are comparisons against unrestricted transmission of every acquired condition. SCTA pl-l2d31c6-d1e124. -/
theorem the_parent_can_be_renewed_by_baptism_without_passing_that_renewal_on_by_bodily_generation {Grain Person : Type}
    (seed harvest : Grain)
    (clean : Grain → Prop)
    (comesFrom : Grain → Grain → Prop)
    (parent child : Person)
    (renewed carriesOldCondition : Person → Prop)
    (bodilyGeneration : Person → Person → Prop)
    (winnowed : clean seed)
    (newEar : comesFrom seed harvest)
    (chaff : ¬ clean harvest)
    (cleansed : renewed parent)
    (old : carriesOldCondition parent)
    (birth : bodilyGeneration parent child)
    (accordingToOld : ∀ p q, bodilyGeneration p q → carriesOldCondition p → carriesOldCondition q) :
    (renewed parent ∧ carriesOldCondition child) ∧ ¬ (∀ p q, comesFrom p q → clean p → clean q) := by
  have contrast := purification_in_regeneration_does_not_transmit_itself_by_carnal_generation seed harvest clean comesFrom winnowed newEar chaff
  exact ⟨⟨cleansed, accordingToOld parent child birth old⟩, contrast⟩

/-- II.30. The expanded setting of the Psalm explains the premise that the ordinary descendant bears the desert as well as the penalty. David’s lawful parentage and Christ’s undeserved death delimit the inference. Compare pl-l2d30c7-d1e123. SCTA pl-l2d30c7-d1e120. -/
theorem davids_inherited_bond_does_not_impute_his_parents_adultery_or_make_mortality_alone_a_proof_of_fault {Person : Type}
    (david christ : Person)
    (ordinary bearsPenalty bearsDesert inheritsFault parentalAdultery : Person → Prop)
    (generation : ordinary david)
    (inheritance : ∀ p, ordinary p → bearsPenalty p ∧ bearsDesert p)
    (desert : ∀ p, bearsDesert p → inheritsFault p)
    (parents : ¬ parentalAdultery david)
    (passion : bearsPenalty christ ∧ ¬ inheritsFault christ) :
    (bearsPenalty david ∧ inheritsFault david) ∧ ¬ (∀ p, inheritsFault p → parentalAdultery p) ∧ ¬ (∀ p, bearsPenalty p → inheritsFault p) ∧ david ≠ christ := by
  have caseDavid := inherited_liability_and_its_desert_imply_fault_under_lombards_penal_premise ordinary bearsPenalty bearsDesert inheritsFault inheritance desert david generation
  exact ⟨caseDavid, fun marital => parents (marital david caseDavid.2), fun penaltyAlone => passion.2 (penaltyAlone christ passion.1), fun same => passion.2 (same ▸ caseDavid.2)⟩

/-- II.30. Lombard invokes a rule concerning ordinary sexual generation and liberation through faith in the mediator. The wording is found in Fulgentius, De fide ad Petrum, XXVI, rule XXIII, §67. SCTA pl-l2d30c7-d1e126. -/
theorem the_rule_on_generation_and_the_necessary_remedy_do_not_make_the_mediator_an_instance_of_inherited_fault {Person : Type}
    (descendant mediator : Person)
    (ordinary bornWithFault liableToDeath underWrath releasedFromWrath : Person → Prop)
    (faithThrough : Person → Person → Prop)
    (birth : ordinary descendant)
    (ruleOfBirth : ∀ p, ordinary p → bornWithFault p ∧ liableToDeath p ∧ underWrath p)
    (remedy : ∀ p, underWrath p → releasedFromWrath p → faithThrough p mediator)
    (freed : releasedFromWrath descendant)
    (mediatorSinless : ¬ bornWithFault mediator) :
    (bornWithFault descendant ∧ liableToDeath descendant ∧ faithThrough descendant mediator) ∧ ¬ ordinary mediator ∧ descendant ≠ mediator := by
  have inherited := ruleOfBirth descendant birth
  exact ⟨⟨inherited.1, inherited.2.1, remedy descendant inherited.2.2 freed⟩, fun claim => mediatorSinless (ruleOfBirth mediator claim).1, fun same => mediatorSinless (same ▸ inherited.1)⟩

/-- II.30. On the rival view the inherited condition is identified with exposure to a penalty. That debt is not the penalty, and the school separately denies that its condition is a fault. The 1916 print gives both negatives. SCTA pl-l2d30c6-d1e114. SCTA pl-l2d30c6-d1e118. -/
theorem identification_with_a_debt_of_punishment_excludes_identification_with_the_punishment_on_the_reported_school_account {Condition : Type}
    (original debt penalty : Condition)
    (countsAsFault : Condition → Prop)
    (identification : original = debt)
    (distinct : debt ≠ penalty)
    (concession : ¬ countsAsFault original) :
    (¬ countsAsFault original ∧ original ≠ penalty) ∧ ¬ (original = debt → original = penalty) := by
  have separate : original ≠ penalty := fun equality => distinct (identification.symm.trans equality)
  exact ⟨⟨concession, separate⟩, fun collapse => separate (collapse identification)⟩

/-- II.30. The legal comparison distinguishes the child upon whom exile falls from the parent to whom the personal violation belongs. It illustrates the reported view about liability. SCTA pl-l2d30c6-d1e118. -/
theorem exile_of_a_child_for_a_parents_deed_illustrates_the_distinction_between_bearing_a_sanction_and_committing_the_deed {Person Deed : Type}
    (parent child : Person)
    (transgression : Deed)
    (author : Deed → Person)
    (banishedFor : Person → Deed → Prop)
    (deed : author transgression = parent)
    (distinct : child ≠ parent)
    (exile : banishedFor child transgression) :
    (banishedFor child transgression ∧ author transgression ≠ child) ∧ ¬ (∀ p a, banishedFor p a → author a = p) := by
  have another : author transgression ≠ child := fun h => distinct (h.symm.trans deed)
  exact ⟨⟨exile, another⟩, fun claim => another (claim child transgression exile)⟩

/-- II.30. In the gloss attributed to Gregory on Exodus 13.13 a culpable condition contracted in origin precedes a person’s own voluntary entanglement. Lombard appeals to the word culpa against the liability-only definition. SCTA pl-l2d30c7-d1e111. -/
theorem the_gregorian_gloss_uses_an_inherited_fault_and_a_later_voluntary_fault_in_different_senses_of_origin {Person : Type}
    (infant adult : Person)
    (inherited desires personalFault : Person → Prop)
    (origin : inherited infant)
    (noDeed : ¬ personalFault infant)
    (voluntaryMotion : ∀ p, desires p → personalFault p)
    (later : desires adult)
    (retained : inherited adult) :
    (inherited infant ∧ ¬ personalFault infant) ∧ (inherited adult ∧ personalFault adult) ∧ ¬ (∀ p, inherited p → desires p) := by
  have disposition := inherited_fault_as_a_disposition_can_be_present_before_any_act_of_desiring infant inherited desires personalFault origin noDeed voluntaryMotion
  exact ⟨⟨disposition.1, noDeed⟩, ⟨retained, voluntaryMotion adult later⟩, disposition.2⟩

/-- II.30. The wider exposition of the law of the firstborn distinguishes moral conversion of the person from substitution of one sacrificial animal for another. SCTA pl-l2d30c7-d1e111. -/
theorem the_exchange_of_the_firstborn_ass_for_a_lamb_figures_a_change_of_life_in_the_same_person {Person Stage : Type}
    (person : Person)
    (before after : Stage)
    (impureLife preservesInnocence : Person → Stage → Prop)
    (former : impureLife person before)
    (renewal : preservesInnocence person after)
    (incompatible : ∀ p t, preservesInnocence p t → ¬ impureLife p t) :
    (impureLife person before ∧ ¬ impureLife person after) ∧ before ≠ after ∧ ¬ (∀ p s t, impureLife p s → impureLife p t) := by
  have now := incompatible person after renewal
  exact ⟨⟨former, now⟩, fun h => now (h ▸ former), fun fixed => now (fixed person before after former)⟩

/-- II.30. Lombard compares a defect present in a child before an actual desire to blindness which the darkness of night prevents an observer from distinguishing. SCTA pl-l2d30c9-d1e118. -/
theorem the_blind_eye_in_darkness_distinguishes_the_presence_of_a_defect_from_its_becoming_observable {Eye Stage : Type}
    (blind seeing : Eye)
    (night day : Stage)
    (hasSight : Eye → Prop)
    (discerns : Stage → Eye → Prop)
    (conditions : ¬ hasSight blind ∧ hasSight seeing)
    (darkness : ¬ discerns night blind ∧ ¬ discerns night seeing)
    (illumination : ∀ eye, discerns day eye ↔ hasSight eye) :
    (¬ discerns night blind ∧ ¬ discerns night seeing) ∧ (¬ discerns day blind ∧ discerns day seeing) ∧ blind ≠ seeing ∧ ¬ (∀ x y, (discerns night x ↔ discerns night y) → (hasSight x ↔ hasSight y)) := by
  have different : blind ≠ seeing := fun h => conditions.1 (h ▸ conditions.2)
  refine ⟨darkness, ⟨fun h => conditions.1 ((illumination blind).mp h), (illumination seeing).mpr conditions.2⟩, different, ?_⟩
  intro comparison
  have equalAtNight : discerns night blind ↔ discerns night seeing := ⟨fun h => False.elim (darkness.1 h), fun h => False.elim (darkness.2 h)⟩
  exact conditions.1 ((comparison blind seeing equalAtNight).mpr conditions.2)

/-- II.30. In the Latin of Romans 5.12 either the man or the sin may be the antecedent of in quo. Augustine and Lombard’s own Pauline commentary accept a shared inherited effect and retain the first transgressor as author of the original personal deed. SCTA pl-l2d30c10-d1e108, pl-l2d30c11-d1e111. SCTA pl-l2d30c10-d1e111. -/
theorem the_two_antecedents_of_in_quo_can_agree_on_inherited_fault_without_making_each_person_the_author_of_adams_deed {Person Deed : Type}
    (adam child : Person)
    (firstDeed : Deed)
    (author : Deed → Person)
    (descendsFrom : Person → Person → Prop)
    (contractsFrom : Person → Deed → Prop)
    (countsAsAffected : Person → Prop)
    (original : author firstDeed = adam)
    (distinct : child ≠ adam)
    (descent : descendsFrom child adam)
    (propagation : ∀ p, descendsFrom p adam → contractsFrom p firstDeed)
    (effect : ∀ p, contractsFrom p firstDeed → countsAsAffected p) :
    (descendsFrom child adam ∧ contractsFrom child firstDeed ∧ countsAsAffected child) ∧ author firstDeed ≠ child ∧ ¬ (∀ p, countsAsAffected p → author firstDeed = p) := by
  have contracted := propagation child descent
  have other : author firstDeed ≠ child := fun h => distinct (h.symm.trans original)
  have transmission : ∀ p q, descendsFrom q p → author firstDeed = p → countsAsAffected q := by
    intro p q ancestry identity
    have ancestor : p = adam := identity.symm.trans original
    exact effect q (propagation q (ancestor ▸ ancestry))
  have earlier := the_deed_causing_an_inherited_fault_is_distinct_from_the_fault_in_the_child adam child (fun p => author firstDeed = p) countsAsAffected descendsFrom original descent transmission other
  exact ⟨⟨descent, contracted, earlier.1⟩, other, earlier.2⟩

/-- II.30. The reported reading of Romans 5:12 identifies the sin that entered with the concrete disobedience named in verse 19. The rule of common reference is the contested step. SCTA pl-l2d30c3-d1e105. -/
theorem reading_the_second_verse_as_naming_the_very_referent_of_the_first_yields_an_actual_deed {Referent : Type}
    (entered namedDisobedience deed inherited : Referent)
    (actual : Referent → Prop)
    (naming : namedDisobedience = deed)
    (action : actual deed)
    (disposition : ¬ actual inherited)
    (sameReference : entered = namedDisobedience) :
    (entered = deed ∧ actual entered) ∧ entered ≠ inherited := by
  have identified := sameReference.trans naming
  have act : actual entered := identified ▸ action
  exact ⟨⟨identified,act⟩,fun same => disposition (same ▸ act)⟩

/-- II.30. Chapters 11 and 12 preserve Paul’s reference to an actual disobedience by reading the preposition causally. The infant case separates the inherited condition from personal performance. SCTA pl-l2d30c12-d1e105. -/
theorem reading_pauls_disobedience_as_a_cause_leaves_the_descendant_affected_without_performing_adams_deed {Person Referent : Type}
    (adam infant : Person)
    (deed inherited : Referent)
    (did : Person → Referent → Prop)
    (affected : Person → Prop)
    (descends : Person → Person → Prop)
    (causes : Referent → Referent → Prop)
    (paul : causes deed inherited)
    (disobedience : did adam deed)
    (lineage : descends infant adam)
    (transfer : ∀ p q, descends q p → did p deed → affected q)
    (childhood : ¬ did infant deed)
    (distinctKinds : ∀ r, causes r r → False) :
    (causes deed inherited ∧ deed ≠ inherited) ∧ (affected infant ∧ ¬ did infant deed) ∧ ¬ (∀ p, affected p → did p deed) := by
  have earlier := the_deed_causing_an_inherited_fault_is_distinct_from_the_fault_in_the_child adam infant (fun p => did p deed) affected descends disobedience lineage transfer childhood
  exact ⟨⟨paul,fun same => distinctKinds inherited (same ▸ paul)⟩,⟨earlier.1,childhood⟩,earlier.2⟩

/-- II.30. Julian counts the newborn, the immediate parent and the creator. Augustine names a further agent through Romans 5, challenging the exhaustiveness of that list. SCTA pl-l2d30c13-d1e105. -/
theorem julians_three_innocent_agents_exclude_an_ancestral_cause_only_if_the_present_agents_exhaust_the_causes {Person : Type}
    (infant parent creator adam : Person)
    (responsible : Person → Prop)
    (present : ¬ responsible infant ∧ ¬ responsible parent ∧ ¬ responsible creator)
    (ancestral : responsible adam) :
    (adam ≠ infant ∧ adam ≠ parent ∧ adam ≠ creator) ∧ ¬ (∀ p, responsible p → p = infant ∨ p = parent ∨ p = creator) := by
  have outside : ∀ p, ¬ responsible p → adam ≠ p := fun p clean same => clean (same ▸ ancestral)
  have first := outside infant present.1
  have second := outside parent present.2.1
  have third := outside creator present.2.2
  refine ⟨⟨first,second,third⟩,?_⟩
  intro all
  rcases all adam ancestral with h | h | h
  · exact first h
  · exact second h
  · exact third h

/-- II.30. Julian’s second question opposes will and nature as sources of sin. Augustine affirms voluntary origin and identifies whose will is responsible. SCTA pl-l2d30c13-d1e105. -/
theorem the_will_to_which_augustine_traces_the_inherited_fault_belongs_to_an_ancestor_rather_than_to_the_infant {Person : Type}
    (adam infant : Person)
    (willed affected goodByCreation : Person → Prop)
    (descends : Person → Person → Prop)
    (history : willed adam)
    (origin : descends infant adam)
    (propagation : ∀ p q, descends q p → willed p → affected q)
    (unexercised : ¬ willed infant)
    (created : goodByCreation infant) :
    (∃ p, descends infant p ∧ willed p ∧ p ≠ infant) ∧ (affected infant ∧ goodByCreation infant) ∧ ¬ (∀ p, affected p → willed p) := by
  have earlier := the_deed_causing_an_inherited_fault_is_distinct_from_the_fault_in_the_child adam infant willed affected descends history origin propagation unexercised
  exact ⟨⟨adam,origin,history,fun same => unexercised (same ▸ history)⟩,⟨earlier.1,created⟩,earlier.2⟩

/-- II.30. The Gospel saying is used to exclude food from the substance shared through descent. Each portion must fall under the discharge that excludes incorporation into that substance for the universal conclusion to follow. SCTA pl-l2d30c15-d1e108. -/
theorem excluding_food_from_the_transmitted_substance_by_matthew_requires_the_exclusion_to_reach_each_part {Food Portion : Type}
    (partOf : Portion → Food → Prop)
    (swallowed : Food → Prop)
    (discharged incorporated : Portion → Prop)
    (wholeReading : ∀ f p, swallowed f → partOf p f → discharged p)
    (exclusion : ∀ p, discharged p → ¬ incorporated p) :
    (∀ f p, swallowed f → partOf p f → ¬ incorporated p) ∧ ¬ (∃ f p, swallowed f ∧ partOf p f ∧ incorporated p) := by
  constructor
  · intro f p took member
    exact exclusion p (wholeReading f p took member)
  · rintro ⟨f,p,took,member,assimilated⟩
    exact exclusion p (wholeReading f p took member) assimilated

/-- II.30. Aquinas’s partitive reading supplies a countermodel to universal exclusion. The presence of some discharged portion from each food leaves another portion available for incorporation. SCTA pl-l2d30c15-d1e108. -/
theorem a_discharged_part_of_each_food_can_coexist_with_the_incorporation_of_another_part {Food Portion : Type}
    (meal : Food)
    (retained : Portion)
    (partOf : Portion → Food → Prop)
    (swallowed : Food → Prop)
    (discharged incorporated : Portion → Prop)
    (portionReading : ∀ f, swallowed f → ∃ p, partOf p f ∧ discharged p)
    (exampleMeal : swallowed meal)
    (member : partOf retained meal)
    (nourishment : incorporated retained)
    (exclusion : ∀ p, discharged p → ¬ incorporated p) :
    (∃ p, partOf p meal ∧ discharged p ∧ p ≠ retained) ∧ ¬ (∀ f p, swallowed f → partOf p f → discharged p) ∧ ¬ (∀ f p, swallowed f → partOf p f → ¬ incorporated p) := by
  obtain ⟨other,part,released⟩ := portionReading meal exampleMeal
  have remains : ¬ discharged retained := fun out => exclusion retained out nourishment
  exact ⟨⟨other,part,released,fun same => remains (same ▸ released)⟩,fun whole => remains (whole meal retained exampleMeal member),fun none => none meal retained exampleMeal member nourishment⟩

/-- II.30. Magister and the pinned SCTA give the qualification after the Vetera Novis extract ends. Conversion to flesh and blood is admitted. The stronger claim about what will rise is restricted to flesh transmitted from Adam. SCTA pl-l2d30c15-d1e111. -/
theorem lombards_resurrection_criterion_distinguishes_flesh_formed_from_food_from_the_substance_transmitted_by_descent {Matter : Type}
    (ancestral dietary : Matter)
    (flesh throughDescent rises : Matter → Prop)
    (inherited : throughDescent ancestral)
    (formed : flesh dietary)
    (external : ¬ throughDescent dietary)
    (continuity : ∀ p, rises p ↔ throughDescent p) :
    (rises ancestral ∧ ¬ rises dietary ∧ ancestral ≠ dietary) ∧ ¬ (∀ p, flesh p → rises p) := by
  have original := (continuity ancestral).2 inherited
  have omitted : ¬ rises dietary := fun h => external ((continuity dietary).1 h)
  exact ⟨⟨original,omitted,fun same => external (same ▸ inherited)⟩,fun general => omitted (general dietary formed)⟩

/-- II.30. The unfed infant’s resurrection is a case of full stature without ordinary nutrition. Extrapolation to an ordinary growing child requires treating the extraordinary mechanism as governing ordinary growth as well. SCTA pl-l2d30c15-d1e111. -/
theorem an_extraordinary_attainment_of_full_stature_decides_natural_growth_only_given_a_further_rule {Person : Type}
    (infant growing : Person)
    (rises fullStature fedToMaturity fromDiet : Person → Prop)
    (resurrection : rises infant)
    (restoration : ∀ p, rises p → fullStature p)
    (diedYoung : ¬ fedToMaturity infant)
    (ordinary : fedToMaturity growing)
    (assimilates : fromDiet growing)
    (requiresFeeding : ∀ p, fromDiet p → fedToMaturity p) :
    (fullStature infant ∧ ¬ fromDiet infant) ∧ (fedToMaturity growing ∧ fromDiet growing) ∧ ¬ (∀ p, fullStature p → fedToMaturity p) ∧ ¬ (∀ p, ¬ fromDiet p) := by
  have earlier := the_child_resurrection_example_excludes_food_as_a_universal_condition_of_full_stature infant rises fullStature fedToMaturity resurrection restoration diedYoung
  exact ⟨⟨restoration infant resurrection,fun diet => diedYoung (requiresFeeding infant diet)⟩,⟨ordinary,assimilates⟩,earlier,fun all => all growing assimilates⟩

end Lombard
