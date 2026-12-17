import Scholasticism.Aquinas.SupplementContritionObjects

namespace Aquinas.Supplement

/-- ST Suppl. 2.4. The time of an elective act (objection 1). -/
theorem the_objector_transfers_the_futurity_of_a_choice_to_its_object
    (E F : Type)
    (choice : E)
    (deed : F)
    (futureAct : E → Prop)
    (futureObject : F → Prop)
    (considers : E → F → Prop)
    (contingentChoice : futureAct choice)
    (objectConsidered : considers choice deed)
    (transfer : ∀ x y, futureAct x → considers x y → futureObject y)
    : futureObject deed := transfer choice deed contingentChoice objectConsidered

/-- ST Suppl. 2.4. A later effect of an earlier act (objection 2). -/
theorem later_harm_can_enter_the_account_of_an_earlier_cause
    (E : Type)
    (blow deathEvent : E)
    (timeOf : E → Nat)
    (responsibleFor : E → E → Prop)
    (delay : timeOf blow < timeOf deathEvent)
    (causality : responsibleFor blow deathEvent)
    : ∃ x y, responsibleFor x y ∧ timeOf x < timeOf y := ⟨blow, deathEvent, causality, delay⟩

/-- ST Suppl. 2.4. The object shared with the virtue (contrary argument 1). -/
theorem the_temporal_object_of_penance_carries_to_contrition_as_its_part
    (E : Type)
    (isContrition actOfPenance recallsPastFault : E → Prop)
    (partOfPenance : ∀ x, isContrition x → actOfPenance x)
    (objectOfVirtue : ∀ x, actOfPenance x → recallsPastFault x)
    : ∀ x, isContrition x → recallsPastFault x := fun x hx => objectOfVirtue x (partOfPenance x hx)

/-- ST Suppl. 2.4. The act and the object considered (reply 1). -/
theorem future_thinking_can_take_an_earlier_act_as_its_object
    (E : Type)
    (thought event : E)
    (timeOf : E → Nat)
    (considers : E → E → Prop)
    (now : Nat)
    (objectPast : timeOf event < now)
    (thoughtStillFuture : now < timeOf thought)
    (intentionality : considers thought event)
    : considers thought event ∧ timeOf event < timeOf thought := ⟨intentionality, Nat.lt_trans objectPast thoughtStillFuture⟩

/-- ST Suppl. 2.4. Guilt in the cause and later consequences (reply 2). -/
theorem a_causal_liability_already_present_can_be_distinguished_from_later_accidental_sorrow
    (E : Type)
    (before after : E)
    (essentialGuilt groundsForSorrow : E → Nat)
    (containedInCause : essentialGuilt before = essentialGuilt after)
    (additionalEffects : groundsForSorrow before < groundsForSorrow after)
    : essentialGuilt before = essentialGuilt after ∧ groundsForSorrow before ≠ groundsForSorrow after := ⟨containedInCause, Nat.ne_of_lt additionalEffects⟩

/-- ST Suppl. 2.5. A petition concerning alien sins (objection 1). -/
theorem the_psalm_would_require_contrition_for_anothers_fault_under_an_unqualified_petition_rule
    (E F : Type)
    (supplicant : E)
    (neighborsFault : F)
    (asksPardon contriteOver : E → F → Prop)
    (verse : asksPardon supplicant neighborsFault)
    (restriction : ∀ x y, asksPardon x y → contriteOver x y)
    : contriteOver supplicant neighborsFault := restriction supplicant neighborsFault verse

/-- ST Suppl. 2.5. Charitable sorrow for another (objection 2). -/
theorem identifying_all_charitable_sorrow_with_contrition_would_extend_contrition_to_anothers_deed
    (E F : Type)
    (neighbor self : E)
    (deed : F)
    (grievesOver contriteOver : E → F → Prop)
    (selfSorrow : grievesOver self deed)
    (charitableConcern : ∀ y, grievesOver self y → grievesOver neighbor y)
    (proposedIdentity : ∀ x y, grievesOver x y → contriteOver x y)
    : contriteOver neighbor deed := proposedIdentity neighbor deed (charitableConcern deed selfSorrow)

/-- ST Suppl. 2.5. Personal agency as a condition (contrary argument 1). -/
theorem the_scope_of_personal_penance_excludes_an_act_for_which_the_person_is_not_responsible
    (E F : Type)
    (person : E)
    (alienDeed : F)
    (contriteOver penitentFor personallyDid : E → F → Prop)
    (alien : ¬ personallyDid person alienDeed)
    (virtue : ∀ x y, contriteOver x y → penitentFor x y)
    (objectRule : ∀ x y, penitentFor x y → personallyDid x y)
    : ¬ contriteOver person alienDeed := fun h => alien (objectRule person alienDeed (virtue person alienDeed h))

/-- ST Suppl. 2.5. The individual’s share by consent (reply 1). -/
theorem consenting_to_anothers_fault_can_create_a_distinct_personal_ground_for_repentance
    (E F : Type)
    (person other : E)
    (deed : F)
    (performs consents culpablyParticipates : E → F → Prop)
    (othersAct : performs other deed)
    (assent : consents person deed)
    (complicity : ∀ x y, consents x y → culpablyParticipates x y)
    : performs other deed ∧ culpablyParticipates person deed := ⟨othersAct, complicity person deed assent⟩

/-- ST Suppl. 2.5. Sorrow and contrition (reply 2). -/
theorem charitable_grief_can_have_a_wider_range_than_personal_contrition
    (E : Type)
    (neighborFault : E)
    (grievesOver directContrition personallyResponsible : E → Prop)
    (sympathy : grievesOver neighborFault)
    (alien : ¬ personallyResponsible neighborFault)
    (responsibility : ∀ x, directContrition x → personallyResponsible x)
    : ∃ x, grievesOver x ∧ ¬ directContrition x := ⟨neighborFault, sympathy, fun h => alien (responsibility neighborFault h)⟩

/-- ST Suppl. 2.6. The objection from an instant (objection 1). -/
theorem instantaneous_justification_cannot_include_serial_consideration_of_every_fault
    (E : Type)
    (instantOfJustification : E)
    (instantaneous recountsSerially : E → Prop)
    (oneMoment : instantaneous instantOfJustification)
    (temporalLimit : ∀ x, instantaneous x → ¬ recountsSerially x)
    : ¬ recountsSerially instantOfJustification := temporalLimit instantOfJustification oneMoment

/-- ST Suppl. 2.6. The common aversion of mortal sins (objection 2). -/
theorem one_shared_feature_would_make_a_single_general_contrition_sufficient_if_no_other_feature_mattered
    (E : Type)
    (actualFault sharesAversion coveredByGeneralAct : E → Prop)
    (commonRatio : ∀ x, actualFault x → sharesAversion x)
    (sufficiencyClaim : ∀ x, sharesAversion x → coveredByGeneralAct x)
    : ∀ x, actualFault x → coveredByGeneralAct x := fun x hx => sufficiencyClaim x (commonRatio x hx)

/-- ST Suppl. 2.6. One baptism and multiple faults (objection 3). -/
theorem the_baptism_analogy_needs_transfer_of_the_efficiency_of_one_baptism_to_one_general_act
    (E : Type)
    (fault : E)
    (includedInBaptism includedInGeneralContrition : E → Prop)
    (baptismalScope : includedInBaptism fault)
    (analogy : ∀ x, includedInBaptism x → includedInGeneralContrition x)
    : includedInGeneralContrition fault := analogy fault baptismalScope

/-- ST Suppl. 2.6. A medicine for a particular disease (contrary argument 1). -/
theorem a_remedy_specific_to_one_fault_does_not_on_that_ground_cover_a_distinct_fault
    (E F : Type)
    (remedy : E)
    (first second : F)
    (treats : E → F → Prop)
    (specificity : ∀ z, treats remedy z → z = first)
    (different : second ≠ first)
    : ¬ treats remedy second := fun h => different (specificity second h)

/-- ST Suppl. 2.6. The act that confession expresses (contrary argument 2). -/
theorem particular_confession_supports_particular_contrition_given_an_expression_rule
    (E : Type)
    (rememberedMortal confessParticularly contriteParticularly : E → Prop)
    (confession : ∀ x, rememberedMortal x → confessParticularly x)
    (expression : ∀ x, confessParticularly x → contriteParticularly x)
    : ∀ x, rememberedMortal x → contriteParticularly x := fun x hx => expression x (confession x hx)

/-- ST Suppl. 2.6. The ways in which aversion differs (reply 2). -/
theorem a_common_aversion_can_be_shared_by_faults_differing_in_their_causes
    (E F : Type)
    (first second : E)
    (cause : E → F)
    (aversion : E → Prop)
    (firstFault : aversion first)
    (secondFault : aversion second)
    (differentCauses : cause first ≠ cause second)
    : aversion first ∧ aversion second ∧ first ≠ second := ⟨firstFault, secondFault, fun h => differentCauses (congrArg cause h)⟩

/-- ST Suppl. 2.6. Different modes of drawing on Christ’s merit (reply 3). -/
theorem the_infinite_worth_of_christs_merit_does_not_eliminate_a_finite_agents_particular_contribution
    (E : Type)
    (baptism contrition : E)
    (drawsOnChristsMerit requiresOwnParticularAct : E → Prop)
    (baptismalPower : drawsOnChristsMerit baptism)
    (penitentialPower : drawsOnChristsMerit contrition)
    (oneBaptism : ¬ requiresOwnParticularAct baptism)
    (humanCooperation : requiresOwnParticularAct contrition)
    : (∃ x, drawsOnChristsMerit x ∧ ¬ requiresOwnParticularAct x) ∧ (∃ y, drawsOnChristsMerit y ∧ requiresOwnParticularAct y) := ⟨⟨baptism, baptismalPower, oneBaptism⟩, ⟨contrition, penitentialPower, humanCooperation⟩⟩

/-- Suppl. 2.6 ad 3, second solution, Leonine p. 6, lines 52–63.
    One generation removes every contrary to the new form. A healing
    considered as a particular alteration is directed to what it changes. -/
theorem generation_and_a_particular_alteration_have_different_scopes {A F : Type}
    (generation alteration : A) (f g : F) (contrary : F → Prop)
    (removes : A → F → Prop) (first : contrary f) (second : contrary g) (distinct : f ≠ g)
    (newForm : ∀ x, contrary x → removes generation x)
    (particular : ∀ x, removes alteration x → x = f) :
    removes generation f ∧ removes generation g ∧ ¬ removes alteration g ∧ generation ≠ alteration := by
  have removed := newForm g second
  have excluded := fun h => distinct (particular g h).symm
  exact ⟨newForm f first, removed, excluded, fun eq => excluded (eq ▸ removed)⟩

/-- The sacramental application in the same printed reply. The directed
    acts can prepare a single consummating act of contrition. -/
theorem one_regeneration_can_remove_all_faults_while_healing_addresses_each {A F : Type}
    (baptism : A) (fault : F → Prop) (removes addresses : A → F → Prop)
    (penitential : A → Prop) (repents confesses : F → Prop)
    (newLife : ∀ f, fault f → removes baptism f)
    (healed : ∀ f, fault f → ∃ a, penitential a ∧ removes a f)
    (specific : ∀ a f, penitential a → removes a f → addresses a f)
    (penance : ∀ a f, penitential a → addresses a f → repents f ∧ confesses f) :
    (∃ b, ∀ f, fault f → removes b f) ∧ ∀ f, fault f → repents f ∧ confesses f := by
  refine ⟨⟨baptism, newLife⟩, ?_⟩
  intro f hf
  obtain ⟨a, act, cleared⟩ := healed f hf
  exact penance a f act (specific a f act cleared)

end Aquinas.Supplement
