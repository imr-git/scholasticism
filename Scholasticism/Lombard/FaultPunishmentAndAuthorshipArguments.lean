import Scholasticism.Lombard.FirstEvilAndPrivationArguments
namespace Lombard

/-- II.36.1–3. SCTA pl-l2d36c1-d1e108, pl-l2d36c1-d1e111, pl-l2d36c1-d1e116, pl-l2d36c1-d1e123, pl-l2d36c3-d1e108, pl-l2d36c3-d1e113, pl-l2d36c3-d1e116, pl-l2d36c3-d1e120. Opposite relational roles of one intermediate fault refer to different faults. -/
theorem a_middle_fault_can_be_penal_for_one_fault_and_causal_for_another {Fault : Type}
    (first middle last : Fault)
    (time : Fault → Nat)
    (leads penaltyOf : Fault → Fault → Prop)
    (chain : leads first middle ∧ leads middle last)
    (sequence : ∀ x y, leads x y → time x < time y)
    (penalty : ∀ x y, leads x y → penaltyOf y x) :
    (penaltyOf middle first ∧ leads middle last) ∧ first ≠ last := by
  have left := sequence first middle chain.1
  have right := sequence middle last chain.2
  refine ⟨⟨penalty first middle chain.1, chain.2⟩, ?_⟩
  intro same
  subst last
  omega

/-- II.36.2–4. SCTA pl-l2d36c2-d1e108, pl-l2d36c2-d1e111, pl-l2d36c2-d1e114, pl-l2d36c3-d1e108, pl-l2d36c4-d1e108, pl-l2d36c4-d1e111. The loss inherent in a first fault and punishment for a preceding fault differ. -/
theorem a_first_fault_can_harm_its_agent_without_being_a_penalty_for_an_earlier_fault {Act : Type}
    (first : Act)
    (sin harms penalForFault : Act → Prop)
    (earlier : Act → Act → Prop)
    (firstFault : sin first)
    (damage : ∀ a, sin a → harms a)
    (initial : ∀ a, sin a → ¬ earlier a first)
    (antecedent : ∀ a, penalForFault a → ∃ b, sin b ∧ earlier b a) :
    harms first ∧ ¬ penalForFault first := by
  exact ⟨damage first firstFault, first_sin_cannot_punish_an_earlier_sin first sin penalForFault earlier initial antecedent⟩

/-- II.36.6 §§1–2. SCTA pl-l2d36c6-d1e108, pl-l2d36c6-d1e111. The syllogism about cupidity establishes passion, while fault requires disordered affection. -/
theorem a_disordered_passion_can_be_both_suffered_and_culpable_in_different_respects {Affection : Type}
    (greed : Affection)
    (cupidity disturbance suffered disordered culpable : Affection → Prop)
    (desire : cupidity greed)
    (upset : ∀ a, cupidity a → disturbance a)
    (passion : ∀ a, disturbance a → suffered a)
    (vicious : disordered greed)
    (fault : ∀ a, disordered a → culpable a) :
    suffered greed ∧ culpable greed := by
  exact ⟨passion greed (upset greed desire), fault greed vicious⟩

/-- II.37.1 §§1–5 and 2 §§1–3, conditional on the reported second school. SCTA pl-l2d37c1-d1e108, pl-l2d37c1-d1e111, pl-l2d37c1-d1e118, pl-l2d37c1-d1e121, pl-l2d37c1-d1e126, pl-l2d37c1-d1e129, pl-l2d37c1-d1e139, pl-l2d37c2-d1e108, pl-l2d37c2-d1e111. A rule about substantial natures cannot simply be re-read as quantifying all acts. -/
theorem a_principle_about_created_natures_does_not_without_a_further_premise_cover_every_act {Reality : Type}
    (fault : Reality)
    (substance act fromGod : Reality → Prop)
    (origin : ∀ x, substance x → fromGod x)
    (exercise : act fault)
    (excluded : ¬ fromGod fault) :
    ¬ substance fault ∧ ¬ (∀ x, act x → fromGod x) := by
  exact ⟨fun nature => excluded (origin fault nature), fun rule => excluded (rule fault exercise)⟩

/-- II.37.2 §§4–5. SCTA pl-l2d37c2-d1e123, pl-l2d37c2-d1e126, pl-l2d37c2-d1e131. Scriptural language about creating evils of punishment is reconciled with denial of divine authorship of fault. -/
theorem the_penalty_of_death_does_not_make_its_judge_author_of_the_deserving_fault {Event : Type}
    (death fault : Event)
    (ordains culpable penalty : Event → Prop)
    (judgmentOfDeath : ordains death)
    (penal : penalty death)
    (sin : culpable fault)
    (innocent : ∀ x, culpable x → ¬ ordains x) :
    (ordains death ∧ penalty death) ∧ (death ≠ fault ∧ ¬ ordains fault) := by
  have excluded := innocent fault sin
  exact ⟨⟨judgmentOfDeath, penal⟩, fun same => excluded (same ▸ judgmentOfDeath), excluded⟩

/-- II.37, SCTA pl-l2d37c1-d1e132. Apply I.46’s privative account to the good created subject and the fault by which it becomes worse. -/
theorem a_created_subject_and_its_defect_have_distinct_authorship_under_the_privative_reading {Aspect : Type}
    (subject disorder : Aspect)
    (madeByGod positive lacksDueGood : Aspect → Prop)
    (creation : madeByGod subject)
    (produces : ∀ x, madeByGod x → positive x)
    (defect : lacksDueGood disorder)
    (privation : ∀ x, lacksDueGood x → ¬ positive x) :
    ∃ x y, x ≠ y ∧ madeByGod x ∧ ¬ madeByGod y := by
  obtain ⟨different, unauthored⟩ := a_defection_due_to_lack_is_not_a_positive_nature_produced_by_the_creator subject disorder madeByGod positive lacksDueGood creation produces defect privation
  exact ⟨subject, disorder, different, creation, unauthored⟩

/-- II.36 c.5. The cited argument considers the ways an unjust external dominion could impose human distress. SCTA pl-l2d36c5-d1e111. -/
theorem the_argument_for_a_just_penalty_excludes_both_concealment_and_overpowering_god {Penalty : Type}
    (distress : Penalty)
    (unjust hiddenFromGod imposedAgainstPower : Penalty → Prop)
    (alternatives : ∀ p, unjust p → hiddenFromGod p ∨ imposedAgainstPower p)
    (knowledge : ¬ hiddenFromGod distress)
    (power : ¬ imposedAgainstPower distress) :
    ¬ unjust distress := by
  intro injustice
  exact (alternatives distress injustice).elim knowledge power

/-- II.37 c.1 §5. The reported school combines two Augustinian readings, one existential and one about authorship. SCTA pl-l2d37c1-d1e139, pl-l2d37c1-d1e142, pl-l2d37c1-d1e145. -/
theorem the_second_school_infers_a_fault_not_authored_by_god_from_the_prophets_distinction_of_person_and_fault {Act Person : Type}
    (injures : Act → Person → Prop)
    (attributedToGod : Act → Prop)
    (propheticWitness : ∃ a p, injures a p)
    (goodAuthor : ∀ a, attributedToGod a → ∀ p, ¬ injures a p) :
    (∃ a p, injures a p ∧ ¬ attributedToGod a) ∧ ¬ (∀ a, attributedToGod a) := by
  obtain ⟨act, person, fault⟩ := propheticWitness
  have excluded : ¬ attributedToGod act := fun author => goodAuthor act author person fault
  exact ⟨⟨act, person, fault, excluded⟩, fun every => excluded (every act)⟩

/-- II.37 c.1 §2. The school gives the word nothing a privative reading while acknowledging the occurrence of sinful willing. SCTA pl-l2d37c1-d1e111, pl-l2d37c1-d1e114, pl-l2d37c1-d1e118. -/
theorem calling_sin_nothing_for_its_separation_from_the_good_does_not_deny_the_sinners_act {Act Person : Type}
    (wrong : Act)
    (agent : Person)
    (occurs calledNothing : Act → Prop)
    (estranges : Act → Person → Prop)
    (will : occurs wrong)
    (departure : estranges wrong agent)
    (reading : ∀ a p, estranges a p → calledNothing a) :
    calledNothing wrong ∧ ¬ (∀ a, calledNothing a → ¬ occurs a) := by
  have described := reading wrong agent departure
  exact ⟨described, fun absolute => absolute wrong described will⟩

/-- II.36 c.2 §4. Augustine counts sin among the things foreknown but not performed by God. SCTA pl-l2d36c2-d1e120. -/
theorem predestination_of_divine_works_does_not_exhaust_foreknowledge_of_sins_and_their_judgment {Aspect : Type}
    (fault penalty : Aspect)
    (foreknown predestined divineWork : Aspect → Prop)
    (knowledge : foreknown fault)
    (sin : ¬ divineWork fault)
    (judgment : divineWork penalty)
    (decree : ∀ x, predestined x → divineWork x) :
    ¬ predestined fault ∧ fault ≠ penalty ∧ ¬ (∀ x, foreknown x → predestined x) := by
  have excluded : ¬ predestined fault := fun h => sin (decree fault h)
  exact ⟨excluded, fun same => sin (same ▸ judgment), fun coincide => excluded (coincide fault knowledge)⟩

/-- II.36. The party’s final distinctions separate the act’s reality, its kind of work, and its cause and aim. SCTA pl-l2d36c6-d1e126. -/
theorem a_work_good_in_its_kind_can_frustrate_the_criterion_for_complete_moral_goodness {Act : Type}
    (feeding : Act)
    (positive mercifulKind goodEnd entirelyGood : Act → Prop)
    (being : positive feeding)
    (kind : mercifulKind feeding)
    (corruptAim : ¬ goodEnd feeding)
    (criterion : ∀ a, entirelyGood a → goodEnd a) :
    (positive feeding ∧ mercifulKind feeding ∧ ¬ entirelyGood feeding) ∧ ¬ (∀ a, mercifulKind a → entirelyGood a) := by
  have imperfect : ¬ entirelyGood feeding := fun h => corruptAim (criterion feeding h)
  exact ⟨⟨being, kind, imperfect⟩, fun sufficientKind => imperfect (sufficientKind feeding kind)⟩

/-- II.36. Jerome’s rejection of the inability to avoid sin and Augustine’s mention of necessary faults are reconciled under two expressly alternative restrictions: the class of fault, or the state of human freedom. SCTA pl-l2d36c6-d1e123. -/
theorem an_unavoidable_fault_and_an_individually_avoidable_command_conflict_only_if_the_scope_is_shared {State Fault : Type}
    (fallen original : State)
    (fault : Fault)
    (avoidable : State → Fault → Prop)
    (mortal : Fault → Prop)
    (necessary : ¬ avoidable fallen fault) :
    (¬ (∀ x, avoidable fallen x)) ∧ ((∀ x, mortal x → avoidable fallen x) → ¬ mortal fault) ∧ ((∀ x, avoidable original x) → original ≠ fallen) := by
  refine ⟨fun all => necessary (all fault), ?_, ?_⟩
  · intro mortalAvoidable grave
    exact necessary (mortalAvoidable fault grave)
  · intro earlier same
    exact necessary (same ▸ earlier fault)

/-- II.36. The Master places Augustine’s gloss on the falling fire before the distinction of punishments. In Psalm 57.19 Augustine uses Matthew 5:45 to exclude the bodily sun as the light hidden by such a fire. SCTA pl-l2d36c1-d1e111. -/
theorem the_sun_common_to_good_and_bad_cannot_be_the_light_lost_through_the_fire_of_disordered_desire {Light Person : Type}
    (sun truth : Light)
    (just unjust : Person)
    (sees : Person → Light → Prop)
    (knowsJustice : Person → Prop)
    (common : sees just sun ∧ sees unjust sun)
    (blind : ¬ knowsJustice unjust)
    (meaning : ∀ p, sees p truth → knowsJustice p) :
    (sun ≠ truth ∧ sees unjust sun ∧ ¬ sees unjust truth) ∧ ¬ (∀ p, sees p sun → sees p truth) := by
  have darkness := fun h => blind (meaning unjust h)
  exact ⟨⟨(fun same => darkness (same ▸ common.2)),common.2,darkness⟩,fun all => darkness (all unjust common.2)⟩

/-- II.36. Gregory’s example takes the unjust desire for another’s property, the theft of that property and the perjury intended to conceal the theft. The middle term has different relations in opposite directions. SCTA pl-l2d36c1-d1e116. -/
theorem the_middle_fault_in_gregorys_example_answers_different_questions_about_its_antecedent_and_its_concealment {Fault : Type}
    (desire theft perjury : Fault)
    (time : Fault → Nat)
    (leads penaltyOf conceals : Fault → Fault → Prop)
    (chain : leads desire theft ∧ leads theft perjury)
    (sequence : ∀ x y, leads x y → time x < time y)
    (retribution : ∀ x y, leads x y → penaltyOf y x)
    (concealment : conceals perjury theft) :
    ((penaltyOf theft desire ∧ leads theft perjury) ∧ (conceals perjury theft ∧ desire ≠ perjury)) ∧ ¬ leads theft desire ∧ ¬ leads perjury theft := by
  have middle := a_middle_fault_can_be_penal_for_one_fault_and_causal_for_another desire theft perjury time leads penaltyOf chain sequence retribution
  have first := sequence desire theft chain.1
  have subsequent := sequence theft perjury chain.2
  exact ⟨⟨middle.1,concealment,middle.2⟩,(fun h => Nat.lt_asymm first (sequence theft desire h)),fun h => Nat.lt_asymm subsequent (sequence perjury theft h)⟩

/-- II.36. In the first answer to the objection, the fire causes the suffering and a fault brings about loss in a good nature. The word for punishment can be applied by causal attribution without making the fault itself the just effect. SCTA pl-l2d36c2-d1e114. -/
theorem the_fire_its_action_and_the_suffering_it_produces_distinguish_three_roles_in_the_reported_account_of_punishment {Item : Type}
    (fire suffering fault corruption : Item)
    (bringsAbout : Item → Item → Prop)
    (justPenalty fromGod : Item → Prop)
    (fireEffect : bringsAbout fire suffering)
    (material : bringsAbout fault corruption)
    (penal : justPenalty suffering ∧ justPenalty corruption)
    (justice : ∀ p, justPenalty p → fromGod p)
    (wrong : ¬ fromGod fault)
    (irreflexive : ∀ x, ¬ bringsAbout x x) :
    (fire ≠ suffering ∧ fault ≠ corruption) ∧ (fromGod corruption ∧ ¬ justPenalty fault) ∧ ¬ (∀ x y, bringsAbout x y → fromGod y → fromGod x) := by
  have effect := justice corruption penal.2
  have different : fire ≠ suffering := fun same => irreflexive suffering (same ▸ fireEffect)
  have roles : fault ≠ corruption := fun same => wrong (same ▸ effect)
  exact ⟨⟨different,roles⟩,⟨effect,fun h => wrong (justice fault h)⟩,fun transfer => wrong (transfer fault corruption material effect)⟩

/-- II.36. Gregory Moralia XXV.9.3 places 1 Thessalonians 2:16, Revelation 22:11 and Psalm 68 together under permission: time given for repentance can be turned to further wrongdoing by its recipient. SCTA pl-l2d36c1-d1e120. -/
theorem time_granted_for_repentance_can_be_used_to_accumulate_faults_without_making_the_giver_the_agent_of_their_misuse {Agent Event : Type}
    (giver recipient : Agent)
    (interval abuse : Event)
    (gives performs : Agent → Event → Prop)
    (uses : Agent → Event → Event → Prop)
    (grant : gives giver interval)
    (misuse : uses recipient interval abuse)
    (agency : ∀ a t x, uses a t x → performs a x)
    (permission : ¬ performs giver abuse) :
    (performs recipient abuse ∧ giver ≠ recipient) ∧ (∃ t, gives giver t ∧ uses recipient t abuse) ∧ ¬ (∀ a b t x, gives a t → uses b t x → performs a x) := by
  have act := agency recipient interval abuse misuse
  exact ⟨⟨act,(fun same => permission (same ▸ act))⟩,⟨interval,grant,misuse⟩,fun transfer => permission (transfer giver recipient interval abuse grant misuse)⟩

end Lombard
