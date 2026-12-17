import Scholasticism.Aquinas.ManyContentsOfOneActOfUnderstanding

namespace Aquinas.Prima

/-- ST I. 58.3, arg. 1 Mediation and succession. -/
theorem if_every_case_of_knowing_one_thing_through_another_were_discursive_then_knowing_in_the_word_would_be_discursive
    (Kind : Type)
    (thing word : Kind)
    (through : Kind → Kind → Prop)
    (discursive : Kind → Prop)
    (known : through thing word)
    (proposed : ∀ x y, through x y → x ≠ y → discursive x)
    (other : thing ≠ word)
    : discursive thing ∧ ¬ (∀ x, ¬ discursive x) := by
  have k := proposed _ _ known other
  exact ⟨k,fun none => none _ k⟩

/-- ST I. 58.3, arg. 2 The lower knower’s capacity. -/
theorem superior_grasp_of_a_syllogisms_truth_transfers_the_achievement_without_necessarily_transferring_acquisition_from_ignorance
    (Kind : Type)
    (conclusion : Kind)
    (humanReaches higherReaches previouslyUnknown acquiredByInference : Kind → Prop)
    (human : humanReaches conclusion)
    (orderOfPower : ∀ x, humanReaches x → higherReaches x)
    (immediate : ¬ previouslyUnknown conclusion)
    (learning : ∀ x, acquiredByInference x → previouslyUnknown x)
    : higherReaches conclusion ∧ ¬ acquiredByInference conclusion ∧ ¬ (∀ x, higherReaches x → acquiredByInference x) := by
  have k := orderOfPower _ human
  have n := fun h => immediate (learning _ h)
  exact ⟨k,n,fun all => n (all _ k)⟩

/-- ST I. 58.3, arg. 3 The Isidorean and Aristotelian premises. -/
theorem the_argument_from_experience_depends_on_identifying_every_experiential_knowledge_with_the_acquisition_of_a_universal_from_repeated_memories
    (Kind : Type)
    (event : Kind)
    (experienced acquiredFromMemories discursivelyLearned : Kind → Prop)
    (isidore : experienced event)
    (uniformSense : ∀ x, experienced x → acquiredFromMemories x)
    (stages : ∀ x, acquiredFromMemories x → discursivelyLearned x)
    : discursivelyLearned event ∧ (∃ x, experienced x ∧ acquiredFromMemories x) := by
  have m := uniformSense _ isidore
  exact ⟨stages _ m,event,isidore,m⟩

/-- ST I. 58.3, s. c. The two exclusions in Divine Names VII. -/
theorem a_direct_disclosure_of_a_divine_truth_can_exclude_assembling_scattered_premises_and_progressing_from_a_common_account_to_its_application
    (Kind : Type)
    (truth : Kind)
    (alreadyPresent assembled inferredFromCommon unknownAtStart : Kind → Prop)
    (illumination : alreadyPresent truth)
    (direct : ∀ x, alreadyPresent x → ¬ unknownAtStart x)
    (gathering : ∀ x, assembled x → unknownAtStart x)
    (descent : ∀ x, inferredFromCommon x → unknownAtStart x)
    : ¬ assembled truth ∧ ¬ inferredFromCommon truth := by
  have n := direct _ illumination
  exact ⟨fun h => n (gathering _ h),fun h => n (descent _ h)⟩

/-- ST I. 58.3, co. A finite chain of consequences. -/
theorem grasping_the_first_principle_and_immediately_recognizing_each_valid_step_in_its_scope_covers_every_finite_stage_of_a_chain
    (Kind : Type)
    (stepTerm : Nat → Kind)
    (validStep : Kind → Kind → Prop)
    (seenAtFirst : Kind → Prop)
    (initial : seenAtFirst (stepTerm 0))
    (chain : ∀ n, validStep (stepTerm n) (stepTerm (n + 1)))
    (insight : ∀ x y, seenAtFirst x → validStep x y → seenAtFirst y)
    : ∀ n, seenAtFirst (stepTerm n) := by
  intro n
  induction n with
  | zero => exact initial
  | succ n ih => exact insight _ _ ih (chain n)

/-- ST I. 58.3, co. The natural intellectual light and a learner. -/
theorem a_conclusion_seen_in_its_principle_can_be_logically_dependent_without_becoming_known_later
    (Kind : Type)
    (result : Kind)
    (follows seenInPrinciple unknownUntilInference humanLearnsLater : Kind → Prop)
    (entailment : follows result)
    (insight : ∀ p, follows p → seenInPrinciple p)
    (immediate : ∀ p, seenInPrinciple p → ¬ unknownUntilInference p)
    (learner : humanLearnsLater result)
    : (seenInPrinciple result ∧ humanLearnsLater result) ∧ ¬ unknownUntilInference result := by
  have n := principles_contain_conclusions_without_acquisition_by_discourse Kind follows seenInPrinciple unknownUntilInference insight immediate result entailment
  exact ⟨⟨insight _ entailment,learner⟩,n⟩

/-- ST I. 58.3, ad 1 The mirror comparison. -/
theorem seeing_a_reflected_thing_at_the_same_time_as_its_image_excludes_the_strictly_later_stage_required_for_discourse
    (Kind : Type)
    (image thing : Kind)
    (timeSeen : Kind → Nat)
    (through : Kind → Kind → Prop)
    (reflection : through thing image)
    (together : timeSeen thing = timeSeen image)
    : through thing image ∧ ¬ (timeSeen image < timeSeen thing) := by
  exact ⟨reflection,by omega⟩

/-- ST I. 58.3, ad 2 Knowing a syllogism. -/
theorem validity_of_a_syllogism_and_a_knowers_prior_possession_of_its_conclusion_are_jointly_consistent
    (premise conclusion beforehand newlyLearned : Prop)
    (major : premise → conclusion)
    (minor : premise)
    (insight : beforehand)
    (learning : newlyLearned → ¬ beforehand)
    : (conclusion ∧ beforehand) ∧ ¬ newlyLearned := by
  exact ⟨⟨major minor,insight⟩,fun h => learning h insight⟩

/-- ST I. 58.3, ad 3 In what sense a spirit has experience. -/
theorem experience_of_a_present_fact_and_reception_of_another_through_a_holy_angel_leave_open_nondiscursive_knowledge_of_the_present_fact
    (Person Kind : Type)
    (holy fallen : Person)
    (observed reported : Kind)
    (experienced knows instructed : Person → Kind → Prop)
    (goodWill : Person → Prop)
    (communicates : Person → Person → Kind → Prop)
    (learnedByInduction : Person → Kind → Prop)
    (observation : experienced fallen observed)
    (learning : ∀ a f, experienced a f → knows a f)
    (loss : ¬ goodWill fallen)
    (faithful : goodWill holy)
    (source : instructed holy reported)
    (transmission : communicates holy fallen reported)
    (teaching : ∀ h a f, instructed h f → communicates h a f → knows a f)
    (differentRoute : ¬ communicates holy fallen observed)
    (direct : ¬ learnedByInduction fallen observed)
    : (knows fallen observed ∧ knows fallen reported ∧ observed ≠ reported) ∧ ¬ (∀ f, experienced fallen f → learnedByInduction fallen f) := by
  have k := Lombard.a_truth_known_by_experience_and_a_truth_disclosed_by_a_holy_angel_need_not_be_known_in_the_same_way holy fallen observed reported experienced knows instructed goodWill communicates observation learning loss faithful source transmission teaching differentRoute
  exact ⟨⟨k.1.1,k.1.2.1,k.1.2.2.2⟩,fun all => direct (all _ observation)⟩

end Aquinas.Prima
