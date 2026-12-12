import Scholasticism.Aquinas.ParticipationAndAttainment
import Scholasticism.Aquinas.DefectsOfIntegrityAndDefectsInVoluntaryAction

namespace Aquinas.Prima

/-- ST I. 48.6, arg. 1 Does the consequence always outweigh its antecedent. -/
theorem the_structural_analogy_of_merit_and_reward_with_fault_and_penalty_needs_a_shared_ranking_of_their_ends
    (Kind : Type)
    (merit reward fault penalty : Kind)
    (follows higher : Kind → Kind → Prop)
    (sequences : follows reward merit ∧ follows penalty fault)
    (transfer : ∀ x y, follows x y → higher x y)
    : higher reward merit ∧ higher penalty fault := ⟨transfer _ _ sequences.1,transfer _ _ sequences.2⟩

/-- ST I. 48.6, arg. 2 The good of the agent and the good of the act. -/
theorem a_comparison_of_substances_with_operations_yields_the_proposed_order_only_if_the_goods_lost_are_ranked_that_way
    (Kind : Type)
    (fault penalty : Kind)
    (harmTo score : Kind → Nat)
    (targets : harmTo fault < harmTo penalty)
    (measure : ∀ x y, harmTo x < harmTo y → score x < score y)
    : score fault < score penalty ∧ ¬ (score penalty ≤ score fault) := by
  have h := measure _ _ targets
  exact ⟨h,Nat.not_le_of_lt h⟩

/-- ST I. 48.6, arg. 3 The loss of the divine vision. -/
theorem treating_only_penalty_as_loss_of_the_end_and_only_fault_as_loss_of_order_would_make_the_two_losses_exclusive
    (Kind : Type)
    (fault penalty : Kind)
    (losesEnd losesOrder : Kind → Prop)
    (allocation : (losesEnd penalty ∧ ¬ losesOrder penalty) ∧ (losesOrder fault ∧ ¬ losesEnd fault))
    : penalty ≠ fault ∧ ¬ (losesEnd penalty → losesOrder penalty) := by
  have d : penalty ≠ fault := fun e => allocation.2.2 (e ▸ allocation.1.1)
  exact ⟨d,fun h => allocation.1.2 (h allocation.1.1)⟩

/-- ST I. 48.6, s. c. The practical comparison used in the contrary argument. -/
theorem a_penalty_chosen_as_a_lesser_loss_to_avert_fault_places_the_avoided_fault_higher_in_the_comparison
    (Kind : Type)
    (fault penalty : Kind)
    (acceptedToAvert : Kind → Kind → Prop)
    (gravity : Kind → Nat)
    (policy : acceptedToAvert penalty fault)
    (reason : ∀ x y, acceptedToAvert x y → gravity x < gravity y)
    : gravity penalty < gravity fault ∧ penalty ≠ fault := by
  have h := reason _ _ policy
  exact ⟨h,fun e => Nat.ne_of_lt h (congrArg gravity e)⟩

/-- ST I. 48.6, co. The grammarian who deliberately speaks badly. -/
theorem knowledge_of_grammar_can_persist_while_a_speaker_voluntarily_uses_it_badly
    (Person : Type)
    (speaker sufferer : Person)
    (skilled speaksWell misuses suffers : Person → Prop)
    (grammar : skilled speaker ∧ ¬ speaksWell speaker)
    (choice : misuses speaker)
    (penalty : suffers sufferer ∧ ¬ misuses sufferer)
    : (skilled speaker ∧ misuses speaker) ∧ (¬ (∀ p, skilled p → speaksWell p) ∧ ¬ (∀ p, suffers p → misuses p)) := ⟨⟨grammar.1,choice⟩,fun rule => grammar.2 (rule _ grammar.1),fun rule => penalty.2 (rule _ penalty.1)⟩

/-- ST I. 48.6, co. What deprivation of glory removes. -/
theorem loss_of_a_creatures_attainment_of_the_uncreated_good_does_not_remove_or_change_that_good
    (Kind : Type)
    (god target enjoyment : Kind)
    (supreme : Kind → Prop)
    (enjoys : Kind → Kind → Prop)
    (retainedByCreature : Kind → Prop)
    (divine : supreme god)
    (objective : supreme target)
    (unique : ∀ x y, supreme x → supreme y → x = y)
    (attainment : enjoys enjoyment target)
    (distinct : enjoyment ≠ god)
    (loss : ¬ retainedByCreature enjoyment)
    : (target = god ∧ supreme target) ∧ ((¬ retainedByCreature enjoyment ∧ enjoyment ≠ target) ∧ ¬ supreme enjoyment) := by
  have x := Aquinas.ParticipationAndAttainment.the_unique_supreme_object_can_be_attained_by_a_distinct_good god target enjoyment supreme enjoys divine objective unique attainment distinct
  exact ⟨⟨x.1,objective⟩,⟨loss,fun e => distinct (e.trans x.1)⟩,x.2.2⟩

/-- ST I. 48.6, co. The second reason for the ordering. -/
theorem a_justly_imposed_loss_and_a_disordered_willing_have_different_relations_to_the_divine_good
    (Kind : Type)
    (fault penalty : Kind)
    (directlyOpposes losesParticipation justlyImposed : Kind → Prop)
    (gravity : Kind → Nat)
    (moral : directlyOpposes fault)
    (suffered : losesParticipation penalty ∧ justlyImposed penalty)
    (contrast : ∀ x, justlyImposed x → ¬ directlyOpposes x)
    (priority : ∀ x y, directlyOpposes x → losesParticipation y → ¬ directlyOpposes y → gravity y < gravity x)
    : (directlyOpposes fault ∧ ¬ directlyOpposes penalty) ∧ gravity penalty < gravity fault := by
  have no := contrast _ suffered.2
  exact ⟨⟨moral,no⟩,priority _ _ moral suffered.1 no⟩

/-- ST I. 48.6, ad 1 Sequence and purpose run in different directions. -/
theorem a_penalty_that_follows_fault_need_not_be_the_end_for_which_the_fault_was_chosen
    (Kind : Type)
    (fault penalty : Kind)
    (follows intendedFor averts : Kind → Kind → Prop)
    (sequence : follows penalty fault)
    (purpose : ¬ intendedFor fault penalty ∧ averts penalty fault)
    : (follows penalty fault ∧ averts penalty fault) ∧ ¬ (∀ x y, follows y x → intendedFor x y) := ⟨⟨sequence,purpose.2⟩,fun rule => purpose.1 (rule _ _ sequence)⟩

/-- ST I. 48.6, ad 2 First and second actuality in one agent. -/
theorem a_subjects_completed_good_use_may_be_a_higher_perfection_of_that_subject_than_possessing_its_capacity
    (Kind : Type)
    (capacity operation : Kind)
    (perfectsAgent : Kind → Prop)
    (rank : Kind → Nat)
    (perfections : perfectsAgent capacity ∧ perfectsAgent operation)
    (culmination : rank capacity < rank operation)
    : (perfectsAgent capacity ∧ perfectsAgent operation) ∧ (operation ≠ capacity ∧ ¬ (rank operation ≤ rank capacity)) := by
  exact ⟨perfections,fun e => Nat.ne_of_lt culmination (congrArg rank e.symm),Nat.not_le_of_lt culmination⟩

/-- ST I. 48.6, ad 3 Two bearers of loss in relation to one end. -/
theorem one_can_be_deprived_of_attaining_an_end_and_also_of_the_order_of_an_act_directed_to_it
    (Person Kind : Type)
    (sufferer : Person)
    (act goal : Kind)
    (withdrawnFrom removedOrientation : Person → Kind → Prop)
    (dueEnd seeks : Kind → Kind → Prop)
    (suffering : withdrawnFrom sufferer goal ∧ removedOrientation sufferer goal)
    (fault : dueEnd act goal ∧ ¬ seeks act goal)
    : ((withdrawnFrom sufferer goal ∧ removedOrientation sufferer goal) ∧ (dueEnd act goal ∧ ¬ seeks act goal)) ∧ ¬ (∀ p e, withdrawnFrom p e → ¬ removedOrientation p e) := ⟨⟨suffering,fault⟩,fun rule => rule _ _ suffering.1 suffering.2⟩

end Aquinas.Prima
