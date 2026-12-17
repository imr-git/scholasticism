import Scholasticism.Aquinas.EqualPowerAndTheOriginOfItsExercise

namespace Aquinas.Prima

/-- ST I. 43.1, arg. 1 Is the one sent necessarily inferior. -/
theorem ranking_every_sender_above_the_one_sent_would_exclude_sending_among_equal_persons
    (Person : Type)
    (divine : Person → Prop)
    (sends : Person → Person → Prop)
    (degree : Person → Nat)
    (equals : ∀ p q, divine p → divine q → degree p = degree q)
    (ranking : ∀ p q, sends p q → degree q < degree p)
    : ¬ (∃ p q, divine p ∧ divine q ∧ sends p q) := by
  rintro ⟨p,q,f,s,h⟩
  exact (Nat.ne_of_lt (ranking _ _ h)) (equals _ _ s f)

/-- ST I. 43.1, arg. 2 Separation and the scope of a bodily image. -/
theorem transferring_the_spatial_sense_of_sending_to_an_inseparable_pair_excludes_the_mission
    (Person : Type)
    (father son : Person)
    (sentBy locallyRemoved separable : Person → Person → Prop)
    (extension : ∀ p q, sentBy p q → locallyRemoved p q)
    (localRule : ∀ p q, locallyRemoved p q → separable p q)
    (hilary : ¬ separable son father)
    : ¬ locallyRemoved son father ∧ ¬ sentBy son father := by
  have no := fun localMove => hilary (localRule _ _ localMove)
  exact ⟨no,fun h => no (extension _ _ h)⟩

/-- ST I. 43.1, arg. 2 What Jerome was explaining. -/
theorem jeromes_argument_from_the_sending_of_wrath_concerns_what_god_has_by_nature
    (Kind : Type)
    (wrath : Kind)
    (saidToBeSent provoked inseparable intrinsic : Kind → Prop)
    (exodus : saidToBeSent wrath)
    (fault : provoked wrath)
    (analogy : ∀ x, saidToBeSent x → ¬ inseparable x)
    (nature : ∀ x, intrinsic x → inseparable x)
    : (provoked wrath ∧ ¬ intrinsic wrath) ∧ ¬ (∀ x, saidToBeSent x → intrinsic x) := by
  have excl := fun h => analogy _ exodus (nature _ h)
  exact ⟨⟨fault,excl⟩,fun general => excl (general _ exodus)⟩

/-- ST I. 43.1, arg. 3 The destination of a local journey. -/
theorem omnipresence_excludes_any_destination_that_a_spatial_mission_requires_to_have_been_unoccupied
    (Kind : Type)
    (presentBefore arrives sentThere : Kind → Prop)
    (everywhere : ∀ d, presentBefore d)
    (spatial : ∀ d, arrives d → ¬ presentBefore d)
    (reading : ∀ d, sentThere d → arrives d)
    : (∀ d, ¬ arrives d) ∧ ¬ (∃ d, sentThere d) := by
  have no := fun d => Lombard.an_omnipresent_persons_mission_cannot_be_arrival_at_a_previously_unoccupied_place d presentBefore arrives everywhere spatial
  exact ⟨no,fun ⟨d,h⟩ => no d (reading _ h)⟩

/-- ST I. 43.1, s. c. The Father who sent me. -/
theorem the_fathers_sending_in_john_and_his_presence_with_the_son_refute_total_separation
    (Person : Type)
    (father son : Person)
    (sends accompanies : Person → Person → Prop)
    (alone : Person → Prop)
    (testimony : sends father son ∧ accompanies father son)
    (company : ∀ p q, accompanies p q → ¬ alone q)
    : (∃ p q, sends p q ∧ accompanies p q) ∧ ¬ (∀ p q, sends p q → alone q) := ⟨⟨father,son,testimony⟩,fun rule => company _ _ testimony.2 (rule _ _ testimony.1)⟩

/-- ST I. 43.1, co. Three possible relations to the sender. -/
theorem the_trees_flower_and_the_counsellors_king_exhibit_different_relations_to_a_sender
    (Person : Type)
    (master servant adviser king tree flower : Person)
    (commands advises originates sends : Person → Person → Prop)
    (examples : commands master servant ∧ advises adviser king ∧ originates tree flower)
    (modes : ∀ p q, (commands p q ∨ advises p q ∨ originates p q) → sends p q)
    (limit : ¬ commands tree flower)
    : (sends master servant ∧ sends adviser king ∧ sends tree flower) ∧ ¬ (∀ p q, sends p q → commands p q) := by
  have h := modes _ _ (Or.inr (Or.inr examples.2.2))
  exact ⟨⟨modes _ _ (Or.inl examples.1),modes _ _ (Or.inr (Or.inl examples.2.1)),h⟩,fun all => limit (all _ _ h)⟩

/-- ST I. 43.1, co. The origin and the temporal terminus. -/
theorem personal_origin_and_new_visibility_are_jointly_sufficient_at_a_destination_already_occupied
    (Person Kind : Type)
    (father son : Person)
    (world : Kind)
    (origin : Person → Person → Prop)
    (wasThere visibleBefore visibleNow : Person → Kind → Prop)
    (mission : Person → Person → Kind → Prop)
    (birth : origin son father)
    (john : wasThere son world)
    (incarnation : ¬ visibleBefore son world ∧ visibleNow son world)
    (criterion : ∀ p q d, origin p q → ¬ visibleBefore p d → visibleNow p d → mission q p d)
    : (mission father son world ∧ wasThere son world) ∧ ¬ (∀ p q d, mission p q d → ¬ wasThere q d) := by
  have sent := criterion _ _ _ birth incarnation.1 incarnation.2
  exact ⟨⟨sent,john⟩,fun all => all _ _ _ sent john⟩

/-- ST I. 43.1, ad 1 Which relations of sending imply superiority. -/
theorem inequality_in_command_or_advice_cannot_be_transferred_to_every_mission_by_origin
    (Person Kind : Type)
    (father son : Person)
    (mission actsByCommand actsByAdvice : Person → Person → Prop)
    (nature : Person → Kind)
    (higherAuthority wiser : Person → Person → Prop)
    (sending : mission father son)
    (one : nature father = nature son)
    (commandRank : ∀ p q, actsByCommand p q → higherAuthority p q)
    (counselRank : ∀ p q, actsByAdvice p q → wiser p q)
    : ((∀ p q, actsByCommand p q → higherAuthority p q) ∧ (∀ p q, actsByAdvice p q → wiser p q)) ∧ ¬ (∀ p q, mission p q → nature p ≠ nature q) := ⟨⟨commandRank,counselRank⟩,Lombard.a_mission_can_manifest_origin_without_inferior_nature father son mission nature sending one⟩

/-- ST I. 43.1, ad 2 No separation through a change of place. -/
theorem unchanged_presence_before_and_after_the_mission_excludes_both_departure_and_first_local_arrival
    (Person Kind : Type)
    (father son : Person)
    (before after leaves arrives : Kind → Prop)
    (fromPerson : Person → Person → Prop)
    (birth : fromPerson son father)
    (noSelf : ∀ p, ¬ fromPerson p p)
    (continued : ∀ d, before d ∧ after d)
    (loss : ∀ d, leaves d → ¬ after d)
    (novel : ∀ d, arrives d → ¬ before d)
    : (son ≠ father ∧ fromPerson son father) ∧ (∀ d, ¬ leaves d ∧ ¬ arrives d) := by
  exact ⟨⟨fun e => noSelf _ (e ▸ birth),birth⟩,fun d => ⟨fun h => loss _ h (continued d).2,fun h => novel _ h (continued d).1⟩⟩

/-- ST I. 43.1, ad 3 The spatial premise isolated. -/
theorem new_manifestation_in_a_place_of_antecedent_presence_refutes_the_local_motion_rule
    (Kind : Type)
    (world : Kind)
    (antecedent localArrival nowVisible : Kind → Prop)
    (given : antecedent world ∧ nowVisible world)
    (rule : ∀ d, localArrival d → ¬ antecedent d)
    : (nowVisible world ∧ ¬ localArrival world) ∧ ¬ (∀ d, nowVisible d → localArrival d) := by
  have no := fun h => rule _ h given.1
  exact ⟨⟨given.2,no⟩,fun law => no (law _ given.2)⟩

end Aquinas.Prima
