import Scholasticism.Aquinas.RevelationAndScience
import Scholasticism.Aquinas.WisdomAndArgument
import Scholasticism.Lombard.EndsOfLoveArguments
import Scholasticism.Aquinas.ScripturalSenses

namespace Aquinas.Prima

/-- ST I. 1.1, co. The beneficiaries in Isaiah and Paul. -/
theorem the_unseen_character_of_the_promised_good_can_support_the_argument_before_identifying_those_who_wait_with_those_who_love
    (Person Good : Type)
    (isaiah paul : Person)
    (endGood : Good)
    (waits loves : Person → Prop)
    (humanSight : Good → Prop)
    (prepared : Person → Good → Prop)
    (waiting : waits isaiah)
    (loving : loves paul)
    (first : ∀ p, waits p → prepared p endGood)
    (second : ∀ p, loves p → prepared p endGood)
    (unseen : ¬ humanSight endGood)
    : (prepared isaiah endGood ∧ prepared paul endGood ∧ ¬ humanSight endGood) ∧ ((∃ p, waits p ∧ ¬ loves p) → ¬ (∀ p, waits p ↔ loves p)) := by
  refine ⟨⟨first _ waiting,second _ loving,unseen⟩,?_⟩
  rintro ⟨p,hw,hn⟩ same
  exact hn ((same p).1 hw)

/-- ST I. 1.2, s. c. Augustine on believing and defending. -/
theorem a_believer_can_hold_the_faith_without_the_art_of_defending_it_while_that_art_still_has_a_proper_science
    (Person Discipline : Type)
    (believer : Person)
    (doctrine : Discipline)
    (hasFaith canDefend : Person → Prop)
    (science supports : Discipline → Prop)
    (believes : hasFaith believer)
    (untrained : ¬ canDefend believer)
    (testimony : ∃ d, science d ∧ supports d)
    (office : ∀ d, supports d → d = doctrine)
    : science doctrine ∧ (hasFaith believer ∧ ¬ canDefend believer) ∧ ¬ (∀ p, hasFaith p → canDefend p) := by
  have h := Aquinas.RevelationAndScience.the_office_of_nurturing_faith_identifies_the_science doctrine science supports testimony office
  exact ⟨h,⟨believes,untrained⟩,fun all => untrained (all _ believes)⟩

/-- ST I. 1.7, co. Things, signs, and the subject of a science. -/
theorem lombards_division_of_subject_matter_and_aquinass_question_about_the_aspect_of_a_science_apply_to_distinct_relations
    (Item : Type)
    (token object : Item)
    (real employed sign orderedToGod : Item → Prop)
    (teaches : Item → Item → Prop)
    (lesson : teaches token object)
    (medium : ∀ x y, teaches x y → employed x ∧ real y)
    (use : ∀ x, sign x ↔ employed x)
    (bearer : ∀ x, employed x → real x)
    (ordinary : ¬ employed object)
    (commonAspect : orderedToGod token ∧ orderedToGod object)
    : (real token ∧ sign token ∧ orderedToGod token) ∧ (real object ∧ ¬ sign object ∧ orderedToGod object) ∧ ¬ (∀ x, orderedToGod x → sign x) := by
  have h := Lombard.a_thing_can_be_learned_through_a_sign_without_being_employed_as_a_sign_itself token object real employed sign teaches lesson medium use bearer ordinary
  exact ⟨⟨h.1.2.1,h.1.1,commonAspect.1⟩,⟨h.1.2.2.1,h.1.2.2.2,commonAspect.2⟩,fun all => h.1.2.2.2 (all _ commonAspect.2)⟩

/-- ST I. 1.8, arg. 1 What Ambrose does after calling for faith. -/
theorem ambroses_scriptural_reason_against_counting_the_son_as_a_creature_survives_his_restraint_on_dialectical_proof
    (Being : Type)
    (son : Being)
    (creature recipient : Being → Prop)
    (commission : ∀ x, creature x → recipient x)
    (speaker : ¬ recipient son)
    : ¬ creature son ∧ ¬ (∀ x, ¬ recipient x → creature x) := by
  have h : ¬ creature son := fun assumed => speaker (commission _ assumed)
  exact ⟨h,fun all => h (all _ speaker)⟩

/-- ST I. 1.8, co. What follows from the resurrection of Christ. -/
theorem pauls_denial_of_universal_nonresurrection_and_his_promise_to_those_who_belong_to_christ_use_different_premises
    (Person : Type)
    (christ : Person)
    (dead risen belongs willRise : Person → Prop)
    (firstfruits : Prop)
    (prior : dead christ ∧ risen christ)
    (beginning : firstfruits)
    (promise : ∀ x, firstfruits → belongs x → willRise x)
    : (¬ (∀ x, dead x → ¬ risen x)) ∧ (∀ x, belongs x → willRise x) := by
  exact ⟨fun noOne => noOne _ prior.1 prior.2,fun x hx => promise x beginning hx⟩

/-- ST I. 1.10, ad 1 Augustine’s rival claimants to the south. -/
theorem the_geographical_reading_of_the_song_cannot_single_out_one_community_when_its_own_criterion_also_selects_another
    (Community : Type)
    (one another : Community)
    (southern selected : Community → Prop)
    (first : southern one)
    (rival : southern another)
    (competing : one ≠ another)
    (rule : ∀ x, southern x → selected x)
    : (selected one ∧ selected another) ∧ ¬ (∀ x, selected x → x = one) := by
  exact ⟨⟨rule _ first,rule _ rival⟩,fun unique => competing (unique _ (rule _ rival)).symm⟩

/-- ST I. 1.3, s. c. The knowledge given to Jacob. -/
theorem wisdoms_singular_gift_to_jacob_and_the_unity_of_a_science_have_distinct_logical_scopes
    (Gift Topic : Type)
    (jacobsGift : Gift)
    (thisGift : Gift → Prop)
    (received : Gift → Prop)
    (holy revealable underAspect : Topic → Prop)
    (one : ∀ g, thisGift g ↔ g = jacobsGift)
    (testimony : received jacobsGift)
    (scope : ∀ t, holy t → revealable t)
    (formal : ∀ t, revealable t → underAspect t)
    : (∃ g, thisGift g ∧ received g ∧ (∀ h, thisGift h → h = g)) ∧ (∀ t, holy t → underAspect t) := by
  exact ⟨⟨jacobsGift,(one _).2 rfl,testimony,fun h hg => (one h).1 hg⟩,fun t ht => formal _ (scope _ ht)⟩

/-- ST I. 1.5, ad 2 An example borrowed for the sake of the learner. -/
theorem a_learner_can_pass_from_a_philosophical_example_to_a_revealed_truth_without_the_example_furnishing_the_articles_authority
    (Ground Claim : Type)
    (natural divine : Ground)
    (article : Claim)
    (helps warrants : Ground → Claim → Prop)
    (illustration : helps natural article)
    (authority : warrants divine article)
    (evidence : ¬ warrants natural article)
    : (helps natural article ∧ warrants divine article ∧ natural ≠ divine) ∧ ¬ (∀ g p, helps g p → warrants g p) := by
  exact ⟨⟨illustration,authority,fun eq => evidence (eq.symm ▸ authority)⟩,fun rule => evidence (rule _ _ illustration)⟩

/-- ST I. 1.10, ad 2 The cause of Moses’ permission. -/
theorem mosess_permission_has_a_distinct_cause_without_becoming_a_command_to_divorce
    (Person : Type)
    (spouse : Person)
    (permitted commanded retained : Person → Prop)
    (hardness : Prop)
    (condition : hardness)
    (concession : hardness → permitted spouse)
    (remains : retained spouse)
    (commandForce : ∀ x, commanded x → ¬ retained x)
    : (permitted spouse ∧ ¬ commanded spouse) ∧ ¬ (∀ x, permitted x → commanded x) := by
  have h := concession condition
  have n : ¬ commanded spouse := fun command => commandForce _ command remains
  exact ⟨⟨h,n⟩,fun all => n (all _ h)⟩

/-- ST I. 1.1, co. God as end and as the agent ordering a person. -/
theorem the_one_ordering_a_person_to_an_end_and_the_end_to_which_the_person_is_ordered_have_distinct_roles_in_the_leonine_witnesses
    (Being : Type)
    (god person goal : Being)
    (appoints : Being → Being → Being → Prop)
    (directed : Being → Being → Prop)
    (inaccessible requiresDisclosure : Being → Prop)
    (agent : appoints god person goal)
    (effect : ∀ a p e, appoints a p e → directed p e)
    (exceeds : inaccessible goal)
    (need : ∀ p e, directed p e → inaccessible e → requiresDisclosure e)
    : (directed person goal ∧ requiresDisclosure goal) ∧ (goal = god → directed person god ∧ requiresDisclosure god) := by
  have d := effect _ _ _ agent
  have r := need _ _ d exceeds
  exact ⟨⟨d,r⟩,fun eq => eq ▸ ⟨d,r⟩⟩

/-- ST I. 1.1, co. A wider hearing and a more reliable route. -/
theorem revelation_can_extend_reliable_access_to_a_second_learner_even_when_a_first_can_reach_the_truth_by_natural_reason
    (Person : Type)
    (first second : Person)
    (byReason byRevelation : Person → Prop)
    (one : byReason first)
    (excluded : ¬ byReason second)
    (access : byRevelation second)
    : (∀ x, byReason x → byReason x ∨ byRevelation x) ∧ (∃ x, (byReason x ∨ byRevelation x) ∧ ¬ byReason x) ∧ first ≠ second := by
  exact ⟨fun _ h => Or.inl h,⟨second,Or.inr access,excluded⟩,fun eq => excluded (eq ▸ one)⟩

end Aquinas.Prima
