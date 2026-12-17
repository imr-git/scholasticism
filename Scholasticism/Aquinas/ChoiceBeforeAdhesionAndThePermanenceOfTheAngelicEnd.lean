import Scholasticism.Aquinas.NaturalKnowledgeRevealedSignsAndKnowledgeThroughLove

namespace Aquinas.Prima

/-- ST I. 64.2, arg. 1 The original orientation of free choice. -/
theorem retained_intellectual_nature_entails_a_remaining_ability_to_turn_to_good_only_if_the_original_openness_is_retained_at_every_stage
    (Person : Type)
    (fallen : Person)
    (intellectual free canReturn fixed : Person → Prop)
    (nature : intellectual fallen)
    (liberty : ∀ p, intellectual p → free p)
    (openness : ∀ p, free p → canReturn p)
    (exclusion : ∀ p, fixed p → ¬ canReturn p)
    : free fallen ∧ ¬ fixed fallen := by
  have f := liberty _ nature
  exact ⟨f,fun h => exclusion _ h (openness _ f)⟩

/-- ST I. 64.2, arg. 2 Mercy as cause and as condition. -/
theorem the_necessity_of_mercy_for_recovery_does_not_make_its_surpassing_power_sufficient_for_the_recovery_of_every_subject
    (Person : Type)
    (penitent hardened : Person)
    (withinPower returns : Person → Prop)
    (reach : withinPower penitent ∧ withinPower hardened)
    (restored : returns penitent)
    (condition : ∀ p, returns p → withinPower p)
    (persists : ¬ returns hardened)
    : (∃ p, returns p ∧ withinPower p) ∧ ¬ (∀ p, withinPower p → returns p) := by
  exact ⟨⟨penitent,restored,condition _ restored⟩,fun all => persists (all _ reach.2)⟩

/-- ST I. 64.2, arg. 3 A lost prospect of excellence. -/
theorem the_loss_of_expected_excellence_excludes_obstinacy_only_if_one_cannot_still_will_what_one_no_longer_believes_attainable
    (fixed stillProud expects : Prop)
    (first : fixed → stillProud)
    (motive : stillProud → expects)
    (loss : ¬ expects)
    : ¬ stillProud ∧ ¬ fixed := by
  exact ⟨fun h => loss (motive h),fun h => loss (motive (first h))⟩

/-- ST I. 64.2, arg. 4 Gregory and the subordinate angels. -/
theorem the_repair_of_a_tempted_human_extends_to_a_tempted_angel_only_with_a_general_rule_for_external_suggestion
    (Person : Type)
    (human follower chief : Person)
    (urgedBy : Person → Person → Prop)
    (repairable : Person → Prop)
    (humanCase : urgedBy human chief ∧ repairable human)
    (consent : urgedBy follower chief)
    (extension : ∀ x y, urgedBy x y → repairable x)
    : (repairable human ∧ repairable follower) ∧ (∃ p, urgedBy p chief ∧ repairable p) := by
  have h := extension _ _ consent
  exact ⟨⟨humanCase.2,h⟩,⟨follower,consent,h⟩⟩

/-- ST I. 64.2, arg. 4 Which angels were persuaded?. -/
theorem substituting_superior_angels_in_the_premise_about_a_subordinate_followers_fall_requires_a_new_witness_to_suggestion
    (Person : Type)
    (leader follower : Person)
    (rank : Person → Nat)
    (persuaded : Person → Person → Prop)
    (caseGiven : persuaded leader follower)
    (order : rank follower < rank leader)
    : (∃ p, persuaded leader p ∧ rank p < rank leader) ∧ ¬ (persuaded leader follower ∧ rank leader < rank follower) := by
  exact ⟨⟨follower,caseGiven,order⟩,fun h => (Nat.lt_asymm order) h.2⟩

/-- ST I. 64.2, arg. 5 The confession, the trembling, and the natural goods. -/
theorem a_true_confession_or_a_natural_good_excludes_an_obstinate_will_only_if_its_object_makes_the_deliberate_act_morally_good
    (Kind : Type)
    (confession : Kind)
    (goodObject performed doesWell : Kind → Prop)
    (fixed : Prop)
    (witness : performed confession ∧ goodObject confession)
    (inference : ∀ a, performed a → goodObject a → doesWell a)
    (obstruction : fixed → (∀ a, ¬ doesWell a))
    : (∃ a, doesWell a) ∧ ¬ fixed := by
  have h := inference _ witness.1 witness.2
  exact ⟨⟨confession,h⟩,fun f => obstruction f _ h⟩

/-- ST I. 64.2, s. c. Which sense of the psalm yields obstinacy?. -/
theorem unceasing_pride_throughout_the_relevant_future_excludes_a_later_conversion_on_the_demonic_reading_of_the_psalm
    (Kind : Type)
    (timeNow : Kind)
    (after : Kind → Kind → Prop)
    (pride clamor converted : Kind → Prop)
    (psalm : ∀ t, after timeNow t → pride t)
    (opposition : ∀ t, converted t → ¬ pride t)
    (presentClamor : clamor timeNow)
    : clamor timeNow ∧ ¬ (∃ t, after timeNow t ∧ converted t) := by
  exact ⟨presentClamor,fun ⟨t,l,c⟩ => opposition t c (psalm _ l)⟩

/-- ST I. 64.2, co. Secure eternal beatitude. -/
theorem stability_belonging_to_beatitude_excludes_the_unrestricted_possibility_of_a_later_fall_for_every_created_will
    (Person : Type)
    (saint christ : Person)
    (blessed created canFall : Person → Prop)
    (witness : blessed saint ∧ created saint)
    (distinction : saint ≠ christ)
    (security : ∀ p, blessed p → ¬ canFall p)
    : ¬ canFall saint ∧ ¬ (∀ p, created p → p ≠ christ → canFall p) := by
  have h := security _ witness.1
  exact ⟨h,fun all => h (all _ witness.2 distinction)⟩

/-- ST I. 64.2, co. What the surviving First Principles asks. -/
theorem an_open_alternative_about_the_subordinate_powers_future_does_not_itself_assert_their_restoration_or_its_impossibility
    (Kind : Type)
    (recovery hardening : Kind)
    (returns questionAdmits : Kind → Prop)
    (alternatives : questionAdmits recovery ∧ questionAdmits hardening)
    (outcomes : returns recovery ∧ ¬ returns hardening)
    : (∃ x, questionAdmits x ∧ returns x) ∧ (∃ x, questionAdmits x ∧ ¬ returns x) ∧ ¬ (∀ x, questionAdmits x → returns x) := by
  exact ⟨⟨recovery,alternatives.1,outcomes.1⟩,⟨hardening,alternatives.2,outcomes.2⟩,fun all => outcomes.2 (all _ alternatives.2)⟩

/-- ST I. 64.2, co. Death and the fall as boundaries. -/
theorem a_change_in_the_possibility_of_remission_at_death_cannot_be_explained_by_the_gravity_of_the_same_fault_alone
    (Kind : Type)
    (before after : Kind)
    (gravity : Kind → Nat)
    (remissible : Kind → Prop)
    (sameFault : gravity before = gravity after)
    (inWay : remissible before)
    (endState : ¬ remissible after)
    : before ≠ after ∧ ¬ (∀ x y, gravity x = gravity y → (remissible x ↔ remissible y)) := by
  exact ⟨fun e => endState (e ▸ inWay),fun uniform => endState ((uniform _ _ sameFault).1 inWay)⟩

/-- ST I. 64.2, co. How apprehension enters the explanation. -/
theorem fixity_of_the_chosen_end_follows_from_the_content_held_in_apprehension_and_the_proportion_of_appetite_to_it
    (Person Kind : Type)
    (angel : Person)
    (first later : Kind)
    (holds judges : Person → Kind → Prop)
    (subsequent : Kind → Kind → Prop)
    (choice : holds angel first)
    (time : subsequent first later)
    (object : ∀ p t, holds p t → judges p t)
    (apprehension : ∀ p t v, judges p t → subsequent t v → judges p v)
    (proportion : ∀ p t v, holds p t → judges p v → subsequent t v → holds p v)
    : (holds angel first ∧ holds angel later) ∧ judges angel later := by
  have fixed : ∀ p t v, holds p t → subsequent t v → holds p v := fun p t v h s => proportion p t v h (apprehension p t v (object p t h) s) s
  have h := a_fixed_angelic_choice_and_later_obstinacy Person Kind angel first later holds subsequent choice time fixed
  exact ⟨h,apprehension _ _ _ (object _ _ choice) time⟩

/-- ST I. 64.2, co. Freedom before adherence. -/
theorem two_available_initial_choices_can_have_incompatible_fixed_continuations_without_presupposing_a_single_necessary_initial_outcome
    (Kind : Type)
    (good bad : Kind)
    (endAt : Kind → Nat → Prop)
    (first : endAt good 0 ∧ ¬ endAt bad 0)
    (fixed : ∀ h n, endAt h n ↔ endAt h 0)
    : (∀ n, endAt good n ∧ ¬ endAt bad n) ∧ good ≠ bad := by
  exact ⟨fun n => ⟨(fixed _ _).2 first.1,fun h => first.2 ((fixed _ _).1 h)⟩,fun e => first.2 (e ▸ first.1)⟩

/-- ST I. 64.2, ad 1 Liberty in two settled conditions. -/
theorem the_two_settled_angelic_wills_refute_both_uniform_tests_that_equate_freedom_with_a_present_ability_to_choose_either_moral_direction
    (Person : Type)
    (good fallen : Person)
    (free turnsGood turnsEvil : Person → Prop)
    (liberty : free good ∧ free fallen)
    (glory : ¬ turnsEvil good)
    (fixed : ¬ turnsGood fallen)
    : (free good ∧ free fallen) ∧ ¬ (∀ p, free p → turnsEvil p) ∧ ¬ (∀ p, free p → turnsGood p) := by
  have h := Lombard.the_opposed_angelic_cases_refute_a_uniform_two_way_test_for_free_choice good fallen free turnsGood turnsEvil liberty.1 liberty.2 glory fixed
  exact ⟨liberty,h⟩

/-- ST I. 64.2, ad 2 Mercy and repentance. -/
theorem a_liberation_granted_to_penitents_preserves_its_scope_when_an_immovably_attached_will_cannot_repent
    (Person : Type)
    (penitent fallen : Person)
    (repents capable freed : Person → Prop)
    (human : repents penitent)
    (grace : ∀ p, repents p → freed p)
    (condition : ∀ p, freed p → repents p)
    (potency : ∀ p, repents p → capable p)
    (fixed : ¬ capable fallen)
    : (freed penitent ∧ ¬ freed fallen) ∧ penitent ≠ fallen := by
  have f := grace _ human
  have h := fun g => fixed (potency _ (condition _ g))
  exact ⟨⟨f,h⟩,fun e => h (e ▸ f)⟩

/-- ST I. 64.2, ad 3 Desire after loss of power. -/
theorem the_loss_of_power_to_carry_out_a_fault_can_leave_a_counterfactual_desire_for_it_and_a_wish_to_have_done_it
    (Kind : Type)
    (before now : Kind)
    (expects wishesPast wouldIfAble desires : Kind → Prop)
    (initial : expects before)
    (failure : ¬ expects now)
    (appetite : wishesPast now ∨ wouldIfAble now)
    (pastRule : ∀ t, wishesPast t → desires t)
    (conditionalRule : ∀ t, wouldIfAble t → desires t)
    : (desires now ∧ ¬ expects now) ∧ before ≠ now ∧ ¬ (∀ t, desires t → expects t) := by
  have d := appetite.elim (pastRule _) (conditionalRule _)
  exact ⟨⟨d,failure⟩,fun e => failure (e ▸ initial),fun all => failure (all _ d)⟩

/-- ST I. 64.2, ad 4 A circumstance shared by two falls. -/
theorem gregorys_two_considerations_allow_suggestion_to_be_shared_by_the_human_and_the_follower_without_becoming_a_sufficient_condition_for_repair
    (Person : Type)
    (human follower : Person)
    (tempted canChange repairable : Person → Prop)
    (shared : tempted human ∧ tempted follower)
    (states : canChange human ∧ ¬ canChange follower)
    (repair : repairable human)
    (recipient : ∀ p, repairable p → canChange p)
    : (repairable human ∧ ¬ repairable follower) ∧ ¬ (∀ p, tempted p → repairable p) := by
  have h := fun r => states.2 (recipient _ r)
  exact ⟨⟨repair,h⟩,fun all => h (all _ shared.2)⟩

/-- ST I. 64.2, ad 5 True speech and its end. -/
theorem speaking_a_true_sentence_to_deceive_or_under_compulsion_of_evidence_does_not_make_the_confession_an_act_of_good_will
    (Kind : Type)
    (deception admission : Kind)
    (trueSpeech deceives compelled wellIntended : Kind → Prop)
    (truth : trueSpeech deception ∧ trueSpeech admission)
    (purposes : deceives deception ∧ compelled admission)
    (fraud : ∀ a, deceives a → ¬ wellIntended a)
    (constraint : ∀ a, compelled a → ¬ wellIntended a)
    : (¬ wellIntended deception ∧ ¬ wellIntended admission) ∧ ¬ (∀ a, trueSpeech a → wellIntended a) := by
  have f := fraud _ purposes.1
  exact ⟨⟨f,constraint _ purposes.2⟩,fun all => f (all _ truth.1)⟩

/-- ST I. 64.2, ad 5 What the natural acts attest. -/
theorem a_natural_act_can_be_good_in_its_constitution_while_its_employment_fails_the_standard_for_a_good_use
    (Kind : Type)
    (act use : Kind)
    (natural goodInKind usesWithWrongEnd goodUse : Kind → Prop)
    (power : natural act)
    (constitution : ∀ a, natural a → goodInKind a)
    (misuse : usesWithWrongEnd use)
    (rule : ∀ a, usesWithWrongEnd a → ¬ goodUse a)
    : goodInKind act ∧ ¬ goodUse use := by
  exact ⟨constitution _ power,rule _ misuse⟩

end Aquinas.Prima
