import Scholasticism.Aquinas.TheExtentOfACommissionAndTheRankOfItsMessenger

namespace Aquinas.Prima

/-- ST I. 112.3, arg. 1 A finite messenger before the uncircumscribed God. -/
theorem passing_from_rest_to_a_new_place_of_service_does_not_take_the_envoy_out_of_the_presence_of_an_uncircumscribed_god
    (Occasion Place : Type)
    (sent resting : Occasion)
    (whereAt : Occasion → Place)
    (present : Place → Prop)
    (working beholds : Occasion → Prop)
    (change : whereAt sent ≠ whereAt resting)
    (task : working sent)
    (pause : ¬ working resting)
    (everywhere : ∀ p, present p)
    (vision : ∀ t, present (whereAt t) → beholds t)
    : (whereAt sent ≠ whereAt resting ∧ present (whereAt sent) ∧ present (whereAt resting)) ∧ (beholds sent ∧ beholds resting) ∧ ¬ (∀ t, working t → ¬ beholds t) := by
  have h := Lombard.a_messenger_with_a_determinate_location_can_remain_in_the_presence_of_the_uncircumscribed_one_at_each_place_of_service sent resting whereAt present working beholds change task pause everywhere vision
  exact ⟨⟨change,h.1⟩,h.2.1,h.2.2.1⟩

/-- ST I. 112.3, arg. 2 Raphael identifies himself. -/
theorem raphaels_own_announcement_links_his_commission_to_heal_with_his_membership_among_the_seven_who_stand_before_god
    (Agent : Type)
    (raphael : Agent)
    (sent heals serves amongSeven stands : Agent → Prop)
    (commission : sent raphael ∧ heals raphael)
    (named : amongSeven raphael)
    (office : ∀ x, amongSeven x → stands x)
    (fulfills : ∀ x, sent x → heals x → serves x)
    : (sent raphael ∧ serves raphael ∧ stands raphael) ∧ ¬ (∀ x, sent x → ¬ stands x) ∧ ¬ (∀ x, serves x → ¬ stands x) := by
  have s := office _ named
  have w := fulfills _ commission.1 commission.2
  exact ⟨⟨commission.1,w,s⟩,(fun r => r _ commission.1 s),fun r => r _ w s⟩

/-- ST I. 112.3, arg. 2 The prayer presented by Raphael. -/
theorem bringing_tobits_prayer_before_god_links_raphaels_earthly_ministry_with_the_sevens_heavenly_office
    (Agent Prayer : Type)
    (raphael : Agent)
    (petition : Prayer)
    (ofSeven enters : Agent → Prop)
    (presents : Agent → Prayer → Prop)
    (testimony : ofSeven raphael ∧ presents raphael petition)
    (greek : ∀ x, ofSeven x → enters x)
    : (enters raphael ∧ presents raphael petition) ∧ (∃ x p, ofSeven x ∧ enters x ∧ presents x p) := by
  have access := greek _ testimony.1
  exact ⟨⟨access,testimony.2⟩,⟨raphael,petition,testimony.1,access,testimony.2⟩⟩

/-- ST I. 112.3, arg. 3 Job’s two verbs. -/
theorem the_presence_of_satan_among_the_sons_of_god_does_not_entail_his_membership_among_the_blessed_attendants
    (Agent : Type)
    (satan : Agent)
    (atGathering attends blessed : Agent → Prop)
    (scene : atGathering satan)
    (excluded : ¬ blessed satan)
    (condition : ∀ x, attends x → blessed x)
    : (atGathering satan ∧ ¬ attends satan) ∧ ¬ (∀ x, atGathering x → attends x) := by
  have n := fun h => excluded (condition _ h)
  exact ⟨⟨scene,n⟩,fun r => n (r _ scene)⟩

/-- ST I. 112.3, arg. 4 A proposed limit of one attendant. -/
theorem if_attendance_excluded_every_receiver_of_a_higher_angels_light_only_the_supreme_angel_could_attend
    (Agent : Type)
    (summit first second : Agent)
    (learnsFrom : Agent → Agent → Prop)
    (attends : Agent → Prop)
    (others : ∀ x, x ≠ summit → (∃ y, learnsFrom x y))
    (witnesses : attends first ∧ attends second)
    (different : first ≠ second)
    : ¬ (∀ x y, learnsFrom x y → ¬ attends x) := by
  classical
  intro r
  have sole : ∀ x, attends x → x = summit := by
    intro x h
    by_contra n
    obtain ⟨y,k⟩ := others _ n
    exact r _ _ k h
  exact different ((sole _ witnesses.1).trans (sole _ witnesses.2).symm)

/-- ST I. 112.3, s. c. The soldiers in Job and the dignitaries at court. -/
theorem gregorys_definition_of_the_court_attendant_excludes_external_announcements_without_excluding_a_messengers_contemplation
    (Agent : Type)
    (herald : Agent)
    (announces attends beholds : Agent → Prop)
    (office : announces herald)
    (technical : ∀ x, attends x → ¬ announces x)
    (continued : ∀ x, announces x → beholds x)
    : (beholds herald ∧ ¬ attends herald) ∧ ¬ (∀ x, beholds x → attends x) := by
  have n := fun h => technical _ h office
  exact ⟨⟨continued _ office,n⟩,fun r => n (r _ (continued _ office))⟩

/-- ST I. 112.3, co. Access to the king and access to a command. -/
theorem the_messengers_immediate_vision_of_god_and_his_learning_of_a_particular_secret_through_another_have_different_objects
    (Agent Truth : Type)
    (messenger superior : Agent)
    (secret : Truth)
    (sent sees directlyReceives firstRank : Agent → Prop)
    (conveys : Agent → Agent → Truth → Prop)
    (task : sent messenger)
    (vision : ∀ x, sent x → sees x)
    (lower : ¬ firstRank messenger)
    (special : ∀ x, directlyReceives x → firstRank x)
    (command : conveys superior messenger secret)
    : (sees messenger ∧ ¬ directlyReceives messenger) ∧ conveys superior messenger secret ∧ ¬ (∀ x, sees x → directlyReceives x) := by
  have h := the_messengers_continuing_vision_is_compatible_with_external_service Agent messenger sent sees directlyReceives firstRank task vision lower special
  exact ⟨h,command,fun rule => h.2 (rule _ h.1)⟩

/-- ST I. 112.3, co. The domain of the divine secrets. -/
theorem a_rule_restricted_to_revelations_about_ministries_leaves_open_the_ground_for_extending_it_to_other_divine_mysteries
    (Truth : Type)
    (command further : Truth)
    (ministry mystery : Truth → Prop)
    (first : ministry command ∧ mystery command)
    (extra : mystery further ∧ ¬ ministry further)
    : (∃ known : Truth → Prop, (∀ t, ministry t → known t) ∧ known command ∧ ¬ known further) ∧ ¬ (∀ t, mystery t → ministry t) := by
  exact ⟨⟨ministry,(fun _ h => h),first.1,extra.2⟩,fun r => extra.2 (r _ extra.1)⟩

/-- ST I. 112.3, ad 1 One reply answers Gregory and Raphael together. -/
theorem the_two_objections_establish_assistance_as_continuing_vision_without_determining_the_mode_of_receiving_commands
    (Agent : Type)
    (raphael courtier : Agent)
    (sent amongSeven sees directlyReceives : Agent → Prop)
    (commission : sent raphael)
    (seven : amongSeven raphael)
    (gregory : ∀ x, sent x → sees x)
    (tobit : ∀ x, amongSeven x → sees x)
    (other : amongSeven courtier)
    (mediated : directlyReceives courtier ∧ ¬ directlyReceives raphael)
    : (sent raphael ∧ amongSeven raphael ∧ sees raphael) ∧ (sees courtier ∧ directlyReceives courtier) ∧ ¬ (∀ x, sees x → directlyReceives x) := by
  exact ⟨⟨commission,seven,gregory _ commission⟩,⟨tobit _ other,mediated.1⟩,fun r => mediated.2 (r _ (tobit _ seven))⟩

/-- ST I. 112.3, ad 3 The blind person in the sunlight. -/
theorem gods_seeing_satan_and_satans_seeing_god_are_different_relations_even_when_satan_is_present_among_the_angels
    (Agent : Type)
    (god satan : Agent)
    (sees : Agent → Agent → Prop)
    (among blessed angelic : Agent → Prop)
    (scene : among satan ∧ angelic satan)
    (divine : sees god satan)
    (loss : ¬ blessed satan)
    (pure : ∀ x, sees x god → blessed x)
    : (among satan ∧ angelic satan ∧ sees god satan ∧ ¬ sees satan god) ∧ ¬ (∀ p q, sees p q → sees q p) := by
  have n := fun h => loss (pure _ h)
  exact ⟨⟨scene.1,scene.2,divine,n⟩,fun r => n (r _ _ divine)⟩

/-- ST I. 112.3, ad 4 Different information within one court. -/
theorem two_attendants_can_receive_something_immediately_while_only_one_receives_a_further_secret_in_that_way
    (Agent Truth : Type)
    (higher lower : Agent)
    (common further : Truth)
    (direct taught : Agent → Truth → Prop)
    (shared : direct higher common ∧ direct lower common)
    (asymmetric : direct higher further ∧ ¬ direct lower further)
    (disclosed : taught lower further)
    : (∃ s, direct higher s ∧ direct lower s) ∧ (taught lower further ∧ ¬ direct lower further) ∧ ¬ (∀ t, direct higher t ↔ direct lower t) ∧ common ≠ further := by
  exact ⟨⟨common,shared⟩,⟨disclosed,asymmetric.2⟩,(fun rule => asymmetric.2 ((rule _).1 asymmetric.1)),fun e => asymmetric.2 (e ▸ shared.2)⟩

end Aquinas.Prima
