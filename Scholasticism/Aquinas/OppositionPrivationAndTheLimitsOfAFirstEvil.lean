import Scholasticism.Aquinas.ProvidenceAndTheDifferentRespectsInACalamity

namespace Aquinas.Prima

/-- ST I. 49.3, arg. 1 Sirach’s pairs and the level of their causes. -/
theorem opposed_effects_imply_opposed_local_causes_under_the_objectors_rule_but_leave_their_common_source_open
    (Kind : Type)
    (life death source : Kind)
    (localCause : Kind → Kind)
    (opposed supplies : Kind → Kind → Prop)
    (text : opposed life death)
    (transfer : ∀ x y, opposed x y → opposed (localCause x) (localCause y))
    (shared : supplies source (localCause life) ∧ supplies source (localCause death))
    : opposed (localCause life) (localCause death) ∧ (∃ z, supplies z (localCause life) ∧ supplies z (localCause death)) := ⟨transfer _ _ text,source,shared⟩

/-- ST I. 49.3, arg. 2 What Aristotle’s earth and fire establish. -/
theorem aristotles_conditional_about_natural_contraries_requires_the_proposed_supreme_opposites_to_form_such_a_pair
    (Kind : Type)
    (high low : Kind)
    (occurs : Kind → Prop)
    (pair sharesMatter : Kind → Kind → Prop)
    (presence : occurs high)
    (conditionalRule : ∀ x y, occurs x → pair x y → sharesMatter x y → occurs y)
    : (pair high low ∧ sharesMatter high low) → occurs low := fun h => conditionalRule _ _ presence h.1 h.2

/-- ST I. 49.3, arg. 3 An ordered scale with no greatest distance. -/
theorem the_existence_of_ordered_degrees_does_not_supply_a_worst_degree_even_with_a_minimum

    : (∀ n : Nat, 0 ≤ n) ∧ ¬ (∃ highest : Nat, ∀ n : Nat, n ≤ highest) := by
  refine ⟨Nat.zero_le,?_⟩
  rintro ⟨n,h⟩
  exact (Nat.not_succ_le_self n) (h (n+1))

/-- ST I. 49.3, arg. 4 How the participation argument gets its witness. -/
theorem reducing_participants_to_a_source_by_essence_requires_that_the_predicate_is_positively_participated
    (Kind : Type)
    (bearer quality : Kind)
    (participates essentially : Kind → Kind → Prop)
    (participated : participates bearer quality)
    (source : ∀ x q, participates x q → (∃ s, essentially s q))
    : (∃ s, essentially s quality) ∧ ¬ (∀ x, ¬ essentially x quality) := by
  obtain ⟨s,h⟩ := source _ _ participated
  exact ⟨⟨s,h⟩,fun all => all _ h⟩

/-- ST I. 49.3, arg. 5 Two meanings of reducing the incidental to the direct. -/
theorem reducing_incidental_causation_to_direct_causation_of_the_very_same_loss_is_an_extra_condition
    (Kind : Type)
    (goodAgent loss : Kind)
    (incidental direct : Kind → Kind → Prop)
    (origin : incidental goodAgent loss)
    (sameObject : ∀ x y, incidental x y → (∃ z, direct z y))
    : (∃ z, direct z loss) ∧ ¬ (∀ z, ¬ direct z loss) := by
  obtain ⟨z,h⟩ := sameObject _ _ origin
  exact ⟨⟨z,h⟩,fun all => all _ h⟩

/-- ST I. 49.3, arg. 6 Termination alone does not establish a universal source. -/
theorem two_finite_explanatory_chains_can_have_distinct_terminal_sources
    (Kind : Type)
    (first second leftLoss rightLoss : Kind)
    (cause : Kind → Kind)
    (left : cause leftLoss = first)
    (right : cause rightLoss = second)
    (separate : first ≠ second)
    : (cause leftLoss ≠ cause rightLoss) ∧ ¬ (∃ x, cause leftLoss = x ∧ cause rightLoss = x) := by
  have d : cause leftLoss ≠ cause rightLoss := fun h => separate (left.symm.trans (h.trans right))
  exact ⟨d,fun ⟨_,l,r⟩ => d (l.trans r.symm)⟩

/-- ST I. 49.3, s. c. The reach of a universal cause. -/
theorem a_supposed_independent_evil_first_principle_would_itself_fall_within_the_range_of_the_universal_cause_of_being
    (Kind : Type)
    (god : Kind)
    (existsAs rival : Kind → Prop)
    (fromSource : Kind → Kind → Prop)
    (scope : ∀ x, existsAs x → x ≠ god → fromSource x god)
    (rivalBeing : ∀ x, rival x → existsAs x ∧ x ≠ god)
    (independent : ∀ x, rival x → ¬ fromSource x god)
    : ¬ (∃ x, rival x) := by
  rintro ⟨x,r⟩
  exact independent _ r (scope _ (rivalBeing _ r).1 (rivalBeing _ r).2)

/-- ST I. 49.3, co. Why an evil by essence fails as an existing first principle. -/
theorem a_principle_that_was_evil_in_every_respect_would_need_being_and_thereby_lose_its_defining_condition
    (Kind : Type)
    (being good utterlyEvil first : Kind → Prop)
    (real : ∀ x, first x → being x)
    (convertible : ∀ x, being x → good x)
    (total : ∀ x, utterlyEvil x → ¬ good x)
    : (¬ (∃ x, first x ∧ utterlyEvil x)) ∧ (∀ x, first x → good x) := by
  have absent := no_first_evil_by_essence Kind being (fun x => first x ∧ utterlyEvil x) good (fun _ h => real _ h.1) convertible (fun _ h => total _ h.2)
  exact ⟨absent,fun x h => convertible _ (real x h)⟩

/-- ST I. 49.3, co. Why total corruption cannot leave a surviving evil. -/
theorem complete_destruction_of_the_subject_would_remove_the_privative_evil_along_with_every_remaining_good
    (Person Kind : Type)
    (bearer : Person)
    (finalStage : Kind)
    (existsAt corruptAt goodAt : Person → Kind → Prop)
    (none : ¬ goodAt bearer finalStage)
    (being : ∀ p t, existsAt p t → goodAt p t)
    (depends : ∀ p t, corruptAt p t → existsAt p t)
    : ¬ existsAt bearer finalStage ∧ ¬ corruptAt bearer finalStage := by
  have gone : ¬ existsAt bearer finalStage := fun h => none (being _ _ h)
  have endLoss := once_the_subject_of_corruption_is_wholly_gone_there_is_no_remaining_corruption_of_that_subject Person Kind bearer finalStage existsAt corruptAt gone depends
  exact ⟨gone,endLoss.1⟩

/-- ST I. 49.3, co. Aristotle’s angry person and the surviving subject. -/
theorem aristotles_case_of_anger_in_every_respect_and_aquinass_metaphysical_limit_require_different_premises
    (Person : Type)
    (person : Person)
    (wrongPerson wrongOccasion quick excessive prolonged tolerable : Person → Prop)
    (four : (wrongPerson person ∧ wrongOccasion person) ∧ (quick person ∧ excessive person))
    (excess : ∀ p, wrongPerson p → wrongOccasion p → quick p → excessive p → prolonged p → ¬ tolerable p)
    (endures : tolerable person)
    : (quick person ∧ excessive person) ∧ ¬ prolonged person := by
  exact ⟨four.2,fun duration => excess _ four.1.1 four.1.2 four.2.1 four.2.2 duration endures⟩

/-- ST I. 49.3, co. The priority of the direct cause. -/
theorem the_explanation_of_an_incidental_privative_effect_depends_on_a_direct_explanation_and_cannot_be_first_under_that_description
    (Kind : Type)
    (incidental : Kind → Prop)
    (direct : Kind → Prop)
    (prior : Kind → Kind → Prop)
    (first : Kind → Prop)
    (depends : ∀ i, incidental i → (∃ d, direct d ∧ prior d i))
    (initial : ∀ i, first i → ¬ (∃ d, prior d i))
    : ∀ i, incidental i → ((∃ d, direct d ∧ prior d i) ∧ ¬ first i) := by
  intro i h
  obtain ⟨d,g,p⟩ := depends _ h
  exact ⟨⟨d,g,p⟩,fun f => initial _ f ⟨d,p⟩⟩

/-- ST I. 49.3, co. Judging a nature by a particular injury. -/
theorem the_fire_that_burns_a_poor_persons_house_can_have_an_ordered_nature_and_cause_a_genuine_particular_harm
    (Kind : Type)
    (fire dwelling : Kind)
    (harms : Kind → Kind → Prop)
    (naturalGood ordered intrinsicallyEvil : Kind → Prop)
    (loss : harms fire dwelling)
    (place : ordered fire ∧ naturalGood fire)
    (exclusion : ∀ x, naturalGood x → ¬ intrinsicallyEvil x)
    : (harms fire dwelling ∧ ordered fire) ∧ ¬ (∀ x y, harms x y → intrinsicallyEvil x) := by
  exact ⟨⟨loss,place.1⟩,fun all => exclusion _ place.2 (all _ _ loss)⟩

/-- ST I. 49.3, co. Augustine’s argument from form and measure. -/
theorem a_supposed_first_evil_would_have_at_least_one_good_measure_if_it_were_a_positive_nature
    (Person Kind : Type)
    (candidate : Person)
    (actual bodily incorporeal whollyEvil : Person → Prop)
    (sensibleForm intelligibleForm measure goodIn : Person → Kind → Prop)
    (posited : actual candidate)
    (division : ∀ x, actual x → bodily x ∨ incorporeal x)
    (sensible : ∀ x, bodily x → (∃ f, sensibleForm x f))
    (intelligible : ∀ x, incorporeal x → (∃ f, intelligibleForm x f))
    (measured : ∀ x f, sensibleForm x f ∨ intelligibleForm x f → (∃ m, measure x m))
    (goodness : ∀ x m, measure x m → goodIn x m)
    (privation : ∀ x, whollyEvil x → (∀ m, ¬ goodIn x m))
    : (∃ m, goodIn candidate m) ∧ ¬ whollyEvil candidate := by
  have h := Lombard.a_supposed_highest_evil_cannot_be_a_bodily_or_an_incorporeal_positive_nature actual bodily incorporeal whollyEvil sensibleForm intelligibleForm measure goodIn division sensible intelligible measured goodness privation
  exact ⟨h.1 _ posited,fun e => h.2 ⟨candidate,posited,e⟩⟩

/-- ST I. 49.3, ad 1 A common cause under two particular causes. -/
theorem different_local_causes_of_contrary_effects_can_both_depend_on_the_same_cause_of_their_being
    (Kind : Type)
    (god heating cooling : Kind)
    (opposed supplies : Kind → Kind → Prop)
    (hasBeing : Kind → Prop)
    (particular : opposed heating cooling)
    (realities : hasBeing heating ∧ hasBeing cooling)
    (dependence : ∀ x, hasBeing x → supplies god x)
    : (opposed heating cooling ∧ (supplies god heating ∧ supplies god cooling)) ∧ ¬ (∀ x y, opposed x y → ¬ (∃ z, supplies z x ∧ supplies z y)) := by
  have l := dependence _ realities.1
  have r := dependence _ realities.2
  exact ⟨⟨particular,l,r⟩,fun all => all _ _ particular ⟨god,l,r⟩⟩

/-- ST I. 49.3, ad 2 The subject common to possession and privation. -/
theorem the_good_that_can_undergo_privation_has_a_capacity_that_the_supreme_good_as_pure_act_excludes
    (Kind : Type)
    (god patient : Kind)
    (potent admitsLoss : Kind → Prop)
    (pure : ¬ potent god)
    (occurrence : admitsLoss patient)
    (requires : ∀ x, admitsLoss x → potent x)
    : (potent patient ∧ ¬ admitsLoss god) ∧ patient ≠ god := by
  have p := requires _ occurrence
  exact ⟨⟨p,fun h => pure (requires _ h)⟩,fun e => pure (e ▸ p)⟩

/-- ST I. 49.3, ad 3 Two directions of comparison. -/
theorem greater_privation_can_be_measured_by_distance_from_a_single_good_term_without_approaching_an_existing_worst_thing

    : (∀ n : Nat, n < n+1) ∧ ((∀ n : Nat, 0 ≤ n) ∧ ¬ (∃ worst : Nat, ∀ n : Nat, n ≤ worst)) := by
  exact ⟨Nat.lt_succ_self,the_existence_of_ordered_degrees_does_not_supply_a_worst_degree_even_with_a_minimum⟩

/-- ST I. 49.3, ad 4 Absence of participation and participation in an object. -/
theorem the_loss_of_participation_in_a_good_does_not_provide_a_participation_in_a_positive_evil
    (Kind : Type)
    (bearer dueGood : Kind)
    (due participates : Kind → Kind → Prop)
    (positiveGood evilEssence : Kind → Prop)
    (owing : due bearer dueGood ∧ ¬ participates bearer dueGood)
    (shared : ∀ x q, participates x q → positiveGood q)
    (firstEvil : ∀ q, evilEssence q → ¬ positiveGood q)
    : (due bearer dueGood ∧ ¬ participates bearer dueGood) ∧ ¬ (∃ q, participates bearer q ∧ evilEssence q) := by
  exact ⟨owing,fun ⟨q,h,e⟩ => firstEvil q e (shared _ _ h)⟩

/-- ST I. 49.3, ad 5 The denominator in the frequency argument. -/
theorem a_majority_within_a_restricted_population_need_not_be_a_majority_of_the_whole
    (faults soundHuman otherSound : Nat)
    (localMajority : soundHuman < faults)
    (wider : faults < otherSound)
    : (soundHuman < faults ∧ faults < soundHuman + otherSound) ∧ ¬ (otherSound + soundHuman ≤ faults) := by omega

/-- ST I. 49.3, ad 6 What terminates the regress. -/
theorem ending_a_regress_at_a_good_agent_with_an_incidental_loss_does_not_require_an_evil_agent_before_that_action
    (Kind : Type)
    (agent form loss : Kind)
    (good : Kind → Prop)
    (induces aims entails : Kind → Kind → Prop)
    (origin : good agent)
    (success : induces agent form ∧ aims agent form)
    (consequence : entails form loss)
    (indirect : ∀ x, ¬ aims x loss)
    : (good agent ∧ (∃ x f, induces x f ∧ (aims x f ∧ entails f loss))) ∧ ¬ (∃ x, aims x loss) := by
  have h := an_intended_effect_entailing_a_loss_supplies_an_incidental_explanation_even_when_no_agent_aims_at_that_loss Kind agent form loss induces aims entails success consequence indirect
  exact ⟨⟨origin,h.1.1⟩,h.1.2⟩

end Aquinas.Prima
