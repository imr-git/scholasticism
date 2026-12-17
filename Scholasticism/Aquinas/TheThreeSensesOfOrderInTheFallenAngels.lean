import Scholasticism.Lombard.FirstEvilAndPrivationArguments
import Scholasticism.Aquinas.MembershipByGraceAndThePersistenceOfCreatedNatures

namespace Aquinas.Prima

/-- ST I. 109.1, arg. 1 Can order be found in something evil?. -/
theorem the_disorder_of_a_fault_can_damage_one_good_without_removing_every_measure_form_and_order_of_the_subject
    (Spirit Respect : Type)
    (fallen : Spirit)
    (being choice : Respect)
    (orderly : Spirit → Respect → Prop)
    (nature : orderly fallen being)
    (fault : ¬ orderly fallen choice)
    : being ≠ choice ∧ ¬ (∀ s r t, ¬ orderly s r → ¬ orderly s t) := by
  exact ⟨fun e => fault (e ▸ nature),fun law => law _ _ _ fault nature⟩

/-- ST I. 109.1, arg. 2 The definition of hierarchy. -/
theorem exclusion_from_a_holy_order_requires_no_exclusion_from_precedence_by_nature
    (Spirit : Type)
    (rebel : Spirit)
    (ranked heavenly holy : Spirit → Prop)
    (deprivation : ¬ holy rebel)
    (holiness : ∀ a, heavenly a → holy a)
    (endowment : ranked rebel)
    : (ranked rebel ∧ ¬ heavenly rebel) ∧ ¬ (∀ a, ranked a → heavenly a) := by
  have n : ¬ heavenly rebel := fun h => deprivation (holiness _ h)
  exact ⟨⟨endowment,n⟩,fun f => n (f _ endowment)⟩

/-- ST I. 109.1, arg. 3 What the report about every order entails. -/
theorem the_report_of_a_fall_from_every_rank_only_distributes_the_names_if_every_rank_of_origin_confers_its_present_title
    (Spirit Rank : Type)
    (former : Spirit)
    (seraphim : Rank)
    (fallsFrom namesNow : Spirit → Rank → Prop)
    (report : fallsFrom former seraphim)
    (convention : ¬ namesNow former seraphim)
    : (∃ a r, fallsFrom a r ∧ ¬ namesNow a r) ∧ ¬ (∀ a r, fallsFrom a r → namesNow a r) := by
  exact ⟨⟨former,seraphim,report,convention⟩,fun f => convention (f _ _ report)⟩

/-- ST I. 109.1, s. c. Paul’s princes of darkness. -/
theorem the_struggle_in_ephesians_attests_titles_for_hostile_powers_without_calling_them_blessed
    (Spirit : Type)
    (adversary : Spirit)
    (opponent princely fallen blessed : Spirit → Prop)
    (paul : opponent adversary ∧ princely adversary)
    (interpretationOfEnemy : ∀ x, opponent x → fallen x)
    (privation : ∀ x, fallen x → ¬ blessed x)
    : (∃ a, fallen a ∧ princely a) ∧ ¬ (∀ a, princely a → blessed a) := by
  have f := interpretationOfEnemy _ paul.1
  exact ⟨⟨adversary,f,paul.2⟩,fun h => privation _ f (h _ paul.2)⟩

/-- ST I. 109.1, co. Nature, the state of merit and glory. -/
theorem a_fallen_angel_can_retain_natural_rank_have_lost_initial_grace_and_never_have_held_a_grade_of_consummated_glory
    (Stage : Type)
    (origin fallenState : Stage)
    (nature rank initialGift glory endReached : Stage → Prop)
    (identityOfNature : ∀ t, nature t)
    (grades : ∀ t, nature t → rank t)
    (endNever : ∀ t, ¬ endReached t)
    (completion : ∀ t, glory t → endReached t)
    (gifts : initialGift origin ∧ ¬ initialGift fallenState)
    : (rank origin ∧ rank fallenState) ∧ (initialGift origin ∧ ¬ initialGift fallenState) ∧ (∀ t, ¬ glory t) ∧ origin ≠ fallenState := by
  have h := fun t => natural_angelic_rank_survives_loss_of_grace Stage t nature rank glory endReached (identityOfNature t) grades (endNever t) completion
  exact ⟨⟨(h _).1,(h _).1⟩,gifts,fun t => (h t).2,fun e => gifts.2 (e ▸ gifts.1)⟩

/-- ST I. 109.1, co. What the Master and Aquinas say about the first state. -/
theorem lombards_counterfactual_naming_and_aquinass_actual_initial_grace_are_different_readings_of_the_fallen_angels_prior_rank
    (Stage Spirit Rank : Type)
    (origin : Stage)
    (rebel : Spirit)
    (designation : Rank)
    (suited commonGift constituted : Stage → Prop)
    (named wouldReceive actual : Spirit → Rank → Prop)
    (nature : suited origin)
    (absence : ¬ commonGift origin)
    (condition : ∀ t, constituted t → commonGift t)
    (ifSteadfast : wouldReceive rebel designation)
    (naming : ∀ x r, wouldReceive x r → named x r)
    (membership : ∀ x r, actual x r → constituted origin)
    : (named rebel designation ∧ ¬ actual rebel designation) ∧ ¬ (∀ x r, named x r → actual x r) := by
  have h := Lombard.the_counterfactual_grant_if_they_had_stood_explains_the_title_without_actual_prior_membership origin rebel designation suited commonGift constituted named wouldReceive actual nature absence condition ifSteadfast naming membership
  exact h.2

/-- ST I. 109.1, ad 1 The asymmetric dependence of vice. -/
theorem the_order_of_a_fallen_spirits_good_nature_can_remain_in_the_very_subject_that_is_wicked
    (Being : Type)
    (fallen innocent : Being)
    (naturallyGood defective wicked ranked : Being → Prop)
    (vice : wicked fallen)
    (corrupt : ∀ x, wicked x → defective x)
    (subject : ∀ x, defective x → naturallyGood x)
    (rankOfNature : ∀ x, naturallyGood x → ranked x)
    (contrast : naturallyGood innocent ∧ ¬ wicked innocent)
    : (ranked fallen ∧ wicked fallen) ∧ (naturallyGood innocent ∧ ¬ wicked innocent) ∧ ¬ (∀ x, ranked x → wicked x) := by
  have h := Lombard.a_privative_fault_requires_the_good_nature_of_the_one_who_is_wicked fallen naturallyGood defective wicked vice corrupt subject
  exact ⟨⟨rankOfNature _ h.1.1,h.1.2⟩,contrast,fun f => contrast.2 (f _ (rankOfNature _ contrast.1))⟩

/-- ST I. 109.1, ad 2 God’s ordering and the rebel’s use. -/
theorem the_order_intended_by_the_ruler_and_the_end_intended_by_the_agent_can_differ_in_one_and_the_same_operation
    (Agent End : Type)
    (god rebel : Agent)
    (divineEnd wickedEnd : End)
    (intention : Agent → End)
    (rule : intention god = divineEnd)
    (misuse : intention rebel = wickedEnd)
    (opposed : divineEnd ≠ wickedEnd)
    : intention god ≠ intention rebel ∧ god ≠ rebel ∧ ¬ (∀ x, intention x = divineEnd) := by
  have d : intention god ≠ intention rebel := fun e => opposed (rule.symm.trans (e.trans misuse))
  exact ⟨d,fun e => d (congrArg intention e),fun f => opposed ((f rebel).symm.trans misuse)⟩

/-- ST I. 109.1, ad 3 Why certain titles cease to apply. -/
theorem the_three_names_requiring_charity_indwelling_or_freedom_are_excluded_by_their_three_opposed_defects
    (Spirit : Type)
    (fallen : Spirit)
    (seraph throne dominion prince charity indwelling free : Spirit → Prop)
    (conditions : (∀ a, seraph a → charity a) ∧ (∀ a, throne a → indwelling a) ∧ (∀ a, dominion a → free a))
    (loss : ¬ charity fallen ∧ ¬ indwelling fallen ∧ ¬ free fallen)
    (paul : prince fallen)
    : (¬ seraph fallen ∧ ¬ throne fallen ∧ ¬ dominion fallen) ∧ (∃ a, prince a ∧ ¬ dominion a) := by
  have d : ¬ dominion fallen := fun h => loss.2.2 (conditions.2.2 _ h)
  exact ⟨⟨fun h => loss.1 (conditions.1 _ h),fun h => loss.2.1 (conditions.2.1 _ h),d⟩,fallen,paul,d⟩

end Aquinas.Prima
