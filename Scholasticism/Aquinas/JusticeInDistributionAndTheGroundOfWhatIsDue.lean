import Scholasticism.Aquinas.SignsAndSubordinateCausesInLombard

namespace Aquinas.Prima

/-- ST I. 21.1, arg. 1 Two species of moral virtue. -/
theorem excluding_temperance_excludes_justice_only_under_a_shared_condition_for_all_moral_virtues
    (Kind : Type)
    (temperance justice : Kind)
    (moral attributed : Kind → Prop)
    (division : moral temperance ∧ moral justice)
    (parity : ∀ x y, moral x → moral y → attributed x → attributed y)
    (excluded : ¬ attributed temperance)
    : ¬ attributed justice := fun h => excluded (parity _ _ division.2 division.1 h)

/-- ST I. 21.1, arg. 2 Counsel and mere pleasure. -/
theorem pauls_appeal_to_the_counsel_of_gods_will_excludes_justice_only_if_counsel_amounts_to_arbitrary_choice
    (Kind : Type)
    (divineWork counseled arbitrary just : Kind → Prop)
    (paul : ∀ x, divineWork x → counseled x)
    (transfer : ∀ x, counseled x → arbitrary x)
    (exclusion : ∀ x, arbitrary x → ¬ just x)
    : ∀ x, divineWork x → ¬ just x := fun x h => exclusion _ (transfer _ (paul _ h))

/-- ST I. 21.1, arg. 3 What counts as a debt?. -/
theorem rendering_what_is_due_would_require_a_prior_creditor_if_every_due_had_arisen_by_exchange
    (Kind : Type)
    (justWork rendersDue repaysCreditor : Kind → Prop)
    (account : ∀ x, justWork x → rendersDue x)
    (restriction : ∀ x, rendersDue x → repaysCreditor x)
    (firstGiver : ∀ x, ¬ repaysCreditor x)
    : ¬ (∃ x, justWork x) := fun ⟨x,h⟩ => firstGiver x (restriction _ (account _ h))

/-- ST I. 21.1, arg. 4 Boethius on goodness and justice. -/
theorem boethiuss_distinction_excludes_justice_from_the_simple_essence_only_if_action_and_essence_are_disjoint
    (Kind : Type)
    (justice : Kind)
    (respectsAct essential divine : Kind → Prop)
    (boethius : respectsAct justice)
    (dichotomy : ∀ x, respectsAct x → ¬ essential x)
    (simple : ∀ x, divine x → essential x)
    : ¬ divine justice := fun h => dichotomy _ boethius (simple _ h)

/-- ST I. 21.1, s. c. The Lord who loves just deeds. -/
theorem the_lord_is_the_subject_of_the_psalms_predication_of_righteousness
    (Kind : Type)
    (lord : Kind)
    (righteous lovesRighteousDeeds : Kind → Prop)
    (psalm : righteous lord ∧ lovesRighteousDeeds lord)
    : ∃ x, righteous x ∧ lovesRighteousDeeds x := ⟨lord,psalm⟩

/-- ST I. 21.1, co. A household as the model for distribution. -/
theorem an_ordered_distribution_to_natural_and_voluntary_subjects_can_be_just_without_repaying_an_earlier_gift
    (Kind : Type)
    (natural voluntary : Kind)
    (creature proportionate repays priorGift : Kind → Prop)
    (wards : creature natural ∧ creature voluntary)
    (government : ∀ x, creature x → proportionate x)
    (exchange : ∀ x, repays x → priorGift x)
    (first : ∀ x, ¬ priorGift x)
    : (proportionate natural ∧ proportionate voluntary) ∧ ¬ (∃ x, repays x) := by
  have h := distributive_justice_without_exchange Kind creature proportionate repays priorGift government exchange first
  exact ⟨⟨h.1 _ wards.1,h.1 _ wards.2⟩,fun ⟨x,r⟩ => h.2 x r⟩

/-- ST I. 21.1, ad 1 Passions and operations. -/
theorem justice_about_giving_and_temperance_about_desire_have_different_conditions_of_attribution
    (Kind : Type)
    (justice temperance : Kind)
    (requiresPassion concernsGiving proper : Kind → Prop)
    (temperate : requiresPassion temperance)
    (impassible : ∀ x, requiresPassion x → ¬ proper x)
    (distribution : concernsGiving justice)
    (adapted : ∀ x, concernsGiving x → proper x)
    : proper justice ∧ ¬ proper temperance ∧ justice ≠ temperance := by
  have j := adapted _ distribution
  have t := impassible _ temperate
  exact ⟨j,t,fun e => t (e ▸ j)⟩

/-- ST I. 21.1, ad 2 The intellect’s good as the will’s object. -/
theorem wisdom_as_the_internal_rule_of_the_divine_will_suffices_for_rectitude_without_a_superior_legislator
    (Kind : Type)
    (willed accordingToWisdom just : Kind → Prop)
    (legislator god : Kind)
    (superior : Kind → Kind → Prop)
    (intellectual : ∀ x, willed x → accordingToWisdom x)
    (rule : ∀ x, accordingToWisdom x → just x)
    (supremacy : ∀ x, ¬ superior x god)
    : (∀ x, willed x → just x) ∧ ¬ superior legislator god := ⟨fun x h => rule _ (intellectual _ h),supremacy _⟩

/-- ST I. 21.1, ad 3 Two orders of what is due. -/
theorem a_creature_can_receive_what_its_nature_requires_without_becoming_a_prior_creditor_of_god
    (Kind : Type)
    (hands human god : Kind)
    (orderedTo creditorOf : Kind → Kind → Prop)
    (designedFor dueTo : Kind → Kind → Prop)
    (nature : designedFor hands human)
    (institution : ∀ x y, designedFor x y → dueTo x y)
    (dependence : ∀ x y, creditorOf x y → orderedTo y x)
    (supreme : ¬ orderedTo god human)
    : dueTo hands human ∧ ¬ creditorOf human god := ⟨institution _ _ nature,fun h => supreme (dependence _ _ h)⟩

/-- ST I. 21.1, ad 3 Anselm’s two comparisons. -/
theorem anselms_two_respects_for_justice_distinguish_deserved_punishment_from_fitting_pardon
    (Kind : Type)
    (punishment pardon : Kind)
    (fitsDesert fitsGoodness just : Kind → Prop)
    (sentence : fitsDesert punishment)
    (clemency : fitsGoodness pardon ∧ ¬ fitsDesert pardon)
    (measures : (∀ x, fitsDesert x → just x) ∧ (∀ x, fitsGoodness x → just x))
    : (just punishment ∧ just pardon) ∧ ¬ (∀ x, just x → fitsDesert x) := by
  have p := measures.2 _ clemency.1
  exact ⟨⟨measures.1 _ sentence,p⟩,fun r => clemency.2 (r _ p)⟩

/-- ST I. 21.1, ad 4 The source of operation and the scope of goodness. -/
theorem the_source_of_a_just_act_can_be_essential_although_goodness_is_predicated_more_widely
    (Kind : Type)
    (divineBeing source creature : Kind)
    (actsJustly good just : Kind → Prop)
    (identity : source = divineBeing)
    (activity : actsJustly source)
    (perfection : good creature ∧ ¬ just creature)
    : actsJustly divineBeing ∧ ¬ (∀ x, good x → just x) := ⟨identity ▸ activity,fun r => perfection.2 (r _ perfection.1)⟩

end Aquinas.Prima
