import Scholasticism.Aquinas.NatureFaultAndGoodwillDisputed
import Scholasticism.Lombard.RibAndImmortalityArguments
import Scholasticism.Aquinas.TheShepherdsFreeSubjectsAndTheServiceOfCounsel

namespace Aquinas.Prima

/-- ST I. 97.1, arg. 1 Mortality in a definition. -/
theorem mortality_in_the_definition_of_the_human_species_is_compatible_with_the_prevention_of_death_on_a_given_course
    (State : Type)
    (adam : State)
    (obedient endowed preserved dissoluble : State → Prop)
    (serves : obedient adam)
    (gift : endowed adam)
    (material : dissoluble adam)
    (protection : ∀ t, obedient t → endowed t → preserved t)
    : (preserved adam ∧ dissoluble adam) ∧ ¬ (∀ t, dissoluble t → ¬ preserved t) := by
  have h := conditional_preservation_differs_from_intrinsic_indissolubility State adam obedient endowed preserved dissoluble serves gift material protection
  exact ⟨h,fun all => all _ h.2 h.1⟩

/-- ST I. 97.1, arg. 2 Aristotle’s generic difference. -/
theorem a_change_in_the_presence_of_a_preserving_gift_need_not_be_a_change_of_the_bodys_natural_kind
    (Stage Species : Type)
    (early late : Stage)
    (kind : Stage → Species)
    (preserved : Stage → Prop)
    (identity : kind early = kind late)
    (change : preserved early ∧ ¬ preserved late)
    : early ≠ late ∧ kind early = kind late ∧ ¬ (∀ x y, kind x = kind y → preserved x → preserved y) := by
  exact ⟨fun e => change.2 (e ▸ change.1),identity,fun all => change.2 (all _ _ identity change.1)⟩

/-- ST I. 97.1, arg. 3 Which effect of grace returns?. -/
theorem recovery_of_remitting_grace_does_not_entail_recovery_of_every_benefit_before_the_fall
    (Stage : Type)
    (first penitent : Stage)
    (grace bodilyProtection remitted : Stage → Prop)
    (earlier : grace first ∧ bodilyProtection first)
    (later : grace penitent ∧ remitted penitent ∧ ¬ bodilyProtection penitent)
    : (grace first ∧ grace penitent) ∧ first ≠ penitent ∧ ¬ (∀ x, grace x → bodilyProtection x) := by
  exact ⟨⟨earlier.1,later.1⟩,fun e => later.2.2 (e ▸ earlier.2),fun all => later.2.2 (all _ later.1)⟩

/-- ST I. 97.1, arg. 4 The promise in the Apocalypse. -/
theorem a_future_promise_of_irrevocable_life_does_not_exclude_an_earlier_conditional_freedom_from_death
    (State : Type)
    (trial reward : State)
    (dies canDie : State → Prop)
    (test : ¬ dies trial ∧ canDie trial)
    (glorious : ¬ canDie reward)
    (actuality : ∀ t, dies t → canDie t)
    : (¬ dies trial ∧ ¬ dies reward) ∧ trial ≠ reward ∧ ¬ (∀ t, ¬ dies t → ¬ canDie t) := by
  exact ⟨⟨test.1,fun h => glorious (actuality _ h)⟩,fun e => glorious (e ▸ test.2),fun h => h _ test.1 test.2⟩

/-- ST I. 97.1, s. c. Death entered through sin. -/
theorem the_entry_of_human_death_through_sin_excludes_prior_death_under_the_same_kind_of_historical_dependence
    (Period : Type)
    (first afterFault : Period)
    (humanSin humanDeath : Period → Prop)
    (innocent : ¬ humanSin first)
    (entry : humanDeath afterFault)
    (paul : ∀ t, humanDeath t → humanSin t)
    : ¬ humanDeath first ∧ humanSin afterFault ∧ first ≠ afterFault := by
  have n := fun h => innocent (paul _ h)
  exact ⟨n,paul _ entry,fun e => n (e ▸ entry)⟩

/-- ST I. 97.1, co. The two cases on the side of matter. -/
theorem the_angel_and_the_heavenly_body_exclude_material_corruption_for_different_reasons_in_the_physics_used_by_aquinas
    (Being Form : Type)
    (angel sky : Being)
    (current : Form)
    (angelic corruptible losesForm material : Being → Prop)
    (receives : Being → Form → Prop)
    (first : angelic angel)
    (loss : ∀ x, corruptible x → losesForm x)
    (subject : ∀ x, losesForm x → material x)
    (subsists : ∀ x, angelic x → ¬ material x)
    (corporeal : material sky)
    (one : ∀ f, receives sky f → f = current)
    (change : corruptible sky → (∃ f, receives sky f ∧ f ≠ current))
    : (¬ corruptible angel ∧ ¬ corruptible sky) ∧ ¬ (∀ x, ¬ corruptible x → ¬ material x) := by
  have an := a_subsisting_form_is_naturally_incorruptible Being angelic corruptible losesForm material loss subject subsists angel first
  have sk : ¬ corruptible sky := by
    intro c
    obtain ⟨f,possible,other⟩ := change c
    exact other (one _ possible)
  exact ⟨⟨an,sk⟩,fun all => all _ sk corporeal⟩

/-- ST I. 97.1, co. The mode of incorruption through glory. -/
theorem the_risen_bodys_reception_of_incorruption_does_not_assign_to_the_body_the_act_of_enjoying_god
    (Human Body : Type)
    (saint : Human)
    (enjoys : Human → Prop)
    (bodyOf : Human → Body)
    (incorrupt bodilyFruition : Body → Prop)
    (fruition : enjoys saint)
    (overflow : ∀ p, enjoys p → incorrupt (bodyOf p))
    (distinctMode : ¬ bodilyFruition (bodyOf saint))
    : (∃ b, incorrupt b ∧ ¬ bodilyFruition b) ∧ ¬ (∀ b, incorrupt b → bodilyFruition b) := by
  have h := Aquinas.NatureFaultAndGoodwillDisputed.bodily_participation_in_beatitude_can_be_consequent_on_the_souls_fruition enjoys bodyOf incorrupt bodilyFruition saint fruition overflow distinctMode
  obtain ⟨body,health,without⟩ := h
  exact ⟨⟨body,health,without⟩,fun all => without (all _ health)⟩

/-- ST I. 97.1, co. The witness and the additional causal premise. -/
theorem the_external_preservation_recounted_in_ambrosiaster_can_be_derived_without_his_assigning_an_inherent_supernatural_power_to_the_soul
    (Course : Type)
    (faithful : Course)
    (obeys access eats preserved : Course → Prop)
    (innocence : obeys faithful)
    (permission : ∀ c, obeys c → access c)
    (use : ∀ c, access c → eats c)
    (fruit : ∀ c, eats c → preserved c)
    : (access faithful ∧ preserved faithful) ∧ (∃ inward : Course → Prop, preserved faithful ∧ ¬ inward faithful) ∧ (∃ inward : Course → Prop, preserved faithful ∧ inward faithful) := by
  have permissionGiven := permission _ innocence
  have p := fruit _ (use _ permissionGiven)
  exact ⟨⟨permissionGiven,p⟩,⟨fun _ => False,p,fun h => h⟩,⟨fun _ => True,p,True.intro⟩⟩

/-- ST I. 97.1, ad 1 A common answer on natural incorruptibility. -/
theorem the_single_reply_to_the_first_two_objections_leaves_intrinsic_mortality_in_place_under_an_extrinsic_preservation
    (State : Type)
    (adam : State)
    (obedient endowed preserved dissoluble : State → Prop)
    (serves : obedient adam)
    (gift : endowed adam)
    (material : dissoluble adam)
    (protection : ∀ t, obedient t → endowed t → preserved t)
    : (dissoluble adam ∧ preserved adam) ∧ ¬ (∀ t, preserved t → ¬ dissoluble t) := by
  have h := mortality_in_the_definition_of_the_human_species_is_compatible_with_the_prevention_of_death_on_a_given_course State adam obedient endowed preserved dissoluble serves gift material protection
  exact ⟨⟨h.1.2,h.1.1⟩,fun all => all _ h.1.1 h.1.2⟩

/-- ST I. 97.1, ad 3 The order of restoration. -/
theorem forgiveness_and_the_capacity_for_merit_after_repentance_can_precede_the_body_repaired_in_christ
    (Stage : Type)
    (penance resurrection : Stage)
    (forgiven canMerit restoredBody : Stage → Prop)
    (penitent : forgiven penance ∧ canMerit penance ∧ ¬ restoredBody penance)
    (consummation : restoredBody resurrection)
    : (forgiven penance ∧ canMerit penance) ∧ penance ≠ resurrection ∧ ¬ (∀ t, forgiven t → restoredBody t) := by
  exact ⟨⟨penitent.1,penitent.2.1⟩,fun e => penitent.2.2 (e ▸ consummation),fun h => penitent.2.2 (h _ penitent.1)⟩

/-- ST I. 97.1, ad 4 The condition and the reward. -/
theorem the_conditional_preservation_of_the_obedient_is_weaker_than_the_glorified_persons_exclusion_of_death_on_every_course
    (Course : Type)
    (steadfast fault : Course)
    (obeys dies : Course → Prop)
    (openCase : obeys steadfast)
    (condition : ∀ x, obeys x → ¬ dies x)
    (fallen : dies fault)
    : (∃ x, obeys x ∧ ¬ dies x) ∧ ¬ obeys fault ∧ ¬ (∀ x, ¬ dies x) := by
  have h := Lombard.being_able_to_avoid_death_and_being_unable_to_die_under_an_obedience_condition_have_different_modal_force obeys dies ⟨steadfast,openCase⟩
  exact ⟨h.1 condition,fun f => condition _ f fallen,fun universal => universal _ fallen⟩

end Aquinas.Prima
