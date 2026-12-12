import Scholasticism.Aquinas.ErasureAndTheKnowledgeOfDatedEvents

namespace Aquinas.Prima

/-- ST I. 25.1, arg. 1 The proposed symmetry with prime matter. -/
theorem the_symmetry_with_prime_matter_excludes_every_power_only_if_every_power_is_receptive
    (Kind : Type)
    (god matter : Kind)
    (actual receptive powerful : Kind → Prop)
    (matterAlone : receptive matter ∧ ¬ actual matter)
    (firstAgent : actual god ∧ ¬ receptive god)
    (correspondence : ∀ x, powerful x → receptive x)
    : god ≠ matter ∧ ¬ powerful god := by
  exact ⟨fun eq => matterAlone.2 (eq ▸ firstAgent.1),fun h => firstAgent.2 (correspondence _ h)⟩

/-- ST I. 25.1, arg. 2 The better actuality. -/
theorem a_strictly_better_actualization_of_every_power_would_exclude_any_power_identical_with_the_highest_good
    (Kind : Type)
    (god : Kind)
    (divinePower : Kind → Prop)
    (operation : Kind → Kind)
    (better : Kind → Kind → Prop)
    (identity : ∀ p, divinePower p → p = god)
    (superiority : ∀ p, divinePower p → better (operation p) p)
    (unsurpassed : ∀ x, ¬ better x god)
    : ¬ (∃ p, divinePower p) := by
  rintro ⟨p,h⟩
  have q := superiority p h
  rw [identity p h] at q
  exact unsurpassed _ q

/-- ST I. 25.1, arg. 3 A principle of which operation. -/
theorem a_real_origin_of_the_immanent_operation_would_be_a_real_origin_of_the_unoriginated_essence
    (Kind : Type)
    (operation essence : Kind)
    (principleOf : Kind → Kind → Prop)
    (divinePower : Kind → Prop)
    (immanence : operation = essence)
    (unoriginated : ∀ p, ¬ principleOf p essence)
    (proposed : ∀ p, divinePower p → principleOf p operation)
    : ¬ (∃ p, divinePower p) := by
  rintro ⟨p,h⟩
  exact unoriginated p (immanence ▸ proposed p h)

/-- ST I. 25.1, arg. 4 The explanatory work of knowledge and will. -/
theorem joint_direction_and_command_leave_no_unassigned_effect_from_which_to_infer_an_additional_principle
    (Kind : Type)
    (effect directed commanded unexplained : Kind → Prop)
    (knowledge : ∀ e, effect e → directed e)
    (will : ∀ e, effect e → commanded e)
    (gap : ∀ e, unexplained e → ¬ (directed e ∧ commanded e))
    : ¬ (∃ e, effect e ∧ unexplained e) := by
  rintro ⟨e,h,g⟩
  exact gap e g ⟨knowledge e h,will e h⟩

/-- ST I. 25.1, s. c. The addressee of the psalm. -/
theorem the_psalms_address_supplies_a_counterexample_to_denial_of_all_divine_power
    (Kind : Type)
    (god lord : Kind)
    (mighty faithful : Kind → Prop)
    (address : lord = god)
    (praise : mighty lord ∧ faithful lord)
    : (mighty god ∧ faithful god) ∧ ¬ (∀ x, x = god → ¬ mighty x) := by
  subst lord
  exact ⟨praise,fun r => r _ rfl praise.1⟩

/-- ST I. 25.1, co. The agent and the recipient. -/
theorem a_perfection_in_act_can_be_imparted_while_no_perfection_is_open_to_passive_acquisition
    (Person Kind : Type)
    (god : Person)
    (perfection : Kind)
    (actual imparts receives lacks : Person → Kind → Prop)
    (possessed : actual god perfection)
    (agency : ∀ x f, actual x f → imparts x f)
    (reception : ∀ x f, receives x f → lacks x f)
    (fullness : ∀ f, ¬ lacks god f)
    : imparts god perfection ∧ (∀ f, ¬ receives god f) := by
  have noReception : ∀ f, ¬ receives god f := fun f h => fullness f (reception _ _ h)
  have h := active_power_and_absence_of_passive_potency Person Kind god actual imparts receives agency noReception perfection possessed
  exact ⟨h.1,noReception⟩

/-- ST I. 25.1, co. The physician as agent and patient. -/
theorem one_physician_can_heal_himself_under_two_roles_without_identifying_activity_and_receptivity
    (Person Kind : Type)
    (doctor : Person)
    (asPhysician asPatient : Kind)
    (wearer : Kind → Person)
    (heals : Kind → Kind → Prop)
    (distinct : asPhysician ≠ asPatient)
    (roles : wearer asPhysician = doctor ∧ wearer asPatient = doctor)
    (treatment : heals asPhysician asPatient)
    : (∃ r s, heals r s ∧ wearer r = wearer s ∧ r ≠ s) ∧ ¬ (∀ r s, wearer r = wearer s → r = s) := by
  have same := roles.1.trans roles.2.symm
  exact ⟨⟨_,_,treatment,same,distinct⟩,fun r => distinct (r _ _ same)⟩

/-- ST I. 25.1, ad 1 Where the symmetry fails. -/
theorem a_counterinstance_from_an_active_principle_invalidates_the_exhaustive_receptive_reading_of_power
    (Person Kind : Type)
    (god : Person)
    (perfection : Kind)
    (actual imparts receives lacks : Person → Kind → Prop)
    (possessed : actual god perfection)
    (agency : ∀ x f, actual x f → imparts x f)
    (reception : ∀ x f, receives x f → lacks x f)
    (fullness : ∀ f, ¬ lacks god f)
    : ¬ (∀ f, imparts god f → receives god f) := by
  have h := a_perfection_in_act_can_be_imparted_while_no_perfection_is_open_to_passive_acquisition Person Kind god perfection actual imparts receives lacks possessed agency reception fullness
  exact fun r => h.2 _ (r _ h.1)

/-- ST I. 25.1, ad 2 Identity precludes comparison by strict superiority. -/
theorem identity_of_divine_act_and_power_excludes_a_strict_ranking_of_one_above_the_other
    (Kind : Type)
    (operation power essence : Kind)
    (better : Kind → Kind → Prop)
    (identities : operation = essence ∧ power = essence)
    (strictness : ∀ x, ¬ better x x)
    : operation = power ∧ ¬ better operation power := by
  have same := identities.1.trans identities.2.symm
  exact ⟨same,fun h => strictness _ (same ▸ h)⟩

/-- ST I. 25.1, ad 3 The immanent act and its effect. -/
theorem an_originating_principle_for_an_external_effect_can_be_the_same_reality_as_the_unoriginated_operation
    (Kind : Type)
    (power operation essence effect : Kind)
    (originates : Kind → Kind → Prop)
    (realIdentity : power = essence ∧ operation = essence)
    (production : originates power effect)
    (unoriginated : ∀ p, ¬ originates p essence)
    : originates essence effect ∧ ¬ originates power operation ∧ effect ≠ operation := by
  rcases realIdentity with ⟨rfl,rfl⟩
  exact ⟨production,unoriginated _,fun h => unoriginated _ (h ▸ production)⟩

/-- ST I. 25.1, ad 4 What power contributes to the explanation. -/
theorem direction_command_and_execution_can_name_one_principle_without_identical_explanatory_senses
    (Person Kind : Type)
    (god : Person)
    (knowledge will power : Kind)
    (denotes : Kind → Person)
    (sense : Kind → Kind)
    (synonymous : Kind → Kind → Prop)
    (reference : denotes knowledge = god ∧ denotes will = god ∧ denotes power = god)
    (different : sense knowledge ≠ sense power)
    (names : ∀ a c, synonymous a c → sense a = sense c)
    : (denotes knowledge = denotes power ∧ denotes will = denotes power) ∧ ¬ synonymous knowledge power := by
  have h := one_referent_diverse_conceptions Person Kind Kind god knowledge power denotes sense synonymous reference.1 reference.2.2 different names
  exact ⟨⟨h.1,reference.2.1.trans reference.2.2.symm⟩,h.2⟩

end Aquinas.Prima
