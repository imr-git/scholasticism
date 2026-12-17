import Scholasticism.Aquinas.HealthPossessionAndTheOrderOfAnArmy

namespace Aquinas.Prima

/-- ST I. 103.3, arg. 1 The diversity of governed effects. -/
theorem one_plan_can_assign_a_defeasible_cause_to_one_effect_and_a_necessary_cause_to_another
    (Event Cause : Type)
    (first second : Event)
    (plannedNec plannedCont occursNec occursCont : Event → Prop)
    (assigned : Cause → Event → Prop)
    (necessary contingent : Cause → Prop)
    (fixed : ∀ x, plannedNec x → (∃ c, assigned c x ∧ necessary c))
    (openCase : ∀ x, plannedCont x → (∃ c, assigned c x ∧ contingent c))
    (effect : ∀ c x, assigned c x → (necessary c → occursNec x) ∧ (contingent c → occursCont x))
    (intention : plannedNec first ∧ plannedCont second)
    (opposed : ∀ x, occursNec x → ¬ occursCont x)
    : (occursNec first ∧ occursCont second) ∧ first ≠ second := by
  have h := providence_orders_different_modes_of_event Event Cause plannedNec plannedCont occursNec occursCont assigned necessary contingent fixed openCase effect
  have n := h.1 _ intention.1
  have c := h.2 _ intention.2
  exact ⟨⟨n,c⟩,fun e => opposed _ n (e ▸ c)⟩

/-- ST I. 103.3, arg. 2 Does opposition imply a fault in governance?. -/
theorem opposition_between_immediate_tendencies_can_occur_even_where_neither_lack_of_skill_nor_lack_of_power_is_granted_to_the_governor
    (Thing End : Type)
    (hot cold : Thing)
    (near far : Thing → End)
    (unskilled weak : Prop)
    (sources : ¬ unskilled ∧ ¬ weak)
    (contrary : near hot ≠ near cold)
    (unity : far hot = far cold)
    : (near hot ≠ near cold ∧ far hot = far cold) ∧ ¬ ((near hot ≠ near cold) → (unskilled ∨ weak)) := by
  exact ⟨⟨contrary,unity⟩,fun h => (h contrary).elim sources.1 sources.2⟩

/-- ST I. 103.3, arg. 3 The scope of Ecclesiastes’ pair. -/
theorem a_companion_who_can_lift_one_who_falls_exemplifies_the_advantage_of_two_in_a_need_that_a_single_person_cannot_meet
    (Need : Type)
    (lifting : Need)
    (alone pair fullyAble : Need → Prop)
    (fall : ¬ alone lifting)
    (companion : pair lifting)
    (full : ∀ n, fullyAble n)
    : (∃ n, pair n ∧ ¬ alone n) ∧ ¬ (∃ n, pair n ∧ ¬ fullyAble n) := by
  exact ⟨⟨lifting,companion,fall⟩,fun ⟨n,_,lacks⟩ => lacks (full n)⟩

/-- ST I. 103.3, s. c. One God and one Lord. -/
theorem the_unique_divine_lord_excludes_two_independent_divine_governors_without_excluding_the_personal_distinctions_in_pauls_confession
    (Being : Type)
    (lord : Being)
    (divine independentRuler : Being → Prop)
    (unity : divine lord ∧ (∀ b, divine b → b = lord))
    (meaning : ∀ b, independentRuler b → divine b)
    (rule : independentRuler lord)
    : (∃ b, independentRuler b) ∧ ¬ (∃ a b, independentRuler a ∧ independentRuler b ∧ a ≠ b) := by
  have h := the_shema_confesses_one_lord_and_excludes_two_distinct_strictly_divine_subjects_on_that_reading Being lord divine unity
  exact ⟨⟨lord,rule⟩,fun ⟨a,b,x,y,d⟩ => h.2 ⟨a,b,meaning _ x,meaning _ y,d⟩⟩

/-- ST I. 103.3, co. Why a plurality of rulers still needs unity. -/
theorem a_coordination_required_between_distinct_supreme_governors_would_deprive_each_of_the_claim_to_be_an_underived_unifier
    (Being : Type)
    (god : Being)
    (orders ultimate : Being → Prop)
    (concord : Being → Being → Prop)
    (oneOrder : ∀ x y, orders x → orders y → x ≠ y → concord x y)
    (derivative : ∀ x y, concord x y → ¬ ultimate x)
    (first : orders god ∧ ultimate god)
    : (∀ p, orders p → p = god) ∧ ¬ (∃ x y, orders x ∧ orders y ∧ x ≠ y) := by
  have h := one_common_order_demands_a_primary_uniting_cause_on_the_articles_causal_principle Being orders ultimate concord oneOrder derivative
  have onlyOne : ∀ p, orders p → p = god := fun p hp => (h god p first.1 hp first.2).symm
  exact ⟨onlyOne,fun ⟨x,y,xr,yr,ne⟩ => ne ((onlyOne _ xr).trans (onlyOne _ yr).symm)⟩

/-- ST I. 103.3, co. Boethius on a thing’s resistance to division. -/
theorem the_unity_sought_by_a_composite_depends_on_the_continuance_of_the_parts_as_one_whole
    (Stage : Type)
    (intact dissolved : Stage)
    (partsPresent united lives : Stage → Prop)
    (substrate : partsPresent intact ∧ partsPresent dissolved)
    (cohesion : united intact ∧ ¬ united dissolved)
    (presentLife : lives intact)
    (requirement : ∀ t, lives t → united t)
    : (lives intact ∧ ¬ lives dissolved) ∧ ¬ (∀ t, partsPresent t → lives t) := by
  have n := fun h => cohesion.2 (requirement _ h)
  exact ⟨⟨presentLife,n⟩,fun all => n (all _ substrate.2)⟩

/-- ST I. 103.3, ad 1 The recipient of motion. -/
theorem different_receivers_can_have_different_motions_under_one_mover_without_a_difference_in_the_identity_of_the_mover
    (Effect Source Mode : Type)
    (a b : Effect)
    (origin : Effect → Source)
    (received : Effect → Mode)
    (one : origin a = origin b)
    (capacities : received a ≠ received b)
    : a ≠ b ∧ ¬ (∀ x y, origin x = origin y → received x = received y) := by
  exact ⟨fun e => capacities (congrArg received e),fun all => capacities (all _ _ one)⟩

/-- ST I. 103.3, ad 2 Contraries within an order. -/
theorem the_two_things_which_disagree_in_their_immediate_ends_can_still_agree_as_to_one_last_end
    (Thing Goal : Type)
    (a b : Thing)
    (immediate ultimate : Thing → Goal)
    (opposition : immediate a ≠ immediate b)
    (community : ultimate a = ultimate b)
    : (immediate a ≠ immediate b ∧ ultimate a = ultimate b) ∧ ¬ (∀ x y, ultimate x = ultimate y → immediate x = immediate y) := by
  exact ⟨⟨opposition,community⟩,fun all => opposition (all _ _ community)⟩

/-- ST I. 103.3, ad 3 What addition could improve. -/
theorem the_addition_of_a_particular_good_can_meet_an_outstanding_need_while_nothing_needed_can_be_added_to_an_all_sufficient_good
    (Need : Type)
    (burden : Need)
    (alone pair complete : Need → Prop)
    (need : ¬ alone burden)
    (relief : pair burden)
    (sufficiency : ∀ n, complete n)
    : (∃ n, pair n ∧ ¬ alone n) ∧ (∀ n, pair n → complete n) ∧ ¬ (∃ n, pair n ∧ ¬ complete n) := by
  have h := a_companion_who_can_lift_one_who_falls_exemplifies_the_advantage_of_two_in_a_need_that_a_single_person_cannot_meet Need burden alone pair complete need relief sufficiency
  exact ⟨h.1,fun n _ => sufficiency _,h.2⟩

end Aquinas.Prima
