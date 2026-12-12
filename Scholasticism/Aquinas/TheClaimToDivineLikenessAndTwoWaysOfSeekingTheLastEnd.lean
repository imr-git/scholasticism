import Scholasticism.Aquinas.InstigatingAnActAndDesiringItsObject
import Scholasticism.Aquinas.AnalogicalLikeness

namespace Aquinas.Prima

/-- ST I. 63.3, arg. 1 The finite and the infinite. -/
theorem the_impossibility_of_a_finite_subject_equalling_the_infinite_excludes_a_choice_of_equality_when_choice_requires_an_apprehensible_possible_object
    (Kind : Type)
    (actual : Kind)
    (admissible finite infinite equalAt : Kind → Prop)
    (choosesEquality : Prop)
    (present : admissible actual)
    (created : ∀ w, admissible w → finite w)
    (opposed : ∀ w, finite w → ¬ infinite w)
    (identity : ∀ w, equalAt w → infinite w)
    (deliberation : choosesEquality → (∃ w, admissible w ∧ equalAt w))
    : ¬ equalAt actual ∧ ¬ choosesEquality := by
  have no : ∀ w, admissible w → ¬ equalAt w := fun w a e => opposed _ (created _ a) (identity _ e)
  exact ⟨no _ present,fun c => (deliberation c).elim fun w h => no _ h.1 h.2⟩

/-- ST I. 63.3, arg. 2 A fitting end and a fitting pursuit. -/
theorem a_natural_end_of_likeness_excludes_fault_in_every_way_of_pursuing_it_only_if_the_end_alone_makes_each_pursuit_orderly
    (Kind : Type)
    (likeness : Kind)
    (naturalEnd : Kind → Prop)
    (seeks right : Kind → Kind → Prop)
    (endOfNature : naturalEnd likeness)
    (sufficiency : ∀ k a, naturalEnd k → seeks a k → right a k)
    : ∀ a, seeks a likeness → right a likeness := by
  exact fun a h => sufficiency _ _ endOfNature h

/-- ST I. 63.3, arg. 3 Choice, wish and deliberation. -/
theorem superior_discernment_excludes_choosing_impossible_equality_when_the_choice_must_come_with_a_judgment_of_possibility
    (Person Kind : Type)
    (angel human : Person)
    (equality : Kind)
    (chooses considersPossible : Person → Kind → Prop)
    (impossible : Kind → Prop)
    (judgment : impossible equality)
    (humanLimit : ∀ k, impossible k → ¬ considersPossible human k)
    (wisdom : ∀ k, impossible k → ¬ considersPossible human k → ¬ considersPossible angel k)
    (action : ∀ p k, chooses p k → considersPossible p k)
    : ¬ chooses human equality ∧ ¬ chooses angel equality := by
  have h := humanLimit _ judgment
  have a := wisdom _ judgment h
  exact ⟨fun x => h (action _ _ x),fun x => a (action _ _ x)⟩

/-- ST I. 63.3, s. c. Who speaks in Isaiah’s taunt?. -/
theorem isaiahs_taunt_can_be_applied_to_the_rebel_angel_without_identifying_the_kings_nature_with_the_angels_or_proving_equality_with_god
    (Person : Type)
    (king spirit god : Person)
    (claimsAscent claimsLikeness : Person → Prop)
    (equalNature : Person → Person → Prop)
    (oracle : claimsAscent king ∧ claimsLikeness king)
    (reading : ∀ p, claimsAscent p → claimsLikeness p → claimsLikeness spirit)
    (nature : ¬ equalNature spirit god)
    : (claimsLikeness spirit ∧ ¬ equalNature spirit god) ∧ ¬ (∀ p, claimsLikeness p → equalNature p god) := by
  have demand := reading _ oracle.1 oracle.2
  exact ⟨⟨demand,nature⟩,fun general => nature (general _ demand)⟩

/-- ST I. 63.3, s. c. The title sought by a rebel. -/
theorem ambrosiasters_rebel_can_seek_the_divine_title_while_both_his_claim_to_power_and_his_actual_nature_fall_short_of_divine_equality
    (Person : Type)
    (rebel : Person)
    (demandsTitle claimsRule hasRight equalNature : Person → Prop)
    (witness : demandsTitle rebel)
    (usurpation : claimsRule rebel ∧ ¬ hasRight rebel)
    (divine : ∀ p, equalNature p → hasRight p)
    : (demandsTitle rebel ∧ claimsRule rebel ∧ ¬ equalNature rebel) ∧ ¬ (∀ p, demandsTitle p → equalNature p) := by
  have n := fun h => usurpation.2 (divine _ h)
  exact ⟨⟨witness,usurpation.1,n⟩,fun all => n (all _ witness)⟩

/-- ST I. 63.3, co. Imitation of a higher cause. -/
theorem the_likeness_of_a_created_effect_to_god_can_be_real_while_its_nature_is_never_equal_to_the_nature_it_imitates
    (Person : Type)
    (angel god highest : Person)
    (creature : Person → Prop)
    (peer imitates : Person → Person → Prop)
    (choosesEquality : Person → Prop)
    (subject : creature angel)
    (limit : ¬ peer highest god)
    (rank : ∀ p, creature p → peer p god → peer highest god)
    (effect : ∀ p, creature p → imitates p god)
    (discernment : ∀ p, choosesEquality p → peer p god)
    : (imitates angel god ∧ ¬ peer angel god) ∧ ¬ choosesEquality angel := by
  have h := Aquinas.AnalogicalLikeness.denying_peer_likeness_to_the_highest_creatures_leaves_causal_imitation_open god highest creature peer imitates limit rank effect angel subject
  exact ⟨⟨h.2,h.1⟩,fun c => h.1 (discernment _ c)⟩

/-- ST I. 63.3, co. Why Aquinas compares a donkey and a horse. -/
theorem an_increase_in_an_accident_of_one_subject_preserves_the_subject_in_a_way_a_change_to_another_nature_does_not
    (Kind : Type)
    (growth replacement : Kind)
    (preservesSelf changeOfNature naturallyWilled : Kind → Prop)
    (accident : preservesSelf growth)
    (substantial : changeOfNature replacement)
    (loss : ∀ k, changeOfNature k → ¬ preservesSelf k)
    (tendency : ∀ k, naturallyWilled k → preservesSelf k)
    : growth ≠ replacement ∧ ¬ naturallyWilled replacement ∧ ¬ (∀ k, changeOfNature k → preservesSelf k) := by
  have n := loss _ substantial
  exact ⟨fun e => n (e ▸ accident),fun w => n (tendency _ w),fun all => n (all _ substantial)⟩

/-- ST I. 63.3, co. One object under two descriptions of its source. -/
theorem receiving_justice_from_god_and_claiming_the_same_justice_by_ones_own_power_give_different_verdicts_for_one_desired_likeness
    (Kind : Type)
    (receiving claiming creating : Kind)
    (pursuesJustice trustsGiver selfSufficient properToGod suitable : Kind → Prop)
    (cases : pursuesJustice receiving ∧ pursuesJustice claiming)
    (routes : trustsGiver receiving ∧ selfSufficient claiming)
    (creation : properToGod creating)
    (right : ∀ k, pursuesJustice k → trustsGiver k → suitable k)
    (presumes : ∀ k, selfSufficient k → ¬ suitable k)
    (exclusive : ∀ k, properToGod k → ¬ suitable k)
    : (suitable receiving ∧ ¬ suitable claiming) ∧ ¬ suitable creating ∧ ¬ (∀ k, pursuesJustice k → suitable k) := by
  have n := presumes _ routes.2
  exact ⟨⟨right _ cases.1 routes.1,n⟩,exclusive _ creation,fun all => n (all _ cases.2)⟩

/-- ST I. 63.3, co. Two ways to claim beatitude for oneself. -/
theorem treating_a_natural_good_as_the_last_end_and_claiming_a_graced_end_by_nature_converge_on_self_sufficiency
    (Person : Type)
    (angel : Person)
    (substitutesEnd claimsByNature selfSufficiency claimsDominion existsAsCreature depends : Person → Prop)
    (readings : substitutesEnd angel ∨ claimsByNature angel)
    (first : ∀ p, substitutesEnd p → selfSufficiency p)
    (second : ∀ p, claimsByNature p → selfSufficiency p)
    (extension : ∀ p, selfSufficiency p → claimsDominion p)
    (actual : existsAsCreature angel)
    (participated : ∀ p, existsAsCreature p → depends p)
    : (selfSufficiency angel ∧ claimsDominion angel) ∧ depends angel := by
  have h := two_readings_of_the_aspiration_to_be_like_god Person angel substitutesEnd claimsByNature selfSufficiency readings first second
  exact ⟨⟨h,extension _ h⟩,participated _ actual⟩

/-- ST I. 63.3, co. What Anselm leaves undetermined. -/
theorem anselms_two_outcomes_distinguish_receiving_a_good_after_perseverance_from_seizing_it_before_it_is_due
    (Person Kind : Type)
    (faithful rebel : Person)
    (further : Kind)
    (perseveres seizes : Person → Prop)
    (receives : Person → Kind → Prop)
    (losesOriginal : Person → Prop)
    (histories : perseveres faithful ∧ seizes rebel)
    (gift : ∀ p, perseveres p → receives p further)
    (withheld : ∀ p, seizes p → ¬ receives p further)
    (forfeits : ∀ p, seizes p → losesOriginal p)
    : (receives faithful further ∧ ¬ receives rebel further) ∧ losesOriginal rebel ∧ faithful ≠ rebel := by
  have yes := gift _ histories.1
  have no := withheld _ histories.2
  exact ⟨⟨yes,no⟩,forfeits _ histories.2,fun h => no (h ▸ yes)⟩

end Aquinas.Prima
