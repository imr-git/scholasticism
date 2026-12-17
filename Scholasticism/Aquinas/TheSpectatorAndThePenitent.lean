import Scholasticism.Aquinas.MoralSorrow
import Scholasticism.Aquinas.WhenTearsAreBread
import Scholasticism.Lombard.RepentanceAndUndividedConversionArguments

namespace Aquinas.TheSpectatorAndThePenitent

/-- I-II.35.3 s.c., co. Consent and dissent can specify contrary
responses even when one response later occasions another. -/
theorem the_contrariety_of_two_responses_is_compatible_with_one_occasioning_another
    {A G : Type} (sorrow joy : A) (evil good : G) (target : A → G)
    (opposes : G → G → Prop) (contrary occasions : A → A → Prop)
    (dissent : target sorrow = evil) (consent : target joy = good)
    (objects : opposes evil good) (specifies : ∀ a b, opposes (target a) (target b) → contrary a b)
    (occasion : occasions sorrow joy) :
    (contrary sorrow joy ∧ occasions sorrow joy) ∧ ¬ (∀ a b, contrary a b → ¬ occasions a b) := by
  have formal := MoralSorrow.pain_and_delight_have_opposed_termini target opposes contrary
    sorrow joy good evil dissent consent objects specifies
  exact ⟨⟨formal,occasion⟩,fun law => law sorrow joy formal occasion⟩

/-- I-II.35.3 arg. 1 and ad 1. Seeking relief and accepting
hardship for a desired end are distinct intermediaries. The
application to consolation uses an express theological premise. -/
theorem present_mourning_and_willing_endurance_can_reach_consolation_by_different_routes
    {P : Type} (mourner pilgrim : P) (mournsSinOrDelay longsForConsolation bearsHardshipForIt seeksEnd merits consoled : P → Prop)
    (sorrow : mournsSinOrDelay mourner) (desire : longsForConsolation pilgrim) (accepted : bearsHardshipForIt pilgrim)
    (seeking : ∀ p, mournsSinOrDelay p → seeksEnd p) (first : ∀ p, mournsSinOrDelay p → seeksEnd p → merits p)
    (second : ∀ p, longsForConsolation p → bearsHardshipForIt p → merits p) (promise : ∀ p, merits p → consoled p) :
    (seeksEnd mourner ∧ consoled mourner) ∧ (bearsHardshipForIt pilgrim ∧ consoled pilgrim) := by
  have seeks := seeking mourner sorrow
  exact ⟨⟨seeks,promise mourner (first mourner sorrow seeks)⟩,
    accepted,promise pilgrim (second pilgrim desire accepted)⟩

/-- I-II.35.3 arg. 2 and ad 2. One can welcome being moved by a
play without welcoming the calamity which it represents. -/
theorem delight_in_being_moved_by_a_tragedy_does_not_require_wanting_its_misfortune :
    ∃ (grieves welcomes : Bool → Prop), grieves false ∧ ¬ welcomes false ∧ welcomes true ∧
      ¬ (∀ a, grieves a → welcomes a) := by
  exact ⟨fun a => a = false,fun a => a = true,rfl,by decide,rfl,
    fun law => (by decide : false ≠ true) (law false rfl)⟩

/-- I-II.35.3 ad 2. The absent friend and the currently experienced
love for the friend are available under distinct descriptions. -/
theorem tears_of_bereavement_can_make_love_present_without_restoring_the_friend
    {G : Type} (friend : G) (loved missing grieves remembers glad : G → Prop)
    (affection : loved friend) (away : missing friend) (loss : ∀ g, loved g → missing g → grieves g)
    (recall : ∀ g, grieves g → remembers g) (presence : ∀ g, loved g → remembers g → glad g) :
    (missing friend ∧ grieves friend ∧ glad friend) ∧ ¬ (∀ g, glad g → ¬ missing g) := by
  have memory := WhenTearsAreBread.a_beloved_absent_in_fact_can_be_present_in_the_thought_aroused_by_grief
    friend loved missing grieves remembers glad affection away loss recall presence
  exact ⟨⟨away,memory.1,memory.2.2.1⟩,memory.2.2.2⟩

/-- I-II.35.3 arg. 3 and ad 3. A penitent takes joy in a fitting
grief; in the reverse case someone now regrets a former pleasure.
The act of appraisal has the earlier response as its object. -/
theorem rejoicing_in_a_grief_and_regretting_a_pleasure_require_distinct_levels_of_appraisal
    {A : Type} (grief pleasure : A) (fitting misguided : A → Prop)
    (welcomes regrets : A → Prop) (sorrow : fitting grief) (former : misguided pleasure)
    (reflection : ∀ a, fitting a → welcomes a) (correction : ∀ a, misguided a → regrets a)
    (incompatible : ∀ a, fitting a → ¬ misguided a) :
    (welcomes grief ∧ regrets pleasure) ∧ grief ≠ pleasure := by
  exact ⟨⟨reflection grief sorrow,correction pleasure former⟩,
    fun same => incompatible pleasure (same ▸ sorrow) former⟩

/-- I-II.35.3 arg. 3. Lombard reproduces the penitential saying
and specifies the condition of perseverance for final sufficiency. -/
theorem joy_in_a_fitting_beginning_does_not_assert_the_final_perseverance_of_the_penitent
    {T : Type} (initial last : T) (genuine perseveres sufficient rejoices : T → Prop)
    (start : genuine initial) (interrupted : ¬ perseveres initial) (endures : perseveres last)
    (consummated : sufficient last) (condition : ∀ t, sufficient t → perseveres t)
    (goodStart : genuine initial → rejoices initial) :
    (rejoices initial ∧ ¬ sufficient initial) ∧ sufficient last ∧ ¬ (∀ t, genuine t → sufficient t) := by
  have stages := Lombard.continuing_sorrow_as_a_condition_of_perfected_penance_does_not_erase_the_initial_purpose
    initial last genuine perseveres sufficient start interrupted endures consummated condition
  exact ⟨⟨goodStart stages.1.1,stages.1.2⟩,stages.2.1.2,stages.2.2⟩

end Aquinas.TheSpectatorAndThePenitent
