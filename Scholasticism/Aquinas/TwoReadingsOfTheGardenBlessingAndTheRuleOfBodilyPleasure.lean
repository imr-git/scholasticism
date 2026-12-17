import Scholasticism.Lombard.GrowthAndTemptationArguments
import Scholasticism.Aquinas.TheGoodOfMorePersonsAndThePeacefulSharingOfGoods

namespace Aquinas.Prima

/-- ST I. 98.2, arg. 1 The Sadducees and the comparison with angels. -/
theorem angelic_likeness_of_the_mind_in_the_garden_would_exclude_marriage_only_if_every_such_likeness_extended_to_the_body
    (State : Type)
    (garden risen : State)
    (spiritualMind spiritualBody marriage : State → Prop)
    (similar : spiritualMind garden ∧ spiritualMind risen)
    (bodily : ¬ spiritualBody garden ∧ spiritualBody risen)
    (text : ∀ s, spiritualBody s → ¬ marriage s)
    : ¬ marriage risen ∧ garden ≠ risen ∧ ¬ (∀ s, spiritualMind s → spiritualBody s) := by
  exact ⟨text _ bodily.2,fun e => bodily.1 (e ▸ bodily.2),fun h => bodily.1 (h _ similar.1)⟩

/-- ST I. 98.2, arg. 2 The timetable in Genesis. -/
theorem nonexercise_of_a_mature_power_before_expulsion_excludes_its_exercise_but_does_not_establish_incapacity
    (Course : Type)
    (garden : Course)
    (capable used expelled waits : Course → Prop)
    (power : capable garden)
    (alternatives : expelled garden ∨ waits garden)
    (ends : ∀ c, expelled c → ¬ used c)
    (delay : ∀ c, waits c → ¬ used c)
    : ¬ used garden ∧ ¬ (∀ c, capable c → used c) := by
  have h := Lombard.the_unused_power_to_generate_is_compatible_with_either_reason_for_delay garden capable used expelled waits power alternatives ends delay
  exact ⟨h.2,fun all => h.2 (all _ h.1)⟩

/-- ST I. 98.2, arg. 3 The scope of the psalm’s comparison. -/
theorem the_psalms_comparison_to_unreasoning_animals_does_not_by_itself_forbid_every_act_that_humans_and_animals_share
    (Act : Type)
    (deed : Act)
    (shared ruled brutish : Act → Prop)
    (common : shared deed)
    (ordered : ruled deed)
    (moralReading : ∀ x, brutish x → ¬ ruled x)
    : (shared deed ∧ ¬ brutish deed) ∧ ¬ (∀ x, shared x → brutish x) := by
  have n := fun h => moralReading _ h ordered
  exact ⟨⟨common,n⟩,fun all => n (all _ common)⟩

/-- ST I. 98.2, arg. 4 Integrity as the disputed middle premise. -/
theorem a_prohibition_of_injury_excludes_every_generative_act_only_under_a_further_universal_that_each_such_act_injures
    (Act : Type)
    (occurs generative injures : Act → Prop)
    (integrity : ∀ x, occurs x → ¬ injures x)
    : (∀ x, generative x → injures x) → ¬ (∃ x, occurs x ∧ generative x) := by
  intro all h
  obtain ⟨x,actual,gen⟩ := h
  exact integrity _ actual (all _ gen)

/-- ST I. 98.2, s. c. 1 The timing of the purpose. -/
theorem the_creation_of_a_capacity_for_an_end_requires_an_innocent_use_only_if_its_natural_purpose_is_assigned_to_that_condition
    (State : Type)
    (original : State)
    (differentiated assigned fruitless union : State → Prop)
    (formed : differentiated original)
    (order : assigned original)
    (purpose : ∀ s, differentiated s → assigned s → ¬ union s → fruitless s)
    (wisdom : ¬ fruitless original)
    : union original ∧ ¬ fruitless original := by
  classical
  refine ⟨?_,wisdom⟩
  by_contra no
  exact wisdom (purpose _ formed order no)

/-- ST I. 98.2, s. c. 2 The particular help in Genesis 2. -/
theorem the_help_mentioned_in_genesis_can_name_a_shared_task_without_implying_that_one_partner_has_no_other_operation
    (Person Task : Type)
    (man woman : Person)
    (generation understanding : Task)
    (contributes : Person → Task → Prop)
    (shared : Task → Prop)
    (male : contributes man generation)
    (female : contributes woman generation)
    (distinct : man ≠ woman)
    (collaboration : ∀ t x y, contributes x t → contributes y t → x ≠ y → shared t)
    (intellectual : contributes woman understanding)
    (other : understanding ≠ generation)
    : shared generation ∧ ¬ (∀ t, contributes woman t → t = generation) := by
  have h := two_distinct_contributors_to_generation_can_share_that_task_while_each_still_has_an_operation_outside_it Person Task man woman generation understanding contributes shared male female distinct collaboration intellectual other
  exact ⟨h.1,h.2.2⟩

/-- ST I. 98.2, co. What Gregory’s example establishes. -/
theorem gregorys_many_angels_and_aquinass_garden_couple_agree_on_possible_increase_and_disagree_on_its_means
    (Reading : Type)
    (gregory aquinas : Reading)
    (increases maritalMeans alternateMeans : Reading → Prop)
    (nyssa : alternateMeans gregory ∧ ¬ maritalMeans gregory)
    (thomas : maritalMeans aquinas)
    (firstWay : ∀ r, alternateMeans r → increases r)
    (bodilyWay : ∀ r, maritalMeans r → increases r)
    : (increases gregory ∧ increases aquinas) ∧ gregory ≠ aquinas ∧ ¬ (∀ r, increases r → maritalMeans r) := by
  have g := firstWay _ nyssa.1
  exact ⟨⟨g,bodilyWay _ thomas⟩,fun e => nyssa.2 (e ▸ thomas),fun h => nyssa.2 (h _ g)⟩

/-- ST I. 98.2, co. The use and its disorder. -/
theorem the_power_of_generation_already_present_in_the_body_can_be_exercised_without_the_disorder_that_follows_sin
    (Course : Type)
    (garden : Course)
    (generation ordered disordered stain : Course → Prop)
    (proposed : generation garden ∧ ordered garden)
    (obedience : ∀ c, ordered c → ¬ disordered c)
    (disorderRequired : ∀ c, stain c → disordered c)
    : (generation garden ∧ ¬ stain garden) ∧ ¬ (∀ c, generation c → disordered c) := by
  have h := Lombard.the_objection_to_innocent_generation_requires_that_disorder_accompany_every_possible_exercise_of_the_power garden generation ordered disordered stain proposed obedience disorderRequired
  exact ⟨⟨h.1.1,h.1.2.2⟩,fun all => h.1.2.1 (all _ h.1.1)⟩

/-- ST I. 98.2, ad 1 Two senses of angelic life. -/
theorem a_likeness_shared_by_two_states_in_mind_does_not_carry_over_their_different_bodily_conditions
    (State : Type)
    (garden risen : State)
    (spiritualMind spiritualBody marriage : State → Prop)
    (similar : spiritualMind garden ∧ spiritualMind risen)
    (bodily : ¬ spiritualBody garden ∧ spiritualBody risen)
    (text : ∀ s, spiritualBody s → ¬ marriage s)
    : (spiritualMind garden ∧ ¬ spiritualBody garden) ∧ ¬ marriage risen ∧ garden ≠ risen := by
  have h := angelic_likeness_of_the_mind_in_the_garden_would_exclude_marriage_only_if_every_such_likeness_extended_to_the_body State garden risen spiritualMind spiritualBody marriage similar bodily text
  exact ⟨⟨similar.1,bodily.1⟩,h.1,h.2.1⟩

/-- ST I. 98.2, ad 2 Two explanations for delay. -/
theorem the_general_blessing_does_not_settle_the_time_of_its_first_exercise
    (Course : Type)
    (garden : Course)
    (called capable used expelled waits : Course → Prop)
    (vocation : called garden ∧ capable garden)
    (alternatives : expelled garden ∨ waits garden)
    (ends : ∀ c, expelled c → ¬ used c)
    (delay : ∀ c, waits c → ¬ used c)
    : (called garden ∧ ¬ used garden) ∧ ¬ (∀ c, called c → used c) := by
  have h := nonexercise_of_a_mature_power_before_expulsion_excludes_its_exercise_but_does_not_establish_incapacity Course garden capable used expelled waits vocation.2 alternatives ends delay
  exact ⟨⟨vocation.1,h.1⟩,fun all => h.1 (all _ vocation.1)⟩

/-- ST I. 98.2, ad 3 Augustine’s unrest and the sober eater. -/
theorem equal_sensory_pleasure_in_a_moderate_and_a_gluttonous_eater_refutes_measuring_disorder_by_its_intensity_alone
    (Person : Type)
    (moderate glutton : Person)
    (intensity : Person → Nat)
    (regulated excessive : Person → Prop)
    (equal : intensity moderate = intensity glutton)
    (conduct : regulated moderate ∧ excessive glutton)
    (limit : ∀ x, regulated x → ¬ excessive x)
    : (¬ excessive moderate ∧ excessive glutton) ∧ ¬ (∀ x y, intensity x = intensity y → (excessive x ↔ excessive y)) := by
  have n := limit _ conduct.1
  exact ⟨⟨n,conduct.2⟩,fun h => n ((h _ _ equal).2 conduct.2)⟩

/-- ST I. 98.2, ad 4 The reach of Augustine’s comparison. -/
theorem an_observed_passage_compatible_with_integrity_excludes_an_unqualified_impossibility_claim_without_establishing_an_unobserved_history
    (Event : Type)
    (known proposed : Event)
    (passage intact possible happened : Event → Prop)
    (observed : passage known ∧ intact known)
    (analogy : passage known → intact known → possible proposed)
    (history : ¬ happened proposed)
    : ¬ (∀ e, passage e → ¬ intact e) ∧ (possible proposed ∧ ¬ happened proposed) := by
  exact ⟨fun all => all _ observed.1 observed.2,analogy observed.1 observed.2,history⟩

end Aquinas.Prima
