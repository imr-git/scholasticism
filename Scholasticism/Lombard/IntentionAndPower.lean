import Scholasticism.Lombard.OriginalAndActualSin
namespace Lombard

/-- II.38.1–4. Augustine’s window example illustrates the composition of ends while preserving the immediate objects. -/
theorem distinct_proximate_ends_can_share_one_ultimate_end {Act End : Type}
    (first second : Act)
    (proximate : Act → End)
    (ultimate : End → End)
    (beatitude : End)
    (different : proximate first ≠ proximate second)
    (firstEnd : ultimate (proximate first) = beatitude)
    (secondEnd : ultimate (proximate second) = beatitude) :
    proximate first ≠ proximate second ∧ ultimate (proximate first) = ultimate (proximate second) := by
  exact ⟨different, firstEnd.trans secondEnd.symm⟩

/-- II.39.1–3. A child before exercise witnesses the distinction between faculty and movement. -/
theorem natural_will_can_exist_without_an_elicited_act {Person : Type}
    (child : Person)
    (hasFaculty elicitsAct : Person → Prop)
    (nature : hasFaculty child)
    (beforeExercise : ¬ elicitsAct child) :
    ¬ (∀ p, hasFaculty p → elicitsAct p) := by
  exact fun h => beforeExercise (h child nature)

/-- II.40 §§4–7. The prohibited object is retained when testing the sufficiency of the proposed end. -/
theorem a_proposed_good_end_does_not_permit_every_act {Act : Type}
    (exampleAct : Act)
    (forbiddenByObject apparentGoodEnd permitted : Act → Prop)
    (object : forbiddenByObject exampleAct)
    (endProposed : apparentGoodEnd exampleAct)
    (limit : ∀ a, forbiddenByObject a → ¬ permitted a) :
    ¬ (∀ a, apparentGoodEnd a → permitted a) := by
  exact fun means => limit exampleAct object (means exampleAct endProposed)

/-- II.41.1–6. Distinguish an act’s benefit from merit under the reported account of natural pity. -/
theorem benefiting_the_neighbor_can_differ_from_merit {Act : Type}
    (relief : Act)
    (useful directedByFaith meritsLife : Act → Prop)
    (benefit : useful relief)
    (naturalPity : ¬ directedByFaith relief)
    (condition : ∀ a, meritsLife a → directedByFaith a) :
    ∃ a, useful a ∧ ¬ meritsLife a := by
  exact ⟨relief, benefit, fun h => naturalPity (condition relief h)⟩

/-- II.42.1–4. Two senses of being in the agent have different temporal conditions. -/
theorem liability_can_outlast_the_commission_of_a_sin {Time : Type}
    (later : Time)
    (performing liable : Time → Prop)
    (completed : ¬ performing later)
    (answerable : liable later) :
    ¬ (∀ t, liable t → performing t) := by
  exact fun follows => completed (follows later answerable)

/-- II.42.5–8. A motive may explain an instance of a kind while failing to explain another member of the very same kind. -/
theorem root_of_a_kind_does_not_distribute_to_every_instance {Act Kind : Type}
    (first second : Act)
    (kindOf : Act → Kind)
    (proud : Act → Prop)
    (kind : kindOf first = kindOf second)
    (witness : proud first)
    (otherMotive : ¬ proud second) :
    (∃ a, kindOf a = kindOf second ∧ proud a) ∧ ¬ (∀ a, kindOf a = kindOf second → proud a) := by
  exact ⟨⟨first, kind, witness⟩, fun all => otherMotive (all second rfl)⟩

/-- II.43 §§2–7. Augustine’s added condition makes present obstinacy insufficient in a case followed by repentance. -/
theorem repentance_excludes_final_impenitence {Person : Type}
    (penitent : Person)
    (wasObstinate repentsBeforeDeath finallyImpenitent : Person → Prop)
    (earlier : wasObstinate penitent)
    (turns : repentsBeforeDeath penitent)
    (finality : ∀ p, finallyImpenitent p → ¬ repentsBeforeDeath p) :
    ¬ (∀ p, wasObstinate p → finallyImpenitent p) := by
  exact fun rule => finality penitent (rule penitent earlier) turns

/-- II.44.1–2. The higher obligation determines what is due when commands conflict. -/
theorem entrusted_authority_does_not_make_every_order_binding {Command : Type}
    (order : Command)
    (issuedByAuthority contradictsHigher binding : Command → Prop)
    (entrusted : issuedByAuthority order)
    (conflict : contradictsHigher order)
    (priority : ∀ c, contradictsHigher c → ¬ binding c) :
    (∃ c, issuedByAuthority c ∧ ¬ binding c) ∧ ¬ (∀ c, issuedByAuthority c → binding c) := by
  have exception := priority order conflict
  exact ⟨⟨order, entrusted, exception⟩, fun absolute => exception (absolute order entrusted)⟩

end Lombard
