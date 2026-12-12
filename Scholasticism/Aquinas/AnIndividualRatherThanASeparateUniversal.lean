import Scholasticism.Aquinas.AssumableNature

namespace Aquinas.AnIndividualRatherThanASeparateUniversal

/-- III.4.4 co. Being human entails the bodily constituents named in the
specific definition. Their realization requires some individual matter,
without fixing in advance which particular matter that will be. -/
theorem specific_sensible_matter_is_required_without_fixing_these_bones :
    ∃ (bonesOf : Bool → Bool → Prop), (∀ s, ∃ m, bonesOf s m) ∧
      ¬ (∃ m, ∀ s, bonesOf s m) ∧ ¬ (∃ s, ∀ m, ¬ bonesOf s m) := by
  refine ⟨fun s m => s = m, fun s => ⟨s, rfl⟩, ?_, ?_⟩
  · rintro ⟨m, h⟩
    exact Bool.noConfusion ((h false).trans (h true).symm)
  · rintro ⟨s, exempt⟩
    exact exempt s rfl

/-- III.4.4 arg. 1 and ad 1. One particular cause can reach all recipients,
including both a faithful and another recipient. Its causal reach alone
does not entail either a separated universal or an identical effect in each. -/
theorem the_scope_of_one_saving_cause_does_not_fix_each_recipients_effect :
    ∃ (causeFor : Bool → Bool → Prop) (separate privilegedEffect : Bool → Prop),
      (∀ r, causeFor true r) ∧ ¬ separate true ∧ privilegedEffect true ∧
      ¬ privilegedEffect false := by
  obtain ⟨causeFor, separate, all, individual⟩ :=
    Aquinas.AssumableNature.a_universal_cause_can_be_an_individual
  exact ⟨causeFor, separate, fun believer => believer = true, all, individual, rfl, Bool.noConfusion⟩

/-- III.4.4 co. The three grounds have their own minor premises. A work that
merits is a particular agent's act, and an appearance to the senses requires
a sensible object. Each can exclude the merely separate universal even if
the two other purposes are left open. -/
theorem three_ends_of_this_assumption_each_exclude_a_merely_separate_object
    (separate personal particularAct merits sensible seen : Prop)
    (commonOnly : separate → ¬ personal)
    (noParticularAct : separate → ¬ particularAct) (agent : merits → particularAct)
    (onlyIntelligible : separate → ¬ sensible) (appearance : seen → sensible) :
    (personal → ¬ separate) ∧ (merits → ¬ separate) ∧ (seen → ¬ separate) := by
  exact Aquinas.AssumableNature.a_separate_universal_fails_each_test
    separate personal merits seen commonOnly
    (fun h m => noParticularAct h (agent m)) (fun h v => onlyIntelligible h (appearance v))

/-- III.4.4 s.c., co. and ad 2. A representation in a human mind can be
false. If truthful, it requires a real event. Eternal presence of the exemplar
in divine knowledge entails that this presence has no temporal beginning. -/
theorem the_truth_of_a_report_and_the_eternity_of_an_exemplar_impose_distinct_conditions
    (known : Bool → Prop) (eternal : ∀ t, known t) (reports occurred : Prop) (asserts : reports) :
    ((reports → occurred) ↔ occurred) ∧ ¬ (¬ known false ∧ known true) ∧
      ∃ (conceives actual : Bool → Prop), conceives true ∧ ¬ actual true := by
  have alternatives := Aquinas.AssumableNature.two_ways_to_be_present_to_an_intellect known eternal
  exact ⟨⟨fun accurate => accurate asserts, fun real _ => real⟩, alternatives⟩

/-- III.4.4 arg. 3 and ad 3. Distinguish the presupposed bearer of what
is assumed from the one in whom the humanity comes to subsist. Refusing the
former is compatible with requiring the latter and with a real individual. -/
theorem subsisting_in_an_individual_does_not_require_an_antecedent_human_subject :
    ∃ (bears : Bool → Unit → Prop), (¬ ∃ s, bears false s) ∧ ∃ s, bears true s ∧ ∀ t, bears true t → t = s := by
  refine ⟨fun after _ => after = true, ?_, ⟨(), rfl, fun s _ => Subsingleton.elim s ()⟩⟩
  exact fun ⟨_, prior⟩ => Bool.noConfusion prior

/-- III.4.4 co. The biblical argument that someone was seen needs its
Christological identification. The sentence alone supplies the visibility
of its own referent. -/
theorem the_visibility_argument_requires_identifying_the_one_seen_with_the_son :
    (∀ (seen : Bool → Prop) (referent son : Bool), seen referent → referent = son → seen son) ∧
      ∃ (seen : Bool → Prop) (referent son : Bool), seen referent ∧ ¬ seen son := by
  refine ⟨fun seen a b h e => e ▸ h, fun x => x = true, true, false, rfl, Bool.noConfusion⟩

end Aquinas.AnIndividualRatherThanASeparateUniversal
