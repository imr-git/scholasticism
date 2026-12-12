import Scholasticism.Lombard.AngelicInnocenceArguments
import Scholasticism.Lombard.CreationAndAngelicTime

namespace Lombard.AngelicNatureAndFault

/-- II.3 cc.1–3. Less acuity need not mean ignorance, just as lesser
    ease of choice need not mean necessity. A common natural endowment
    leaves the degree of its exercise undetermined. -/
theorem shared_angelic_endowments_allow_unequal_acuity_without_ignorance {A : Type}
    (lower higher : A) (spiritual immortal : A → Prop) (acuity : A → Nat)
    (common : ∀ a, spiritual a ∧ immortal a) (knows : 0 < acuity lower) (rank : acuity lower < acuity higher) :
    (spiritual lower ∧ immortal lower) ∧ (spiritual higher ∧ immortal higher) ∧
    acuity lower ≠ 0 ∧ acuity lower ≠ acuity higher :=
  ⟨common lower, common higher, Nat.ne_of_gt knows, Nat.ne_of_lt rank⟩

/-- II.3 c.4 §§2–4. The claim that the devil never enjoyed consummate
    beatitude does not show he had malice as created. An initially
    innocent stage without consummation separates the two negatives. -/
theorem absence_of_initial_beatitude_does_not_entail_created_malice :
    ∃ (malice beatitude : Bool → Prop), (∀ s, ¬ beatitude s) ∧ ¬ malice false ∧ malice true :=
  ⟨fun s => s = true, fun _ => False, fun _ h => h, Bool.noConfusion, rfl⟩

/-- II.3 c.4 §6. In the Augustinian reading of Genesis, creating the
    spiritual nature and forming it through adherence in love are two
    descriptions. The second formation can thus succeed an already
    formed nature, as Lombard established at II.2 c.5. -/
theorem the_creation_called_heaven_can_precede_the_formation_called_light {S F : Type}
    (first later : S) (nature adherence : F) (has : S → F → Prop)
    (created : has first nature) (unconfirmed : ¬ has first adherence) (converted : has later adherence) :
    nature ≠ adherence ∧ first ≠ later :=
  ⟨Lombard.form_in_one_respect_coexists_with_an_absence_of_form_in_another first nature adherence has created unconfirmed,
    fun same => unconfirmed (same ▸ converted)⟩

/-- II.3 c.4 §§7–8. A wholly good creator is not the author of a
    creature's malice. Since all that belongs to its original nature
    comes from the creator, malice cannot belong to it on that account. -/
theorem a_wholly_good_creative_source_excludes_malice_as_a_constituent_of_the_original_nature {F : Type}
    (original fromCreator vicious : F → Prop) (gift : ∀ f, original f → fromCreator f)
    (goodSource : ∀ f, fromCreator f → ¬ vicious f) : ¬ ∃ f, original f ∧ vicious f :=
  fun ⟨f, hf, hm⟩ => goodSource f (gift f hf) hm

/-- II.3 c.4 §8. Distinguish the created nature and the fault of the
    willing agent. If it is unjust to condemn a nature for what the
    creator gives it, a just punishment directed at fault cannot take
    that created nature as its object under the same account. -/
theorem a_just_condemnation_of_voluntary_fault_distinguishes_it_from_created_nature {F : Type}
    (nature fault : F) (condemned : F → Prop) (innocence : ¬ condemned nature)
    (judgment : condemned fault) : nature ≠ fault :=
  fun same => innocence (same ▸ judgment)

/-- II.3 c.4 §8. Augustine proposes several referents for God's work in
    Job. The aerial body, providential ordering and the creation of a
    subject whose choice is foreknown need not signify the making of
    that choice as evil. -/
theorem the_proposed_readings_of_the_work_in_job_allow_created_nature_without_created_malice {R : Type}
    (body ordering forming : R) (workOfGod makesMalice : R → Prop)
    (alternatives : workOfGod body ∧ workOfGod ordering ∧ workOfGod forming)
    (limits : ¬ makesMalice body ∧ ¬ makesMalice ordering ∧ ¬ makesMalice forming) :
    (∀ x, x = body ∨ x = ordering ∨ x = forming → workOfGod x ∧ ¬ makesMalice x) ∧
      ¬ (∀ x, workOfGod x → makesMalice x) := by
  constructor
  · intro x h
    rcases h with rfl | rfl | rfl
    · exact ⟨alternatives.1, limits.1⟩
    · exact ⟨alternatives.2.1, limits.2.1⟩
    · exact ⟨alternatives.2.2, limits.2.2⟩
  · exact fun all => limits.1 (all body alternatives.1)

/-- II.3 c.4 §8. Permission bounds what temptation can accomplish.
    A good issue for the tested person need not be the aim of the
    tempter. Providence can direct what one agent intends against another. -/
theorem a_permitted_trial_can_benefit_its_subject_against_the_tempters_intention {W : Type}
    (a b : W) (intends permitted accomplished benefits : W → Prop)
    (attempt : intends a) (blocked : ¬ permitted a) (bound : ∀ x, accomplished x → permitted x)
    (outcome : accomplished b ∧ benefits b) (unintended : ¬ intends b) :
    intends a ∧ ¬ accomplished a ∧ (∃ x, accomplished x ∧ benefits x ∧ ¬ intends x) :=
  ⟨attempt, fun h => blocked (bound a h), ⟨b, outcome.1, outcome.2, unintended⟩⟩

/-- II.3 c.4 §§9–11. The good a creature would have received by standing
    can be forfeited without ever having been possessed. This differs
    from the loss of the original innocence it actually held. -/
theorem forfeiting_a_possible_beatitude_does_not_require_ever_having_possessed_it :
    ∃ (stands receives : Bool → Prop), (∀ course, stands course → receives course) ∧
      stands true ∧ ¬ receives false ∧ ¬ stands false :=
  ⟨fun c => c = true, fun c => c = true, fun _ h => h, rfl, Bool.noConfusion, Bool.noConfusion⟩

/-- II.3 c.4 §§10–11. A predicate can hold from the onset of human
    history without holding from the creation of its angelic subject.
    Distinct temporal origins are enough to separate the readings. -/
theorem murderous_from_the_beginning_of_human_history_need_not_mean_evil_at_angelic_creation :
    ∃ (murderous : Nat → Prop), (∀ t, 1 ≤ t → murderous t) ∧ ¬ murderous 0 :=
  ⟨fun t => 1 ≤ t, fun _ h => h, by decide⟩

/-- II.3 cc.5–6. Natural knowledge of one's origin, maker and fellows
    can guide a real love before merit. The further premise about grace
    concerns the meritorious mode of love, not the existence of love. -/
theorem natural_knowledge_and_love_can_precede_the_grace_required_for_merit {A : Type}
    (a : A) (knowsOrigin knowsMaker knowsFellows loves meritorious grace : A → Prop)
    (natural : knowsOrigin a ∧ knowsMaker a ∧ knowsFellows a ∧ loves a) (initial : ¬ grace a)
    (requirement : ∀ x, meritorious x → grace x) :
    (knowsOrigin a ∧ knowsMaker a ∧ knowsFellows a) ∧ loves a ∧ ¬ meritorious a :=
  ⟨⟨natural.1, natural.2.1, natural.2.2.1⟩, natural.2.2.2, fun h => initial (requirement a h)⟩

end Lombard.AngelicNatureAndFault
