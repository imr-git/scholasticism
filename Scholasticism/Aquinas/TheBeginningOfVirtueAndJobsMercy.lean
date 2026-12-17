import Scholasticism.Aquinas.MoralVirtueOrigins
import Scholasticism.Aquinas.TheWholeAndItsPartAndTheBeginningsOfVirtue

namespace Aquinas.TheBeginningOfVirtueAndJobsMercy

/-- The shared seed follows from rational nature. The differing ease of
compassion depends on each person's disposition. These belong to two
different comparisons in the single reply to the three objections. -/
theorem sharing_the_rational_seed_does_not_make_jobs_disposition_to_mercy_a_universal_disposition
    {P : Type} (rational seed pity : P → Prop) (job other : P)
    (both : rational job ∧ rational other) (common : ∀ x, rational x → seed x)
    (bornMerciful : pity job) (different : ¬ pity other) :
    (seed job ∧ seed other ∧ pity job ∧ ¬ pity other) ∧ ¬ (∀ x, seed x → pity x) :=
  ⟨⟨common _ both.1,common _ both.2,bornMerciful,different⟩,fun all => different (all _ (common _ both.2))⟩

/-- In one and the same person the shared seeds and an individual
temperament still leave the perfection of the habit to be acquired. -/
theorem a_gentle_temperament_and_an_inclination_to_rational_good_can_meet_in_someone_still_needing_formation
    {P : Type} (inclines seed temperament begins needsPractice formed : P → Prop) (p : P)
    (endGood : inclines p) (principles : ∀ x, inclines x → seed x) (gentle : temperament p)
    (start : ∀ x, temperament x → begins x) (practice : needsPractice p)
    (mature : ∀ x, formed x → ¬ needsPractice x) :
    (inclines p ∧ temperament p) ∧ seed p ∧ begins p ∧ ¬ formed p ∧ ¬ (∀ x, seed x → formed x) :=
  ⟨⟨endGood,gentle⟩,TheWholeAndItsPartAndTheBeginningsOfVirtue.the_seeds_of_virtue_and_a_gentle_temperament_can_precede_the_completed_virtue
    inclines seed temperament begins needsPractice formed p endGood principles gentle start practice mature⟩

/-- The opposed accounts of production both omit a condition from the
middle account: a real capacity in the subject and an agent able to
actualize it. Neither alone entails actual completion. -/
theorem a_capable_subject_and_an_actualizing_agent_can_each_be_necessary_without_either_alone_sufficing
    {C : Type} (capacity teaching perfected : C → Prop) (ready taught completed : C)
    (potential : capacity ready ∧ ¬ teaching ready) (unsuited : teaching taught ∧ ¬ capacity taught)
    (success : perfected completed) (matter : ∀ x, perfected x → capacity x)
    (agent : ∀ x, perfected x → teaching x) :
    (capacity completed ∧ teaching completed) ∧ ¬ (∀ x, capacity x → perfected x) ∧
    ¬ (∀ x, teaching x → perfected x) :=
  ⟨⟨matter _ success,agent _ success⟩,fun all => potential.2 (agent _ (all _ potential.1)),
    fun all => unsuited.2 (matter _ (all _ unsuited.1))⟩

/-- A fixed spontaneous response can agree with what is due in one case.
Virtue must select the fitting act when its matter and circumstances vary. -/
theorem a_single_spontaneous_response_cannot_supply_the_varied_acts_of_a_complete_virtue
    {C A : Type} (appropriate : C → A) (calm crisis : C) (different : appropriate calm ≠ appropriate crisis)
    (reaction : A) (fitsCalm : reaction = appropriate calm) :
    reaction ≠ appropriate crisis ∧ ¬ (∃ a, ∀ c, a = appropriate c) :=
  ⟨fun eq => different (fitsCalm.symm.trans eq),by
    rintro ⟨a,all⟩
    exact different ((all calm).symm.trans (all crisis))⟩

/-- The survival of a natural good after sin precludes identifying it with
a completed virtue that the same subject has lost. -/
theorem the_persistence_of_a_natural_good_can_coexist_with_the_loss_of_a_virtue
    {S : Type} (natural virtue : S → Prop) (before after : S)
    (good : natural before ∧ natural after) (change : virtue before ∧ ¬ virtue after) :
    (natural after ∧ ¬ virtue after) ∧ (virtue before ∧ natural before) ∧ ¬ (∀ s, natural s ↔ virtue s) :=
  ⟨⟨good.2,change.2⟩,⟨change.1,good.1⟩,fun all => change.2 ((all after).1 good.2)⟩

/-- The account of a beginning natural to the human subject concerns the
ordinary intellectual and moral virtues. The article expressly exempts
the infused theological virtues from that claim. -/
theorem a_natural_beginning_of_moral_virtue_does_not_make_every_virtue_a_product_of_nature
    {H : Type} (natural fixedMode complete divine : H → Prop) (apt gift : H)
    (start : natural apt) (determined : ∀ x, natural x → fixedMode x)
    (needsVariety : ∀ x, complete x → ¬ fixedMode x) (given : divine gift ∧ ¬ natural gift) :
    (natural apt ∧ ¬ complete apt) ∧ (divine gift ∧ ¬ natural gift) ∧ apt ≠ gift :=
  ⟨MoralVirtueOrigins.natural_aptitude_leaves_variable_action_to_formation natural fixedMode complete apt start determined needsVariety,
    given,fun eq => given.2 (eq ▸ start)⟩

end Aquinas.TheBeginningOfVirtueAndJobsMercy
