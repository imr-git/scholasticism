import Scholasticism.Aquinas.MoralLoveEffects

namespace Aquinas.TheMeltingHeartAndTheAbsentBeloved

/-- I-II.28.5 arg. 1, collective reply. The same affection can yield
sorrow and fervent desire during absence, and enjoyment when the beloved
is possessed. Distinguish the times and the aspect of enjoyment. -/
theorem the_absence_that_brings_languor_and_fervor_can_give_way_to_enjoyment_upon_possession
    (loves has sorrow longs enjoys : Bool → Prop) (abides : ∀ t, loves t)
    (away : ¬ has false) (arrives : has true)
    (lack : ∀ t, loves t → ¬ has t → sorrow t ∧ longs t)
    (attain : ∀ t, loves t → has t → enjoys t)
    (present : ∀ t, enjoys t → has t) :
    (sorrow false ∧ longs false ∧ ¬ enjoys false) ∧ enjoys true ∧
    ¬ (∀ t, loves t → enjoys t) := by
  have both := lack false (abides false) away
  have no := fun e => away (present false e)
  exact ⟨⟨both.1, both.2, no⟩, attain true (abides true) arrives, fun all => no (all false (abides false))⟩

/-- I-II.28.5 arg. 2, collective reply. A heart can become receptive
while the bodily subject remains intact at both stages. This suffices
to invalidate the inference from affective melting to bodily dissolution. -/
theorem the_heart_can_become_receptive_without_the_subject_ceasing_to_be_intact :
    ∃ receptive intact : Bool → Prop, ¬ receptive false ∧ receptive true ∧
      (∀ t, intact t) ∧ ¬ (∀ t, receptive t → ¬ intact t) := by
  exact ⟨fun t => t = true, fun _ => True, Bool.noConfusion, rfl, fun _ => trivial,
    fun rule => rule true rfl trivial⟩

/-- I-II.28.5 arg. 3, co., collective reply. Two occasions can have
intense desire. Physical injury follows when the organ is excessively
altered. Mere intensity of the wish does not supply that condition. -/
theorem the_same_fervor_can_have_bodily_harm_only_on_the_occasion_with_excessive_alteration
    (fervent excess hurtFromChange : Bool → Prop) (both : ∀ t, fervent t)
    (moderate : ¬ excess false) (excessive : excess true)
    (organic : ∀ t, hurtFromChange t ↔ excess t) :
    (fervent false ∧ ¬ hurtFromChange false) ∧ (fervent true ∧ hurtFromChange true) ∧
    ¬ (∀ t, fervent t → hurtFromChange t) := by
  have safe := fun h => moderate ((organic false).mp h)
  exact ⟨⟨both false, safe⟩, ⟨both true, (organic true).mpr excessive⟩, fun all => safe (all false (both false))⟩

/-- I-II.28.5 s.c., co. Compare love of a fitting object and of an
unfitting object in the same agent. A further injury to his organ can
coexist with the first object's perfecting his appetite. -/
theorem the_perfection_of_appetite_and_injury_to_an_organ_can_belong_to_the_same_act_of_loving
    {P G : Type} (p : P) (good bad : G) (loves fitting adapted improves harms : P → G → Prop)
    (organHurt : P → G → Prop)
    (appropriate : loves p good ∧ fitting p good) (unfit : loves p bad ∧ ¬ fitting p bad)
    (receive : ∀ x y, loves x y → adapted x y)
    (better : ∀ x y, adapted x y → fitting x y → improves x y)
    (worse : ∀ x y, adapted x y → ¬ fitting x y → harms x y)
    (excess : organHurt p good) :
    (improves p good ∧ organHurt p good) ∧ harms p bad ∧ good ≠ bad := by
  have result := Aquinas.MoralLoveEffects.love_perfects_or_injures_by_its_object loves fitting adapted improves harms
    p good bad appropriate unfit receive better worse
  exact ⟨⟨result.1, excess⟩, result.2, fun same => unfit.2 (same ▸ appropriate.2)⟩

/-- I-II.28.5 s.c. Love of one's own being is offered as preservative.
One preservative object refutes universal injury from love as such but
can coexist with a different, damaging love in that very agent. -/
theorem one_preservative_self_love_refutes_universal_harm_without_excluding_a_harmful_love
    {G : Type} (ownBeing sin : G) (loved preserved harmed : G → Prop)
    (selfLove : loved ownBeing) (keeps : preserved ownBeing) (fault : loved sin ∧ harmed sin)
    (inThatRespect : ∀ g, preserved g → ¬ harmed g) :
    ¬ (∀ g, loved g → harmed g) ∧ (∃ g, loved g ∧ harmed g) ∧ ownBeing ≠ sin := by
  have safe := inThatRespect ownBeing keeps
  exact ⟨fun all => safe (all ownBeing selfLove), ⟨sin, fault⟩, fun same => safe (same ▸ fault.2)⟩

end Aquinas.TheMeltingHeartAndTheAbsentBeloved
