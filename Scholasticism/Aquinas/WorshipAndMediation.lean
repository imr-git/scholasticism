import Scholasticism.Aquinas.PriesthoodOfChrist

namespace Aquinas.WorshipAndMediation

/-- III.25.1. Count recipients of honor separately from the reasons
    for honor. Human and divine wisdom can be distinct grounds attaching
    to the same personal recipient. -/
theorem many_reasons_for_honour_can_terminate_in_exactly_one_person {P G : Type}
    (christ : P) (created uncreated : G) (recipient : G → P) (human : recipient created = christ)
    (divine : recipient uncreated = christ) (grounds : created ≠ uncreated) :
    (∀ p, p = recipient created ∨ p = recipient uncreated ↔ p = christ) ∧ created ≠ uncreated := by
  constructor
  · intro p
    rw [human, divine]
    simp
  · exact grounds

/-- III.25.2. A distinction of the formal grounds of latria and dulia
    preserves the identity of the subsistent recipient. -/
theorem worship_of_the_incarnate_word_can_be_specified_by_its_ground {P G : Type}
    (christ : P) (deity humanity : G) (latria dulia : P → G → Prop)
    (divine : latria christ deity) (created : dulia christ humanity)
    (asCreated : ¬ latria christ humanity) :
    deity ≠ humanity ∧ latria christ deity ∧ dulia christ humanity :=
  ⟨fun h => asCreated (h ▸ divine), divine, created⟩

/-- III.25.3. Looking at a picture as a material thing and directing an
    act through it to its prototype differ in intentional object. Honor
    relative to the image thus follows the honor of its prototype. -/
theorem relative_honour_of_an_image_follows_its_prototype {I P : Type}
    (image : I) (christ : P) (represents : I → P) (latria : P → Prop)
    (relative intrinsic : I → Prop) (likeness : represents image = christ)
    (honour : latria christ) (reference : ∀ i, relative i ↔ latria (represents i))
    (material : ¬ intrinsic image) : relative image ∧ ¬ intrinsic image :=
  ⟨(reference image).2 (likeness ▸ honour), material⟩

/-- III.25.4. The original cross has two grounds of reference; a later
    representation has one. Equality of the referenced person does not
    transfer the original's historical contact to its likeness. -/
theorem a_replica_can_share_representation_without_sharing_contact {I : Type}
    (original replica : I) (depicts touched revered : I → Prop)
    (first : depicts original) (contact : touched original) (second : depicts replica) (later : ¬ touched replica)
    (reference : ∀ x, depicts x ∨ touched x → revered x) :
    (depicts original ∧ touched original) ∧ revered original ∧ revered replica ∧ original ≠ replica :=
  ⟨⟨first,contact⟩, reference _ (Or.inr contact), reference _ (Or.inl second), fun h => later (h ▸ contact)⟩

/-- III.25.5. Mary's divine maternity gives a distinctive excellence
    among creatures. The premise reserving latria to God precludes any
    inference to divinity from even this pre-eminent honour. -/
theorem preeminent_honour_for_mary_preserves_the_limit_of_latria {P : Type}
    (mary : P) (divine latria mother hyperdulia : P → Prop) (creature : ¬ divine mary)
    (worship : ∀ p, latria p → divine p) (maternity : mother mary)
    (excellence : ∀ p, mother p → hyperdulia p) : hyperdulia mary ∧ ¬ latria mary :=
  ⟨excellence _ maternity, fun h => creature (worship _ h)⟩

/-- III.25.6. The inference to the saint's relic runs through the saint
    as the one remembered. The special case of the body also bears the
    promise of resurrection. -/
theorem honour_in_memory_of_a_saint_can_extend_to_the_body {P I : Type}
    (saint : P) (body : I) (esteemed : P → Prop) (relic remembers : I → P → Prop)
    (honoured raised : I → Prop) (veneration : esteemed saint) (remains : relic body saint)
    (memorial : ∀ i p, relic i p → remembers i p) (affection : ∀ i p, esteemed p → remembers i p → honoured i)
    (resurrection : raised body) : (remembers body saint ∧ honoured body) ∧ raised body := by
  have reference := memorial _ _ remains
  exact ⟨⟨reference, affection _ _ veneration reference⟩, resurrection⟩

/-- III.26.1. The perfect reconciler is unique. A lesser minister can
    cooperate without claiming that same office in its consummate sense. -/
theorem unique_perfect_mediation_admits_ministerial_cooperation {P : Type}
    (christ minister : P) (completes assists mediator : P → Prop)
    (reconciliation : completes christ) (unique : ∀ p, completes p → p = christ)
    (service : assists minister) (office : ∀ p, completes p ∨ assists p → mediator p)
    (distinct : minister ≠ christ) :
    mediator christ ∧ mediator minister ∧ ¬ completes minister :=
  ⟨office _ (Or.inl reconciliation), office _ (Or.inr service), fun h => distinct (unique _ h)⟩

/-- III.26.2. The human mediator is distinct from God by nature and from
    other humans in the dignity of grace, while sharing their nature.
    The two directions of mediation were established in III.22.1. -/
theorem human_mediation_combines_distinct_respects_and_two_directions {P N G : Type}
    (christ god people : P) (nature : P → N) (degree : P → G)
    (human : nature christ = nature people) (differentNature : nature christ ≠ nature god)
    (dignity : degree christ ≠ degree people) (mediates : P → P → P → Prop) (priest : P → Prop)
    (gifts : mediates christ god people) (requests : mediates christ people god)
    (office : ∀ p, mediates p god people → mediates p people god → priest p) :
    (nature christ = nature people ∧ christ ≠ god ∧ christ ≠ people) ∧
      (priest christ ∧ (god,people) ≠ (people,god)) := by
  have endpoints : god ≠ people := fun h => differentNature (human.trans (congrArg nature h).symm)
  exact ⟨⟨human,fun h => differentNature (congrArg nature h),fun h => dignity (congrArg degree h)⟩,
    Aquinas.PriesthoodOfChrist.the_two_directions_of_priestly_mediation
      christ god people mediates priest gifts requests office endpoints⟩

end Aquinas.WorshipAndMediation
