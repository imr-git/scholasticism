namespace Aquinas.PersonalUnion

universe u v

/-- The three proposals in III.2.1 for producing a single specific essence. -/
inductive ModeOfComposition where | arrangement | mixture | incompleteParts

/-- III.2.1. Juxtaposition supplies an accidental configuration. A mixture
    transforms its ingredients. In a substantial whole made of incomplete
    principles at least one contributor fails to be a complete nature.
    Each alternative clashes with a different premise. -/
theorem no_new_specific_nature
    (works : ModeOfComposition → Prop)
    (accidental changesDivinity incompleteNature : Prop)
    (ordered : works .arrangement → accidental)
    (mixed : works .mixture → changesDivinity)
    (parts : works .incompleteParts → incompleteNature)
    (substantial : ¬ accidental) (immutable : ¬ changesDivinity)
    (bothComplete : ¬ incompleteNature) : ¬ ∃ m, works m := by
  rintro ⟨m, h⟩
  cases m with
  | arrangement => exact substantial (ordered h)
  | mixture => exact immutable (mixed h)
  | incompleteParts => exact bothComplete (parts h)

/-- III.2.1, a second test for mixture. A newly produced species different
    from the ingredients would prevent Christ from sharing the Father's
    nature and his mother's human nature in the required respects. -/
theorem mixture_loses_consubstantiality {Nature : Type u} (result father mother : Nature)
    (mixed : Prop) (newKind : mixed → result ≠ father ∧ result ≠ mother) :
    (result = father ∨ result = mother) → ¬ mixed := by
  intro shares h
  exact shares.elim (newKind h).1 (newKind h).2

/-- III.2.2. Concrete subjects include the specific nature and, for composite
    creatures, features outside that specific account. One individuating
    feature suffices to exclude identity between these two intensions. -/
theorem more_in_the_supposit_than_in_the_specific_account {Feature : Type u}
    (inSubject inDefinition : Feature → Prop) (individual : Feature)
    (present : inSubject individual) (extra : ¬ inDefinition individual)
    (formal : ∀ f, inDefinition f → inSubject f) :
    (∀ f, inDefinition f → inSubject f) ∧ ¬ (∀ f, inSubject f → inDefinition f) :=
  ⟨formal, fun converse => extra (converse individual present)⟩

/-- III.2.2. Anything that belongs to a person belongs to that concrete
    subject, including what lies outside its specific nature. Apply this
    rule to the humanity genuinely assumed by the Word. -/
theorem humanity_belongs_to_the_person {Nature : Type u} {Person : Type v}
    (humanity : Nature) (word : Person) (assumed inSupposit intrinsic : Nature → Person → Prop)
    (incarnation : assumed humanity word) (belongs : ∀ n p, assumed n p → inSupposit n p)
    (distinctNatures : ¬ intrinsic humanity word) :
    inSupposit humanity word ∧ ¬ intrinsic humanity word :=
  ⟨belongs humanity word incarnation, distinctNatures⟩

/-- III.2.3. If rational hypostases were numerically distinct but a single
    person, the Boethian passage from rational hypostasis to person would
    identify two distinct subsisting subjects. The underlying supposit can
    be recovered from each such personal name. -/
theorem one_person_excludes_two_rational_hypostases {Hyp Person : Type}
    (asPerson : Hyp → Person) (bearer : Person → Hyp) (rational : Hyp → Prop)
    (recovers : ∀ h, rational h → bearer (asPerson h) = h)
    {h₁ h₂ : Hyp} (first : rational h₁) (second : rational h₂)
    (one : asPerson h₁ = asPerson h₂) : h₁ = h₂ :=
  (recovers h₁ first).symm.trans ((congrArg bearer one).trans (recovers h₂ second))

/-- III.2.4. The subsisting subject can be one while the concrete answer
    to 'in which nature does this subject subsist?' has two instances.
    The index counts distinct natures and does not count parts in God. -/
theorem one_subject_subsists_in_two_natures :
    ∃ (subsists : Unit → Bool → Prop),
      (∃ p, subsists p true ∧ subsists p false) ∧
      (∀ p q, subsists p true → subsists q false → p = q) ∧
      ¬ ∃ n, ∀ m, subsists () m → m = n := by
  refine ⟨fun _ _ => True, ⟨(), True.intro, True.intro⟩, fun p q _ _ => Subsingleton.elim p q, ?_⟩
  rintro ⟨n, unique⟩
  exact Bool.noConfusion ((unique true True.intro).trans (unique false True.intro).symm)

/-- III.2.5. Univocal human predication carries the species-defining
    relation of the soul to the body. Belonging to the same personal bearer
    alone would not ensure this substantial animation. -/
theorem genuine_humanity_includes_animation {Person Soul Body : Type}
    (human : Person → Prop) (soul : Person → Soul) (body : Person → Body)
    (forms actualizes united : Soul → Body → Prop)
    (species : ∀ p, human p → forms (soul p) (body p))
    (actuality : ∀ s b, forms s b → actualizes s b)
    (unity : ∀ s b, actualizes s b → united s b)
    {christ : Person} (trulyHuman : human christ) : united (soul christ) (body christ) :=
  unity _ _ (actuality _ _ (species christ trulyHuman))

/-- III.2.6. Reapply the arguments of articles 3 and 5 to the opinions
    reported by the Master. A distinct rational supposit is incompatible
    with personal unity. Denial of animation is incompatible with true
    humanity. Neither denial is required to preserve the two natures. -/
theorem the_two_rejected_accounts {Hyp Person Soul Body : Type}
    (asPerson : Hyp → Person) (bearer : Person → Hyp) (rational : Hyp → Prop)
    (recovers : ∀ h, rational h → bearer (asPerson h) = h)
    (divine humanHyp : Hyp) (divRational : rational divine) (humRational : rational humanHyp)
    (one : asPerson divine = asPerson humanHyp)
    (human : Person → Prop) (soul : Person → Soul) (body : Person → Body)
    (forms actualizes united : Soul → Body → Prop)
    (species : ∀ p, human p → forms (soul p) (body p))
    (actuality : ∀ s b, forms s b → actualizes s b)
    (unity : ∀ s b, actualizes s b → united s b)
    (humanity : human (asPerson divine)) :
    divine = humanHyp ∧ united (soul (asPerson divine)) (body (asPerson divine)) :=
  ⟨one_person_excludes_two_rational_hypostases asPerson bearer rational recovers divRational humRational one,
    genuine_humanity_includes_animation human soul body forms actualizes united species actuality unity humanity⟩

/-- III.2.6. Agreement of will, honor, and names can be perfect between
    numerically distinct subjects. The source adds indwelling and instrumental
    operation, which are also relations between subjects. -/
theorem concordant_predicates_do_not_identify_subjects :
    ∃ (will honor name : Bool → Unit) (dwells operatesThrough : Bool → Bool → Prop),
      will false = will true ∧ honor false = honor true ∧ name false = name true ∧
      dwells false true ∧ operatesThrough false true ∧ (false : Bool) ≠ true :=
  ⟨fun _ => (), fun _ => (), fun _ => (), fun a b => a ≠ b, fun a b => a ≠ b,
    rfl, rfl, rfl, Bool.noConfusion, Bool.noConfusion, Bool.noConfusion⟩

/-- III.2.7. What is newly real on the creature's side depends on the
    creature as subject. The divine subject need not acquire a real
    intrinsic determination for the relational description to be true. -/
theorem created_reality_of_the_union {Side Relation : Type}
    (humanity divinity : Side) (union : Relation) (changes : Side → Prop)
    (realOn : Relation → Side → Prop) (createdSide : Side → Prop) (created : Relation → Prop)
    (creatureChanges : changes humanity) (divineUnchanged : ¬ changes divinity)
    (ground : ∀ s, realOn union s ↔ changes s)
    (humanCreated : createdSide humanity)
    (dependence : ∀ r s, realOn r s → createdSide s → created r) :
    realOn union humanity ∧ ¬ realOn union divinity ∧ created union := by
  have real := (ground humanity).mpr creatureChanges
  exact ⟨real, fun hd => divineUnchanged ((ground divinity).mp hd),
    dependence union humanity real humanCreated⟩

/-- III.2.8. The resulting union is symmetric under exchange of the relata;
    the action of taking human nature to oneself has a direction. -/
theorem reciprocal_union_directional_assumption :
    ∃ (assumes joined : Bool → Bool → Prop), assumes false true ∧ ¬ assumes true false ∧
      (∀ a b, joined a b ↔ joined b a) ∧ joined false true ∧ joined true false := by
  refine ⟨fun a b => a = false ∧ b = true, fun a b => a ≠ b,
    ⟨rfl,rfl⟩, fun h => Bool.noConfusion h.1, ?_, Bool.noConfusion, Bool.noConfusion⟩
  exact fun _ _ => ⟨Ne.symm, Ne.symm⟩

/-- III.2.9. Unity of the term of union ranks the Incarnation highest.
    Similarity of the things united measures something else: another pair
    may be more alike while the common term here remains highest. -/
theorem two_measures_of_union {Union : Type} (inc other : Union)
    (unityOfTerm similarityOfParts : Union → Nat)
    (highest : ∀ u, unityOfTerm u ≤ unityOfTerm inc)
    (moreAlike : similarityOfParts inc < similarityOfParts other) :
    unityOfTerm other ≤ unityOfTerm inc ∧ ¬ (∀ u, similarityOfParts u ≤ similarityOfParts inc) :=
  ⟨highest other, fun every => Nat.not_le_of_lt moreAlike (every other)⟩

/-- III.2.10. Distinguish God's free willing, the gift it causes, and the
    habit perfecting an operation. Each is called grace under a specified
    description; only operational elevation requires a mediating habit. -/
theorem gratis_does_not_entail_habitually_mediated :
    ∃ (gratuitous elevatedThroughHabit : Bool → Prop),
      (∀ elevation, gratuitous elevation) ∧ elevatedThroughHabit false ∧
      ¬ elevatedThroughHabit true ∧ ¬ (∀ e, gratuitous e → elevatedThroughHabit e) := by
  exact ⟨fun _ => True, fun operational => operational = false, fun _ => True.intro,
    rfl, Bool.noConfusion, fun h => Bool.noConfusion (h true True.intro)⟩

/-- III.2.11. Christ's acts all depend upon an already subsisting personal
    subject. If an act merited that subject's union in advance, the act
    would have to precede the very union on which it depends. -/
theorem no_prior_personal_merit {Act : Type} (time : Act → Nat) (unionAt : Nat)
    (christsAct meritsUnion : Act → Prop)
    (fromConception : ∀ a, christsAct a → unionAt ≤ time a)
    (priority : ∀ a, meritsUnion a → time a < unionAt) :
    ∀ a, christsAct a → ¬ meritsUnion a :=
  fun a h m => Nat.not_lt_of_ge (fromConception a h) (priority a m)

/-- III.2.11, second argument concerning another person's merits. The
    Incarnation is a principle of grace; grace is a principle of merit.
    Strict explanatory priority prevents the merit from grounding its
    own prior principle. -/
theorem merit_cannot_ground_the_principle_of_grace {Ground : Type}
    (prior : Ground → Ground → Prop) (union grace merit : Ground)
    (trans : ∀ a b c, prior a b → prior b c → prior a c)
    (irreflexive : ∀ a, ¬ prior a a)
    (sourceOfGrace : prior union grace) (sourceOfMerit : prior grace merit) :
    ¬ prior merit union :=
  fun reverse => irreflexive union (trans union merit union (trans union grace merit sourceOfGrace sourceOfMerit) reverse)

/-- III.2.12. The two gifts can be present from the beginning of Christ's
    human life while neither is caused by essential human principles.
    The model distinguishes source and time for both union and habitual grace. -/
theorem natural_from_birth_distinct_from_natural_by_cause :
    ∃ (fromBirth fromHumanPrinciples fromDivine : Bool → Prop),
      (∀ gift, fromBirth gift ∧ fromDivine gift ∧ ¬ fromHumanPrinciples gift) ∧
      ¬ (∀ gift, fromBirth gift → fromHumanPrinciples gift) :=
  ⟨fun _ => True, fun _ => False, fun _ => True, fun _ => ⟨True.intro, True.intro, id⟩,
   fun same => same true True.intro⟩

end Aquinas.PersonalUnion
