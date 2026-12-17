import Scholasticism.Aquinas.PresenceAndRectitude
import Scholasticism.Aquinas.HumanSoul

namespace Aquinas.EmbodimentAndHappiness

/-- I-II.4.5 arg. 1 and ad 1. A separated soul lacks the complete
    nature of the composite while retaining an intellectual perfection. -/
theorem the_condition_required_of_an_intellectual_subject_can_remain_after_separation {S : Type}
    (s : S) (separated informsBody intellect capable : S → Prop) (apart : separated s)
    (loss : ∀ x, separated x → ¬ informsBody x) (retained : intellect s)
    (capacity : ∀ x, intellect x → capable x) :
    ¬ informsBody s ∧ capable s ∧ ¬ (∀ x, capable x → informsBody x) :=
  ⟨loss _ apart, capacity _ retained, fun all => loss _ apart (all _ (capacity _ retained))⟩

/-- I-II.4.5 arg. 2 and ad 2. The premise about an ordinary part
    cannot be extended to the intellectual soul without contradicting
    the subsistence conclusion of the First Part. -/
theorem the_subsisting_soul_is_an_exception_to_the_proposal_that_every_part_loses_its_being
    {E F : Type} (soul : E) (bodily organBound operatesApart subsists part : E → Prop)
    (knows : E → F → Prop) (range : ∀ f, knows soul f)
    (limit : ∀ x, bodily x ∨ organBound x → ∃ f, ¬ knows x f)
    (exercise : ∀ x, ¬ organBound x → operatesApart x) (being : ∀ x, operatesApart x → subsists x)
    (component : part soul) :
    subsists soul ∧ ¬ (∀ x, part x → ¬ subsists x) := by
  have self := (Aquinas.Prima.unrestricted_intellection_and_subsistence E F soul bodily organBound
    operatesApart subsists knows range limit exercise being).2
  exact ⟨self, fun all => all _ component self⟩

/-- I-II.4.5 arg. 3 and ad 3. A property can belong to a whole in
    virtue of a part. Its bearer can retain it when separated. -/
theorem a_perfection_predicated_through_a_part_can_persist_in_its_bearer {E : Type}
    (part whole : E) (belongsTo : E → E → Prop) (qualified retains hasAfter : E → Prop)
    (former : belongsTo part whole) (qualification : qualified part)
    (derivative : ∀ x y, belongsTo x y → qualified x → qualified y)
    (remains : retains part) (intrinsic : ∀ x, qualified x → retains x → hasAfter x) (different : part ≠ whole) :
    qualified whole ∧ (∃ x, hasAfter x ∧ x ≠ whole) :=
  ⟨derivative _ _ former qualification, part, intrinsic _ qualification remains, different⟩

/-- I-II.4.5 arg. 4 and ad 4. Contrariety excludes an operation.
    Lack of a further participation excludes only its full extension. -/
theorem an_unrealized_further_participation_does_not_have_the_effect_of_a_contrary {S : Type}
    (s : S) (enjoys bodyShares contrary complete : S → Prop) (joy : enjoys s)
    (lack : ¬ bodyShares s) (exclusion : ∀ x, contrary x → ¬ enjoys x)
    (full : ∀ x, complete x → bodyShares x) :
    ¬ contrary s ∧ ¬ complete s ∧ enjoys s ∧ ¬ (∀ x, ¬ bodyShares x → ¬ enjoys x) :=
  ⟨fun c => exclusion _ c joy, fun h => lack (full _ h), joy, fun all => all _ lack joy⟩

/-- I-II.4.5 arg. 5 and ad 5. A two-state model of extensive
    increase. The object and the degree of vision stay fixed while
    bodily participation is added. -/
theorem bodily_participation_can_increase_the_extension_with_equal_intensity :
    ∃ (degree : Bool → Nat) (shares : Bool → Bool → Prop),
      degree false = degree true ∧ 0 < degree true ∧ shares false false ∧
      ¬ shares false true ∧ shares true true ∧ (∀ b, shares false b → shares true b) := by
  refine ⟨fun _ => 1, fun state part => part = false ∨ state = true, ?_⟩
  simp

/-- I-II.4.5 arg. 6 and ad 6. A higher present degree and a lesser
    completeness relative to one's future capacity are compatible. -/
theorem an_angel_can_have_its_entire_measure_while_a_soul_already_has_the_clearer_vision :
    ∃ (clarity : Bool → Nat) (currently eventually : Bool → Bool → Prop),
      clarity false < clarity true ∧ (∀ mode, eventually false mode → currently false mode) ∧
      (∃ mode, eventually true mode ∧ ¬ currently true mode) := by
  refine ⟨fun soul => if soul then 2 else 1,
    fun _ mode => mode = false, fun soul mode => mode = false ∨ soul = true, ?_⟩
  exact ⟨by decide, fun _ h => h.resolve_right (by decide), true, Or.inr rfl, by decide⟩

/-- I-II.4.5 s.c. The Apocalypse premise about those who die in the
    Lord rules out universal deferral if it applies during separation. -/
theorem applying_the_apocalyptic_blessing_during_separation_excludes_universal_deferral {P : Type}
    (p : P) (diesInLord separated happy : P → Prop) (death : diesInLord p) (state : separated p)
    (apocalypse : ∀ x, diesInLord x → happy x) : happy p ∧ ¬ (∀ x, separated x → ¬ happy x) :=
  ⟨apocalypse _ death, fun all => all _ state (apocalypse _ death)⟩

/-- I-II.4.5 co. For embodied human intellection of a sensible nature
    the existing argument from images yields a bodily prerequisite. -/
theorem contemplation_of_a_sensible_nature_in_this_life_requires_a_bodily_organ {E F : Type}
    (mind : E) (nature : F) (understands particular turnsToImage sensed : E → F → Prop)
    (hasOrgan : E → Prop) (understanding : understands mind nature)
    (embodied : ∀ x f, understands x f → particular x f)
    (access : ∀ x f, particular x f → turnsToImage x f) (origin : ∀ x f, turnsToImage x f → sensed x f)
    (organ : ∀ x f, turnsToImage x f → hasOrgan x) :
    hasOrgan mind ∧ sensed mind nature := by
  obtain ⟨image, sensation⟩ := Aquinas.SenseAndBeatitude.an_embodied_act_of_contemplation_has_a_sensory_prerequisite_through_its_image
    mind nature understands particular turnsToImage sensed understanding embodied access origin
  exact ⟨organ _ _ image, sensation⟩

/-- I-II.4.5 co. The Pauline argument gives a positive example of
    vision. The argument about the medium excludes a bodily instrument
    in that operation under the stated account of images. -/
theorem pauline_presence_and_the_exclusion_of_images_distinguish_the_two_grounds_for_separated_vision
    {P : Type} (p : P) (separated present faithAlone sees viaImage needsBody : P → Prop)
    (paul : ∀ x, separated x → present x) (away : ∀ x, faithAlone x → ¬ present x)
    (modes : ∀ x, faithAlone x ∨ sees x) (saint : separated p)
    (medium : ∀ x, needsBody x → viaImage x) (essence : ∀ x, sees x → ¬ viaImage x) :
    sees p ∧ ¬ needsBody p ∧ ¬ (∀ x, separated x → ¬ sees x) := by
  have vision := Aquinas.MoralConditions.separated_saints_have_vision separated present faithAlone sees p paul away modes saint
  exact ⟨vision, fun h => essence _ vision (medium _ h), fun all => all _ saint vision⟩

/-- I-II.4.6 arg. 1 and ad 1. The good which adorns happiness can
    differ from the good in whose attainment its essence consists. -/
theorem bodily_excellence_can_adorn_happiness_without_being_its_object {G : Type}
    (body : G) (bodily adorns ultimate : G → Prop) (kind : bodily body) (decor : adorns body)
    (object : ∀ g, bodily g → ¬ ultimate g) :
    adorns body ∧ ¬ ultimate body ∧ ¬ (∀ g, adorns g → ultimate g) :=
  ⟨decor, object _ kind, fun all => object _ kind (all _ decor)⟩

/-- I-II.4.6 arg. 2 and ad 2. A factor can block an operation even
    when it contributes nothing to its production as an instrument. -/
theorem a_noninstrumental_condition_can_matter_by_removing_an_impediment {S : Type}
    (s : S) (instrument burdens unobstructed : S → Prop) (independent : ¬ instrument s)
    (heavy : burdens s) (impediment : ∀ t, burdens t → ¬ unobstructed t) :
    ¬ unobstructed s ∧ ¬ (∀ t, ¬ instrument t → unobstructed t) :=
  ⟨impediment _ heavy, fun all => impediment _ heavy (all _ independent)⟩

/-- I-II.4.6 arg. 3 and ad 3. An abstracted intellect need not lack
    every body if a spiritual body is wholly subject to the spirit. -/
theorem removal_of_the_corruptible_burden_is_compatible_with_spiritual_embodiment {S : Type}
    (s : S) (spiritual embodied burdens : S → Prop) (raised : spiritual s)
    (bodily : ∀ t, spiritual t → embodied t) (ordered : ∀ t, spiritual t → ¬ burdens t) :
    embodied s ∧ ¬ burdens s ∧ ¬ (∀ t, ¬ burdens t → ¬ embodied t) :=
  ⟨bodily _ raised, ordered _ raised, fun all => all _ (ordered _ raised) (bodily _ raised)⟩

/-- I-II.4.6 s.c. A bodily good can fall within the promised reward.
    The identification of the bodily image in Isaiah is exegetical. -/
theorem the_reward_promised_in_isaiah_includes_a_bodily_good_on_the_stated_reading {G : Type}
    (renewal : G) (promised bodily inReward : G → Prop) (isaiah : promised renewal)
    (bones : bodily renewal) (reward : ∀ g, promised g → inReward g) :
    ∃ g, bodily g ∧ inReward g := ⟨renewal, bones, reward _ isaiah⟩

/-- I-II.4.6 co. Distinguish the perfected subject's natural union
    from the two directions in which a spiritual body and complete
    beatitude relate: absence of obstruction and consequent overflow. -/
theorem natural_union_and_the_two_roles_of_the_spiritual_body_exclude_compulsory_flight {P G : Type}
    (p : P) (union : G) (natural excludes : P → G → Prop) (perfect flee burdens overflow incorrupt : P → Prop)
    (nature : natural p union) (fitting : ∀ x y, perfect x → natural x y → ¬ excludes x y)
    (flight : ∀ x, flee x → excludes x union) (blessed : perfect p)
    (hindrance : ∀ x, burdens x → ¬ perfect x)
    (communicates : ∀ x, perfect x → overflow x) (body : ∀ x, overflow x → incorrupt x) :
    ¬ flee p ∧ ¬ burdens p ∧ incorrupt p :=
  ⟨Aquinas.MoralConditions.perfection_does_not_require_disembodiment natural excludes perfect flee p union nature fitting flight blessed,
   fun h => hindrance _ h blessed, body _ (communicates _ blessed)⟩

/-- I-II.4.5 co. Augustine reports the difference in mode of vision
    and allows a less manifest cause. Even granting a natural desire
    in both cases does not establish its causal role from the comparison. -/
theorem augustines_alternative_explanations_leave_the_causal_role_of_natural_desire_open :
    ∃ (hasDesire differs : Bool → Prop) (accountsFor : Bool → Bool → Prop),
      (∀ s, hasDesire s ∧ differs s) ∧ (∀ s, accountsFor s true ∨ accountsFor s false) ∧
      (∀ s c, accountsFor s c → differs s) ∧ accountsFor true true ∧
      (accountsFor false false ∧ ¬ accountsFor false true) := by
  refine ⟨fun _ => True, fun _ => True, fun state cause => state = cause,
    fun _ => ⟨True.intro, True.intro⟩, ?_, fun _ _ _ => True.intro, rfl, rfl, by decide⟩
  intro s
  cases s <;> simp

end Aquinas.EmbodimentAndHappiness
