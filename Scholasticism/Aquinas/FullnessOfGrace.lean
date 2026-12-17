import Scholasticism.Aquinas.OrderOfAssumption
import Scholasticism.Aquinas.MoralVirtuesInGlory

namespace Aquinas.FullnessOfGrace

/-- III.7.1 and .9: given the receiver order and monotonicity of participation,
    the maximally near recipient has at least the grace received by any other.
    This concerns the created perfection of the human soul. -/
theorem proximity_orders_participation {Soul : Type} (christ : Soul) (near degree : Soul → Nat)
    (closest : ∀ s, near s ≤ near christ)
    (influx : ∀ a b, near a ≤ near b → degree a ≤ degree b) :
    ∀ s, degree s ≤ degree christ := fun s => influx s christ (closest s)

/-- III.7.1. Operation proper to human nature requires an elevated created
    power; a mediator who communicates divine gifts also possesses what he
    communicates. These are two further grounds, independent of proximity. -/
theorem operation_and_communication_each_require_a_gift {Soul : Type} (christ : Soul)
    (enjoys elevated communicates hasGift : Soul → Prop)
    (raises : ∀ s, enjoys s → elevated s) (participates : ∀ s, elevated s → hasGift s)
    (fullSource : ∀ s, communicates s → hasGift s) :
    (enjoys christ → hasGift christ) ∧ (communicates christ → hasGift christ) :=
  ⟨fun e => participates christ (raises christ e), fullSource christ⟩

/-- III.7.2. Effect on a power proceeds from grace through a virtue. For
    each act of a power proper to this state there is a disposing virtue. -/
theorem from_a_perfected_source_to_the_virtues_of_the_powers {Act Power Virtue : Type}
    (proper : Act → Prop) (power : Act → Power) (perfects : Virtue → Power → Prop)
    (fits : Virtue → Act → Prop) (full : ∀ a, proper a → ∃ v, perfects v (power a) ∧ fits v a) :
    ∀ p, (∃ a, proper a ∧ power a = p) → ∃ v, perfects v p := by
  rintro p ⟨a, h, rfl⟩
  obtain ⟨v, perf, _⟩ := full a h
  exact ⟨v, perf⟩

/-- III.7.3. Apply I–II.67.3: vision of the divine essence at the same
    instant and of the same object excludes faith in that respect. -/
theorem vision_from_conception_excludes_faith {T O : Type} (god : O)
    (faith vision beatified : T → O → Prop) (fromFirst : ∀ t, beatified t god)
    (sees : ∀ t o, beatified t o → vision t o) (unseen : ∀ t o, faith t o → ¬ vision t o) :
    ∀ t, ¬ faith t god := fun t =>
  Aquinas.MoralVirtuesInGlory.faith_and_vision_exclude_each_other_for_the_same_object
    faith vision beatified t god (fromFirst t) sees unseen

/-- III.7.4. Apply I–II.67.4. Already possessing the principal good of
    theological hope does not preclude expecting the future glory of the body. -/
theorem fruition_and_the_expectation_of_bodily_glory {A O : Type} (a : A) (god bodyGlory : O)
    (hopes possesses enjoys : A → O → Prop) (fruition : enjoys a god)
    (enjoyed : ∀ s o, enjoys s o → possesses s o) (awaited : ∀ s o, hopes s o → ¬ possesses s o)
    (future : hopes a bodyGlory) : ¬ hopes a god ∧ hopes a bodyGlory ∧ bodyGlory ≠ god := by
  have ends := Aquinas.MoralVirtuesInGlory.attainment_of_the_hoped_for_end_terminates_hope
    hopes possesses enjoys a god fruition enjoyed awaited
  exact ⟨ends,future,fun e => ends (e ▸ future)⟩

/-- III.7.5. A gift perfects the power according to its motion by the Spirit.
    Distinct respects of reception and giving preserve the one personal subject. -/
theorem the_giver_can_receive_in_the_assumed_nature :
    ∃ (gives receives : Bool → Prop), gives true ∧ receives false ∧
      ¬ receives true ∧ ¬ gives false :=
  ⟨fun divine => divine = true, fun divine => divine = false,
    rfl, rfl, Bool.noConfusion, Bool.noConfusion⟩

theorem movement_by_the_spirit_fits_each_power_for_its_act {P G : Type}
    (moved ready : P → Prop) (disposes : G → P → Prop)
    (perfectMotion : ∀ p, moved p) (gift : ∀ p, moved p → ∃ g, disposes g p)
    (useGift : ∀ g p, disposes g p → ready p) : ∀ p, ready p := by
  intro p
  obtain ⟨g, h⟩ := gift p (perfectMotion p)
  exact useGift g p h

/-- III.7.6. The gift can have the eminence of divine goodness as its object
    without the personal threat of fault or punishment being its object. -/
theorem reverence_can_remain_without_servile_fear :
    ∃ (venerates dreads : Bool → Prop), venerates true ∧ ¬ dreads true ∧
      ¬ (∀ p, venerates p → dreads p) :=
  ⟨fun p => p = true, fun _ => False, rfl, id, fun rule => rule true rfl⟩

/-- III.7.7. The scope of a principal teacher's equipment concerns the
    means required for manifestation. Choosing not to exercise an available
    gift on a particular mission leaves its possession open (ad 3). -/
theorem means_of_teaching_and_their_exercise {G W : Type}
    (needed able : G → Prop) (exercises : G → W → Prop) (means : ∀ g, needed g → able g)
    (g : G) (occasion : W) (required : needed g) (unused : ¬ exercises g occasion) :
    able g ∧ ¬ (∀ x, able x → exercises x occasion) :=
  ⟨means g required, fun usually => unused (usually g (means g required))⟩

/-- III.7.8. The index for prophetic remoteness is the speaker's fellow
    wayfarers; faith instead requires non-vision in the knower himself. -/
theorem a_seer_can_announce_what_is_hidden_from_his_fellows :
    ∃ (sees announces : Bool → Bool → Prop) (sharesWay : Bool → Prop),
      sharesWay true ∧ sharesWay false ∧ sees true true ∧ announces true true ∧ ¬ sees false true ∧
      ¬ (∀ p q, sharesWay p → sharesWay q → sees p true → sees q true) :=
  ⟨fun p _ => p = true, fun p _ => p = true, fun _ => True, True.intro, True.intro, rfl, rfl, Bool.noConfusion,
    fun h => Bool.noConfusion (h true false True.intro True.intro rfl)⟩

/-- III.7.9. Intensive maximum and extension to all effects have different
    grounds. The former uses III.7.1; the latter the universal scope of the
    principle from which recipients receive what they have. -/
theorem two_dimensions_of_fullness {Soul Effect : Type} (christ : Soul)
    (near degree : Soul → Nat) (realized : Effect → Prop) (fromSource : Soul → Effect → Prop)
    (closest : ∀ s, near s ≤ near christ) (influx : ∀ a b, near a ≤ near b → degree a ≤ degree b)
    (universal : ∀ e, realized e → fromSource christ e) :
    (∀ s, degree s ≤ degree christ) ∧ (∀ e, realized e → fromSource christ e) :=
  ⟨proximity_orders_participation christ near degree closest influx, universal⟩

/-- III.7.10. Full for the needs of an office is compatible with an effect
    lying outside that office. Fullness of universal scope covers that too. -/
theorem fullness_for_an_office_can_be_particular :
    ∃ (required supplied : Bool → Bool → Prop),
      (∀ s e, required s e → supplied s e) ∧ (∀ e, supplied true e) ∧
      (¬ supplied false true ∧ supplied false false) :=
  ⟨fun s e => s = true ∨ e = false, fun s e => s = true ∨ e = false,
    fun _ _ h => h, fun _ => Or.inl rfl, fun h => h.elim Bool.noConfusion Bool.noConfusion,
    Or.inr rfl⟩

/-- III.7.11. Universal range of effects need not exceed the finite degree
    the recipient has as a created being. Neither measure describes the
    infinity predicated of the divine personal terminus. -/
theorem finite_subject_and_unrestricted_range {Effect : Type} (capacity : Nat) :
    ∃ (degree : Nat) (reaches : Effect → Prop), degree ≤ capacity ∧
      (∀ e, reaches e) ∧ ¬ (∃ n, degree < n ∧ n ≤ degree) :=
  ⟨capacity, fun _ => True, Nat.le_refl _, fun _ => True.intro,
    fun ⟨_,larger,bound⟩ => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le larger bound)⟩

/-- III.7.12. A subject can be at the attainable maximum, despite there
    being a larger mathematical number. Growing manifestations can occur
    at a later age while the attained habitual degree is unchanged. -/
theorem habit_at_the_maximum_and_progress_in_works (limit : Nat) :
    ¬ (∃ n, limit < n ∧ n ≤ limit) ∧
      ∃ (habit works : Bool → Nat), habit false = limit ∧ habit true = limit ∧
        works false < works true ∧ limit < limit + 1 :=
  ⟨fun ⟨_,gt,le⟩ => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le gt le),
    fun _ => limit, fun grown => if grown then 1 else 0, rfl, rfl, by decide, Nat.lt_succ_self _⟩

/-- III.7.13. The actions informed by habitual grace belong to a hypostasis.
    If that hypostasis is presupposed through personal union, the requirements
    for habitual grace lead back to union. The exclusion of the reverse order
    applies the III.6.6 argument about strict priority. -/
theorem habitual_grace_presupposes_the_acting_subject {R : Type} (union subject habit : R)
    (prior : R → R → Prop) (irrefl : ∀ x, ¬ prior x x)
    (trans : ∀ x y z, prior x y → prior y z → prior x z)
    (subsistence : subject = union) (agent : prior subject habit) :
    prior union habit ∧ ¬ prior habit union := by
  subst subject
  exact ⟨agent, (Aquinas.OrderOfAssumption.grace_as_term_and_as_consequence_cannot_mediate
    union union habit prior irrefl trans rfl agent).2⟩

/-- III.7.3 ad 2–3 and .9 ad 1. The mode of assent can change while
    its firmness and the excellence of obedience remain. Certitude alone
    does not characterize the act of believing an unseen object. -/
theorem firmness_alone_does_not_specify_faith :
    ∃ (firm obedient sees believes : Bool → Prop), (∀ s, firm s ∧ obedient s) ∧
      (∀ s, believes s ↔ ¬ sees s) ∧ believes false ∧ sees true ∧ ¬ believes true :=
  ⟨fun _ => True, fun _ => True, fun s => s = true, fun s => ¬ s = true,
    fun _ => ⟨True.intro,True.intro⟩, fun _ => Iff.rfl, Bool.noConfusion, rfl, fun h => h rfl⟩

/-- III.7.7 ad 3. Universal competence without universal exercise: tongues
    can be available even when the hearers of the present mission have
    no need for a foreign language. -/
theorem one_mission_can_call_for_only_one_language :
    ∃ (canSpeak uses : Bool → Prop), (∀ l, canSpeak l) ∧ uses false ∧ ¬ uses true :=
  ⟨fun _ => True, fun l => l = false, fun _ => True.intro, rfl, Bool.noConfusion⟩

/-- III.7.9 ad 2. Making someone just need not be a transition from
    guilt if the gift is present from that subject's first instant. -/
theorem sanctified_from_the_first_instant_without_prior_guilt :
    ∃ (inhabits just guilty : Nat → Prop), (∀ t, inhabits t → just t) ∧
      inhabits 0 ∧ just 0 ∧ ¬ (∃ t, t < 0 ∧ guilty t) :=
  ⟨fun _ => True, fun _ => True, fun _ => False, fun _ _ => True.intro, True.intro,
    True.intro, fun ⟨t,h,_⟩ => Nat.not_lt_zero t h⟩

/-- III.7.11 ad 3. Increasing a number on one scale need not confer the
    range proper to a universal principle. Every degree on the particular
    scale still lacks at least one effect. -/
theorem growth_in_degree_need_not_widen_scope :
    ∃ (acts : Nat → Bool → Prop), (∀ n, acts n false) ∧
      (∀ n e, acts n e → acts (n+1) e) ∧ ¬ (∃ n, ∀ e, acts n e) :=
  ⟨fun _ e => e = false, fun _ => rfl, fun _ _ h => h,
    fun ⟨_, universal⟩ => Bool.noConfusion (universal true)⟩

/-- III.7.13, first two grounds. The Son's and the Spirit's missions are
    identified through their respective effects. A distinct route follows
    presence of the cause to its effect. Neither route orders the gifts
    by time without an additional premise. -/
theorem priority_from_missions_and_from_divine_presence {R : Type}
    (union habit sonMission spiritMission presence influence : R)
    (prior : R → R → Prop) (incarnation : union = sonMission) (indwelling : habit = spiritMission)
    (personalPresence : presence = union) (createdGift : influence = habit) :
    (prior sonMission spiritMission → prior union habit) ∧
      (prior presence influence → prior union habit) := by
  constructor
  · intro order
    simpa [incarnation, indwelling] using order
  · intro order
    simpa [personalPresence, createdGift] using order

end Aquinas.FullnessOfGrace
