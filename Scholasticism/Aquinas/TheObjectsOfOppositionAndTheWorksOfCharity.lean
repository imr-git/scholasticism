import Scholasticism.Aquinas.Prologues

namespace Aquinas.TheObjectsOfOppositionAndTheWorksOfCharity

inductive ContraryToPeace where
  | discord | contention | schism | quarrel | sedition | war
  deriving DecidableEq

inductive ModeOfOpposition where
  | inward | speech | deed
  deriving DecidableEq

def mode : ContraryToPeace → ModeOfOpposition
  | .discord => .inward
  | .contention => .speech
  | _ => .deed

def namedAmongDeedsAtFirst (c : ContraryToPeace) : Prop :=
  c = .schism ∨ c = .quarrel ∨ c = .war

def namedAmongDeedsLater (c : ContraryToPeace) : Prop :=
  namedAmongDeedsAtFirst c ∨ c = .sedition

/-- II-II.10, prologue. Aquinas pairs unbelief with faith and blasphemy with its confession. In a model where the two terms of opposition are distinguished, those relations cannot be identified merely because confession proceeds from faith. The proof uses no premise excluding their occurrence in the same person. -/
theorem opposition_to_faith_and_opposition_to_its_confession_are_distinguished_by_what_is_opposed
    {O : Type}
    (objectOf : O → O)
    (unbelief blasphemy faith confession : O)
    (first : objectOf unbelief = faith)
    (second : objectOf blasphemy = confession)
    (distinction : faith ≠ confession) :
    objectOf unbelief ≠ objectOf blasphemy ∧ unbelief ≠ blasphemy := by
  have different : objectOf unbelief ≠ objectOf blasphemy := fun h => distinction (first.symm.trans (h.trans second))
  exact ⟨different,fun eq => different (congrArg objectOf eq)⟩

/-- II-II.31, prologue. The prologue calls almsgiving a part of beneficence and fraternal correction a kind of almsgiving. The inclusions imply that correction is a work of beneficence. A material gift satisfying the first relation but not the description of correction separates the converse. -/
theorem fraternal_correction_as_spiritual_alms_falls_under_beneficence_while_the_converse_requires_another_premise
    {A : Type}
    (corrects alms benefits : A → Prop)
    (materialGift : A)
    (correction : ∀ a, corrects a → alms a)
    (gift : ∀ a, alms a → benefits a)
    (food : alms materialGift ∧ ¬ corrects materialGift) :
    (∀ a, corrects a → benefits a) ∧ ¬ (∀ a, benefits a → corrects a) := ⟨fun a h => gift a (correction a h),fun all => food.2 (all _ (gift _ food.1))⟩

/-- II-II.35, prologue. The prologue divides the joy of charity by its objects and assigns acedia to the divine good and envy to a neighbor’s good. In the stated example someone grieves over the latter and not over the former. This separates the two descriptions without ranking the goods or denying that both dispositions can occur together. -/
theorem sorrow_at_the_divine_good_and_sorrow_at_a_neighbors_good_distinguish_two_oppositions_to_joy
    {P G : Type}
    (sorrows : P → G → Prop)
    (acedia envy : P → Prop)
    (divine neighboring : G)
    (subject : P)
    (oppositionOne : ∀ p, acedia p ↔ sorrows p divine)
    (oppositionTwo : ∀ p, envy p ↔ sorrows p neighboring)
    (exampleCase : sorrows subject neighboring ∧ ¬ sorrows subject divine) :
    envy subject ∧ ¬ acedia subject ∧ ¬ (∀ p, envy p → acedia p) := ⟨(oppositionTwo _).2 exampleCase.1,fun h => exampleCase.2 ((oppositionOne _).1 h),fun all => exampleCase.2 ((oppositionOne _).1 (all _ ((oppositionTwo _).2 exampleCase.1)))⟩

/-- II-II.37, prologue. Aquinas locates discord in the heart, contention in speech, and schism, quarrelling and war among deeds. The three outward examples may therefore differ as named offenses while sharing one mode of opposition. The theorem states the first list as inclusions.. -/
theorem the_inward_spoken_and_outward_division_of_opposition_to_peace_places_the_three_initial_examples_in_the_same_mode
:
    mode .discord ≠ mode .contention ∧
    (∀ c, namedAmongDeedsAtFirst c → mode c = .deed) ∧
    (ContraryToPeace.schism ≠ .quarrel ∧ mode .schism = mode .quarrel) := by
  refine ⟨by decide,?_,by decide⟩
  intro c h
  rcases h with h | h | h <;> subst c <;> rfl

/-- II-II.39, prologue. The first inventory named three deeds. This prologue also names sedition. Applying the earlier classification and checking the added case proves that the second list still consists of deeds and properly extends the first inventory. No change to the heart-and-speech distinction is needed.. -/
theorem the_later_list_adds_sedition_without_changing_the_earlier_classification_of_deeds
:
    (∀ c, namedAmongDeedsLater c → mode c = .deed) ∧
    (∃ c, namedAmongDeedsLater c ∧ ¬ namedAmongDeedsAtFirst c) := by
  have earlier := the_inward_spoken_and_outward_division_of_opposition_to_peace_places_the_three_initial_examples_in_the_same_mode.2.1
  constructor
  · intro c h
    rcases h with first | added
    · exact earlier _ first
    · subst c
      rfl
  · exact ⟨.sedition, Or.inr rfl, by simp [namedAmongDeedsAtFirst]⟩

/-- II-II.43, prologue. Aquinas assigns unjust injury to justice and singles out scandal for its opposition to charity. Applying the two stated grounds to one deed is consistent with that distinction. The arrangement of questions by formal ground does not require disjoint sets of deeds. -/
theorem one_deed_can_be_an_unjust_injury_and_also_a_stumbling_block_on_distinct_grounds
    {A : Type}
    (unjustInjury stumblingBlock againstJustice againstCharity : A → Prop)
    (deed : A)
    (both : unjustInjury deed ∧ stumblingBlock deed)
    (justice : ∀ a, unjustInjury a → againstJustice a)
    (charity : ∀ a, stumblingBlock a → againstCharity a) :
    (againstJustice deed ∧ againstCharity deed) ∧ ¬ (∀ a, againstJustice a → ¬ againstCharity a) := ⟨⟨justice _ both.1,charity _ both.2⟩,fun all => all _ (justice _ both.1) (charity _ both.2)⟩

end Aquinas.TheObjectsOfOppositionAndTheWorksOfCharity
