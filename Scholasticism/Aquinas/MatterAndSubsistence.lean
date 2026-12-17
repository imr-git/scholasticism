import Scholasticism.Aquinas.Simplicity
import Scholasticism.Aquinas.KnowingThatGodIs
import Scholasticism.Aquinas.ScripturalSenses

namespace Aquinas.MatterAndSubsistence

/-- I.3.2 ad 1. The soul in Hebrews 10 is named through an act of will.
    Apply the distinction between a figure and its literal intention. -/
theorem the_soul_named_in_hebrews_can_signify_what_the_will_approves {W T : Type}
    (word : W) (approval informingSoul : T) (intends : W → T) (literal : W → T → Prop)
    (act : intends word = approval) (meaning : ∀ w t, literal w t ↔ intends w = t)
    (distinct : approval ≠ informingSoul) : literal word approval ∧ ¬ literal word informingSoul :=
  Aquinas.ScripturalSenses.the_arm_signifies_operative_power_in_the_literal_sense
    word approval informingSoul intends literal act meaning distinct

/-- I.3.2 ad 2. Naming anger from the effect of punishment leaves open
    whether the one who punishes undergoes the corresponding passion. -/
theorem a_shared_punitive_effect_does_not_force_a_shared_passion :
    ∃ (angry punishes : Bool → Prop), (∀ x, angry x → punishes x) ∧
      (∃ x, angry x ∧ punishes x) ∧ (∃ x, punishes x ∧ ¬ angry x) :=
  ⟨fun x => x = true, fun _ => True, fun _ _ => True.intro,
    ⟨true, rfl, True.intro⟩, ⟨false, True.intro, Bool.noConfusion⟩⟩

/-- I.3.2 s.c. Dimensional quantity inheres in matter. Under the
    corresponding bodily criterion, I.3.1 excludes a material composite. -/
theorem incorporeality_excludes_a_dimensionally_extended_material_composite {E G : Type}
    (c : Aquinas.Prima.Composition E G) (composite : Prop)
    (extended : composite → c.quantitative) (bodily : c.quantitative → c.body)
    (divisibility : c.body → c.quantitative) (potential : c.quantitative → c.potential)
    (pure : ¬ c.potential) : ¬ composite :=
  fun h => Aquinas.Prima.first_is_incorporeal c divisibility potential pure (bodily (extended h))

/-- I.3.2 co., second proof. Perfection received from form is participated
    goodness. A prior essential good would contradict the primacy of God. -/
theorem material_participation_in_goodness_would_require_a_prior_good {E : Type}
    (g : E) (composite receivesGood participates : E → Prop) (prior : E → E → Prop)
    (byForm : ∀ x, composite x → receivesGood x) (borrowed : ∀ x, receivesGood x → participates x)
    (priority : ∀ x, participates x → ∃ a, prior a x) (first : ¬ ∃ a, prior a g) : ¬ composite g :=
  fun h => first (priority g (borrowed g (byForm g h)))

/-- I.3.2 co., third proof. If agency through a received form requires
    derivation, a per se first agent is formal in its own right. -/
theorem agency_through_received_form_excludes_being_the_first_agent {E : Type}
    (g : E) (agent composite byReceipt perSeForm derivative : E → Prop)
    (acts : agent g) (division : ∀ x, agent x → byReceipt x ∨ perSeForm x)
    (reception : ∀ x, composite x → byReceipt x) (depends : ∀ x, byReceipt x → derivative x)
    (first : ¬ derivative g) : perSeForm g ∧ ¬ composite g :=
  ⟨(division g acts).resolve_left (fun hr => first (depends g hr)),
   fun h => first (depends g (reception g h))⟩

/-- I.3.2 arg. 3 and ad 3. Material individuation applies to forms
    receivable in matter. Subsistence without reception supplies the
    alternative reason why this form cannot be common to several subjects. -/
theorem individuation_by_subsistence_need_not_involve_a_material_receiver {F : Type}
    (f : F) (individual subsists receivable designatedMatter : F → Prop)
    (alone : subsists f) (incommunicable : ∀ x, subsists x → ¬ receivable x)
    (criterion : ∀ x, subsists x → ¬ receivable x → individual x)
    (matter : ∀ x, designatedMatter x → receivable x) :
    individual f ∧ ¬ designatedMatter f ∧ ¬ (∀ x, individual x → designatedMatter x) := by
  have single := criterion f alone (incommunicable f alone)
  have noMatter := fun h => incommunicable f alone (matter f h)
  exact ⟨single, noMatter, fun all => noMatter (all f single)⟩

/-- I.3.3 co. This flesh and these bones belong to the individual but do
    not enter the specific definition of humanity. The two accounts
    therefore differ on a determinate constituent. -/
theorem designated_flesh_distinguishes_the_individual_from_its_specific_account {F : Type}
    (thisFlesh : F) (inIndividual inDefinition : F → Prop) (embodied : inIndividual thisFlesh)
    (common : ¬ inDefinition thisFlesh) : ¬ (∀ f, inIndividual f ↔ inDefinition f) :=
  fun same => common ((same thisFlesh).1 embodied)

/-- I.3.3 arg. 1 and ad 1. A concrete and an abstract expression can have
    distinct modes of signifying while referring to the same thing. -/
theorem the_concrete_and_abstract_names_can_corefer_under_distinct_conceptions :
    ∃ (reference : Bool → Unit) (mode : Bool → Bool), reference false = reference true ∧
      mode false ≠ mode true := ⟨fun _ => (), id, rfl, Bool.noConfusion⟩

/-- I.3.3 arg. 2 and ad 2. Several created features can jointly represent
    one simple source. A many-to-one representation refutes the transfer
    of a distinction between representatives to their source. -/
theorem multiplicity_in_the_representation_can_image_one_simple_source :
    ∃ (represents : Bool → Unit → Prop), (∀ x, represents x ()) ∧
      ¬ (∀ a b, represents a () → represents b () → a = b) :=
  ⟨fun _ _ => True, fun _ => True.intro, fun all => Bool.noConfusion (all false true True.intro True.intro)⟩

/-- I.3.3 s.c. Aquinas takes John's predication of life itself as
    identity. Its extension to deity depends on the analogy between life
    and the living one, and deity and God. -/
theorem predication_of_life_itself_supports_identity_with_deity_given_the_analogy {E : Type}
    (g life deity : E) (isItself : E → E → Prop) (john : isItself g life)
    (analogy : isItself g life → isItself g deity) (identity : ∀ x y, isItself x y → x = y) :
    g = life ∧ g = deity := ⟨identity _ _ john, identity _ _ (analogy john)⟩

/-- I.3.4 arg. 1 and ad 1. A nature that excludes rationality and the
    common account of animal that leaves it undetermined exemplify two
    different senses of being without an addition. -/
theorem excluding_a_determination_differs_from_leaving_it_unspecified :
    ∃ (common exclusive rational : Bool → Prop),
      (∀ x, exclusive x → common x ∧ ¬ rational x) ∧
      (∃ x, exclusive x) ∧ (∃ x, common x ∧ rational x) ∧ (∃ x, common x ∧ ¬ rational x) := by
  refine ⟨fun _ => True, fun x => x = false, fun x => x = true, ?_, ⟨false, rfl⟩,
    ⟨true, True.intro, rfl⟩, ⟨false, True.intro, Bool.noConfusion⟩⟩
  rintro x rfl
  exact ⟨True.intro, Bool.noConfusion⟩

/-- I.3.4 arg. 2 and ad 2. The nominal description reached from an effect
    can pick out a unique existing cause. The existential proposition
    can be affirmed while neither its essence nor its act is comprehended. -/
theorem an_existential_judgment_about_god_can_precede_comprehension_of_his_being {E : Type}
    (effect g : E) (existsNow proper grasps : E → Prop) (causes : E → E → Prop)
    (observed : existsNow effect) (depends : existsNow effect → ∃ c, causes c effect)
    (priority : ∀ c, causes c effect → existsNow c) (meaning : ∀ c, causes c effect → proper c)
    (finite : ∀ c, proper c → ¬ grasps c) (identifies : ∀ c, proper c → c = g) :
    existsNow g ∧ ¬ grasps g := by
  obtain ⟨c, hc, name, limit⟩ := Aquinas.KnowingThatGodIs.a_disproportionate_effect_can_identify_an_existing_cause_without_comprehension
    effect existsNow proper grasps causes observed depends priority meaning finite
  exact identifies c name ▸ And.intro hc limit

/-- I.3.4 s.c. Aquinas applies his received wording of Hilary to the
    divine act of being. Hilary VII.11 argues for the natural title God
    in John 1:1. The uniqueness assumed here concerns the divine reality
    under an essential description. -/
theorem hilarys_subsisting_truth_identifies_what_subsists_with_its_act {E : Type}
    (g being : E) (subsists : E → Prop) (subject : subsists g) (hilary : subsists being)
    (unique : ∀ a b, subsists a → subsists b → a = b) : g = being :=
  unique g being subject hilary

/-- I.3.4 co., second proof. A distinct essence would receive the
    actuality of being, introducing a potency in pure act. -/
theorem pure_act_excludes_an_essence_receptive_of_a_distinct_act_of_being {E : Type}
    (essence being : E) (receptive potential : E → Prop) (act : essence ≠ being → receptive essence)
    (reception : ∀ e, receptive e → potential e) (pure : ¬ potential essence) : essence = being :=
  Classical.byContradiction (fun h => pure (reception essence (act h)))

/-- I.3.4 co., third proof. I.3.3 identifies God with his essence.
    Having existence without being it would put that very subsistent
    being in the order of participants. -/
theorem a_first_being_identical_with_its_essence_cannot_participate_in_existence {E G : Type}
    (c : Aquinas.Prima.Composition E G) (receptive : c.matter → c.potential)
    (pure : ¬ c.potential) (individuation : c.substance ≠ c.essence → c.matter)
    (participates : E → Prop) (borrowed : c.substance ≠ c.actOfBeing → participates c.substance)
    (first : ¬ participates c.substance) : c.essence = c.actOfBeing := by
  have identity := Aquinas.Prima.subsistent_nature c receptive pure individuation
  have selfBeing : c.substance = c.actOfBeing := Classical.byContradiction (fun h => first (borrowed h))
  exact identity.symm.trans selfBeing

end Aquinas.MatterAndSubsistence
