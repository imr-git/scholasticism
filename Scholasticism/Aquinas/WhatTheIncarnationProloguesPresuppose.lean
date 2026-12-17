import Scholasticism.Aquinas.IntegralHumanity
import Scholasticism.Aquinas.HeadAndMembers
import Scholasticism.Aquinas.KnowledgeInChrist
import Scholasticism.Aquinas.TertiaNativity

namespace Aquinas.IncarnationPrologues

/-- III.4 pr. takes the nature and its parts as assumed. III.5.3 supplies the
    hylomorphic premise for identifying the soul that informs this very body.
    The conclusion identifies a constituent under the rule of assumption of
    integral parts. It makes no assertion about every possible defect. -/
theorem assumption_of_the_integral_parts_reaches_the_rational_soul_of_this_body
    {Body Soul : Type} (body : Body) (flesh : Body → Prop) (forms : Soul → Body → Prop)
    (human rational assumed : Soul → Prop) (actualFlesh : flesh body)
    (species : ∀ b, flesh b → ∃ s, forms s b ∧ human s)
    (difference : ∀ s, human s → rational s)
    (integral : ∀ s, forms s body → rational s → assumed s) :
    ∃ s, forms s body ∧ rational s ∧ assumed s := by
  obtain ⟨s, form, reason⟩ := IntegralHumanity.specifically_human_flesh_requires_a_rational_soul
    body flesh forms human rational actualFlesh species difference
  exact ⟨s, form, reason, integral s form reason⟩

/-- III.7 pr. distinguishes grace in Christ as an individual and as head.
    III.8.5 makes one eminent habit suffice in these two respects. A rule
    assigning every personal habit a numerically different gift of headship
    therefore fails when the same habit perfects Christ and reaches a member. -/
theorem personal_grace_and_its_effect_in_a_member_need_not_require_two_gifts
    {Gift Member : Type} (grace : Gift) (member : Member)
    (perfects eminent : Gift → Prop) (gives : Gift → Member → Prop)
    (own : perfects grace) (full : eminent grace)
    (spread : ∀ g, perfects g → eminent g → ∀ m, gives g m) :
    ¬ (∀ g h, perfects g → gives h member → g ≠ h) := by
  obtain ⟨g, _, personal, outward⟩ := HeadAndMembers.one_habit_with_personal_and_communicative_effects
    grace perfects eminent gives own full spread
  intro separate
  exact separate g g personal (outward member) rfl

/-- III.10 pr. applies the First Part's account of beatific vision to Christ's
    created soul. Seeing the same essence does not make the created act
    adequate to the object as the divine act is. -/
theorem the_created_soul_is_a_counterexample_to_identifying_vision_with_comprehension
    {Knower : Type} (soul divine : Knower) (created sees comprehends unlimited : Knower → Prop)
    (human : created soul) (vision : sees soul)
    (finite : ∀ s, created s → ¬ unlimited s) (adequate : ∀ s, comprehends s → unlimited s)
    (divineKnowledge : comprehends divine) :
    sees soul ∧ soul ≠ divine ∧ ¬ (∀ s, sees s → comprehends s) := by
  obtain ⟨sight, partialKnowledge⟩ := KnowledgeInChrist.seeing_the_essence_without_comprehending_it
    soul created sees comprehends unlimited human vision finite adequate
  exact ⟨sight, fun eq => partialKnowledge (eq ▸ divineKnowledge),
    fun converse => partialKnowledge (converse soul sight)⟩

/-- III.17 pr. points ahead to the two births. The very example supplies a
    failure of injectivity when births are counted by their personal subjects. -/
theorem counting_nativities_by_person_alone_identifies_distinct_origins
    {Birth Person : Type} (eternal temporal : Birth) (son : Person) (subject : Birth → Person)
    (fromFather : subject eternal = son) (fromMary : subject temporal = son)
    (two : eternal ≠ temporal) :
    ¬ (∀ x y, subject x = subject y → x = y) := by
  obtain ⟨oneSubject, distinct⟩ := Tertia.two_origins_can_have_one_and_the_same_personal_subject
    Birth Person eternal temporal son subject fromFather fromMary two
  exact fun criterion => distinct (criterion eternal temporal oneSubject)

end Aquinas.IncarnationPrologues
