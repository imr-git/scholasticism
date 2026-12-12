theory Substances34
  imports Main
begin

text \<open>What makes a nature the nature of an individual subject, and what makes that subject a person?
  The Incarnation supplies Suárez with a theological test case for separating individuality,
  existence, and personal subsistence.\<close>

text \<open>DM XXXIV.1, paragraphs 3--14.\<close>
theorem created_first_substance_and_person:
  fixes PrimaryCreatedSubstance SingularSubsistent Incommunicable IndividualSubsistingSubject Person
      Intellectual
      :: "'a \<Rightarrow> bool"
    and x :: 'a
  assumes individual_subsistence: "PrimaryCreatedSubstance x \<longleftrightarrow> SingularSubsistent x"
      and subject_cannot_be_shared: "SingularSubsistent x \<longrightarrow> Incommunicable x"
      and complete_subject_criterion: "IndividualSubsistingSubject x \<longleftrightarrow> SingularSubsistent x \<and> Incommunicable x"
      and person_criterion: "Person x \<longleftrightarrow> IndividualSubsistingSubject x \<and> Intellectual x"
  shows "(PrimaryCreatedSubstance x \<longleftrightarrow> IndividualSubsistingSubject x) \<and> (Person x \<longleftrightarrow> PrimaryCreatedSubstance x \<and> Intellectual x)"
  using assms by blast

text \<open>The four hypotheses of the pointwise argument above.\<close>
datatype personhood_clause =
    Individual_Subsistence | Incommunicability | Complete_Subject | Person_Criterion

fun personhood_clause_holds ::
  "personhood_clause \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow>
   ('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> ('a \<Rightarrow> bool) \<Rightarrow> 'a \<Rightarrow> bool"
where
  "personhood_clause_holds Individual_Subsistence P S I U R T x = (P x \<longleftrightarrow> S x)"
| "personhood_clause_holds Incommunicability P S I U R T x = (S x \<longrightarrow> I x)"
| "personhood_clause_holds Complete_Subject P S I U R T x = (U x \<longleftrightarrow> S x \<and> I x)"
| "personhood_clause_holds Person_Criterion P S I U R T x = (R x \<longleftrightarrow> U x \<and> T x)"

text \<open>Each omission has a one-object model in which the remaining three hypotheses hold
  and the conjunction in the conclusion of XXXIV.1 fails.\<close>
theorem personhood_clauses_irredundant:
  fixes omitted :: personhood_clause
  shows "\<exists> P S I U R T :: unit \<Rightarrow> bool.
    (\<forall> c. personhood_clause_holds c P S I U R T () \<longleftrightarrow> c \<noteq> omitted) \<and>
    \<not> ((P () \<longleftrightarrow> U ()) \<and> (R () \<longleftrightarrow> P () \<and> T ()))"
proof -
  let ?P = "\<lambda>_::unit. omitted = Individual_Subsistence \<or> omitted = Incommunicability"
  let ?S = "\<lambda>_::unit. omitted = Incommunicability"
  let ?U = "\<lambda>_::unit. omitted = Complete_Subject"
  let ?R = "\<lambda>_::unit. omitted = Person_Criterion"
  let ?empty = "\<lambda>_::unit. False"
  have retained: "personhood_clause_holds c ?P ?S ?empty ?U ?R ?empty () \<longleftrightarrow> c \<noteq> omitted" for c
    by (cases c; cases omitted; simp)
  have fails: "\<not> ((?P () \<longleftrightarrow> ?U ()) \<and> (?R () \<longleftrightarrow> ?P () \<and> ?empty ()))"
    by (cases omitted; simp)
  show ?thesis
    apply (rule exI[where x="?P"], rule exI[where x="?S"], rule exI[where x="?empty"])
    apply (rule exI[where x="?U"], rule exI[where x="?R"], rule exI[where x="?empty"])
    using retained fails by blast
qed

text \<open>DM XXXIV.2, paragraphs 5, 11--20.\<close>
theorem subsistence_adds_a_positive_determination:
  fixes NatureAt OwnSubsistenceAt ConstitutesSubsistenceOfNature :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and PositiveConstitutingFeature :: "'a \<Rightarrow> bool"
    and n m w :: 'a
  assumes nature_present: "NatureAt n w"
      and own_subsistence_absent: "\<not> OwnSubsistenceAt m w"
      and identity_requires_coexistence: "m = n \<longrightarrow> (NatureAt n w \<longrightarrow> OwnSubsistenceAt m w)"
      and constitutes_subjecthood: "ConstitutesSubsistenceOfNature m n"
      and positive_contribution: "\<forall> x y. ConstitutesSubsistenceOfNature x y \<longrightarrow> PositiveConstitutingFeature x"
  shows "m \<noteq> n \<and> PositiveConstitutingFeature m"
  using assms by (metis)

text \<open>DM XXXIV.3, paragraphs 6--10, 14--22.\<close>
theorem individuality_and_accidents_do_not_supply_personality:
  fixes SpiritualIndividual :: "'a \<Rightarrow> bool"
    and IndividuatedAt PersonallySustainedByAnotherAt HasOwnPersonalSubsistenceAt
      NonessentialFeatureOf PresupposesIndividualSubject ConstitutesIndividualSubject
      :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and n w :: 'a
  assumes spiritual_nature: "SpiritualIndividual n"
      and individual_identity: "IndividuatedAt n w"
      and subsistence_in_another: "PersonallySustainedByAnotherAt n w"
      and assumption_excludes_own_personhood: "\<forall> x v. PersonallySustainedByAnotherAt x v \<longrightarrow> \<not> HasOwnPersonalSubsistenceAt x v"
      and accident_requires_subject: "\<forall> a x. NonessentialFeatureOf a x \<longrightarrow> PresupposesIndividualSubject a x"
      and prior_subject_cannot_be_constituted: "\<forall> a x. PresupposesIndividualSubject a x \<longrightarrow> \<not> ConstitutesIndividualSubject a x"
  shows "(SpiritualIndividual n \<and> IndividuatedAt n w \<and> \<not> HasOwnPersonalSubsistenceAt n w) \<and> (\<forall> a. NonessentialFeatureOf a n \<longrightarrow> \<not> ConstitutesIndividualSubject a n)"
  using assms by blast

text \<open>DM XXXIV.4, paragraphs 23--28, 32--40.\<close>
theorem subsistence_as_a_mode_of_existing:
  fixes PresentIn :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and SubsistsInAnotherSubjectAt :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
    and n m :: 'a
  assumes nature_can_remain: "\<exists> v. PresentIn n v \<and> \<not> PresentIn m v"
      and mode_requires_nature: "\<forall> v. PresentIn m v \<longrightarrow> PresentIn n v"
      and own_subsistence_excludes_external_bearer: "\<forall> v. PresentIn m v \<longrightarrow> (\<not> (\<exists> s. SubsistsInAnotherSubjectAt n s v))"
  shows "m \<noteq> n \<and> (\<forall> v. PresentIn m v \<longrightarrow> PresentIn n v \<and> \<not> (\<exists> s. SubsistsInAnotherSubjectAt n s v))"
  using assms by (metis)

text \<open>DM XXXIV.5, paragraphs 6--9, 22--35, 50, 60--62.\<close>
theorem partial_subsistence_and_incommunicability:
  fixes IntegralPartOfSubsistence IntegralPartOfNature CompletesTheSubsistenceOf :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and CompleteCreatedSubjecthood InheresInAnotherSubject :: "'a \<Rightarrow> bool"
    and s m p :: 'a
  assumes subsistence_follows_physical_parts: "\<forall> x y. IntegralPartOfSubsistence y x \<longrightarrow> (\<exists> n. IntegralPartOfNature n x \<and> CompletesTheSubsistenceOf y n)"
      and spirit_lacks_parts: "\<forall> y. \<not> IntegralPartOfNature y s"
      and material_part: "IntegralPartOfNature p m"
      and partial_subsistence: "\<forall> y. IntegralPartOfNature y m \<longrightarrow> (\<exists> z. IntegralPartOfSubsistence z m)"
      and complete_subject_independent: "\<forall> x. CompleteCreatedSubjecthood x \<longrightarrow> \<not> InheresInAnotherSubject x"
  shows "(\<not> (\<exists> z. IntegralPartOfSubsistence z s)) \<and> (\<exists> z. IntegralPartOfSubsistence z m) \<and> (CompleteCreatedSubjecthood m \<longrightarrow> \<not> InheresInAnotherSubject m)"
  using assms by blast

text \<open>DM XXXIV.5, paragraphs 22--35, 45--50.\<close>
theorem partial_modes_and_the_human_soul:
  fixes HasPartialSubsistence SubsistenceExcludesGivingFormToBody CanSubsistApart :: "'a \<Rightarrow> bool"
    and InformsBody BodilyFormDependsOnMatter :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and s f m b :: 'a
  assumes partial_subsistence: "HasPartialSubsistence s"
      and union_with_body: "InformsBody s b"
      and exclusion_test: "\<forall> x y. SubsistenceExcludesGivingFormToBody x \<longrightarrow> HasPartialSubsistence x \<longrightarrow> \<not> InformsBody x y"
      and bodily_form_depends: "BodilyFormDependsOnMatter f m"
      and dependence_excludes_separate_subsistence: "\<forall> x y. BodilyFormDependsOnMatter x y \<longrightarrow> \<not> CanSubsistApart x"
  shows "(\<not> SubsistenceExcludesGivingFormToBody s) \<and> \<not> CanSubsistApart f"
  using assms by blast

text \<open>DM XXXIV.6, paragraphs 2, 9--10, 20--23, 27--33.\<close>
theorem natural_result_and_divine_suspension:
  fixes CompleteNatureAt HasNoPreventingConditionAt SubsistenceAt CausedByGodAt :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and NaturallyResultsFromAt DependsOnNatureAt :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
    and n m :: 'a
  assumes unimpeded_result: "\<forall> w. CompleteNatureAt n w \<longrightarrow> HasNoPreventingConditionAt n w \<longrightarrow> NaturallyResultsFromAt m n w"
      and result_is_subsistence: "\<forall> w. NaturallyResultsFromAt m n w \<longrightarrow> SubsistenceAt m w"
      and origin_and_dependence: "\<forall> w. SubsistenceAt m w \<longrightarrow> DependsOnNatureAt m n w \<and> CausedByGodAt m w"
  shows "\<forall> w. CompleteNatureAt n w \<longrightarrow> HasNoPreventingConditionAt n w \<longrightarrow> SubsistenceAt m w \<and> DependsOnNatureAt m n w \<and> CausedByGodAt m w"
  using assms by blast

text \<open>DM XXXIV.6, paragraphs 27--33.\<close>
theorem the_two_efficiencies_have_different_principles:
  fixes DirectlyResultsFromNature :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and a b n :: 'a
  assumes subsistence_arises_from_nature: "DirectlyResultsFromNature b n"
      and nature_has_other_source: "\<not> DirectlyResultsFromNature a n"
  shows "a \<noteq> b"
  using assms by (metis)

text \<open>DM XXXIV.6, paragraphs 25--30.\<close>
theorem no_complete_nature_without_any_termination:
  fixes CompleteNatureAt OwnSubsistenceAt :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and SustainedByAt :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
    and n w :: 'a
  assumes complete_nature: "CompleteNatureAt n w"
      and alternatives: "\<forall> x t. CompleteNatureAt x t \<longrightarrow> OwnSubsistenceAt x t \<or> (\<exists> s. SustainedByAt x s t)"
      and no_external_bearer: "\<not> (\<exists> s. SustainedByAt n s w)"
  shows "OwnSubsistenceAt n w"
  using assms by blast

text \<open>DM XXXIV.7, paragraphs 6--14, 17--22.\<close>
theorem the_supposit_acts_through_its_nature:
  fixes ActsThroughNature :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
    and AttributedTo DirectSourceOfActivity :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and HasPowerToProduceEffects :: "'a \<Rightarrow> bool"
    and s n m e :: 'a
  assumes subject_acts_through_nature: "ActsThroughNature s n e"
      and attribution_and_source: "\<forall> x y z. ActsThroughNature x y z \<longrightarrow> AttributedTo z x \<and> DirectSourceOfActivity y z"
      and direct_source_requires_power: "\<forall> x. DirectSourceOfActivity x e \<longrightarrow> HasPowerToProduceEffects x"
      and mode_lacks_power: "\<not> HasPowerToProduceEffects m"
  shows "(AttributedTo e s \<and> DirectSourceOfActivity n e) \<and> \<not> DirectSourceOfActivity m e"
  using assms by blast

text \<open>DM XXXIV.8, paragraphs 3--7, 9--14.\<close>
theorem concrete_and_abstract_in_second_substances:
  fixes AppliesToConcreteIndividual :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and SignifiesAnUnspecifiedIndividual DesignatesOnlyTheNature ClassifiesWholeSubstances :: "'a \<Rightarrow> bool"
    and c a p :: 'a
  assumes concrete_predication: "AppliesToConcreteIndividual c p"
      and concrete_term_includes_subject: "\<forall> t x. AppliesToConcreteIndividual t x \<longrightarrow> SignifiesAnUnspecifiedIndividual t"
      and abstract_term: "DesignatesOnlyTheNature a"
      and abstraction_excludes_subject: "\<forall> t. DesignatesOnlyTheNature t \<longrightarrow> \<not> SignifiesAnUnspecifiedIndividual t"
      and classification_of_concrete_term: "\<forall> t x. AppliesToConcreteIndividual t x \<longrightarrow> ClassifiesWholeSubstances t"
  shows "c \<noteq> a \<and> ClassifiesWholeSubstances c"
  using assms by (metis)

end
