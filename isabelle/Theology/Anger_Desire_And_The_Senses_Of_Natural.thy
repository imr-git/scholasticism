theory Anger_Desire_And_The_Senses_Of_Natural
  imports What_Anger_Hears_From_Reason The_Food_Desired_And_The_Reason_For_Desiring_It Enduring_Purpose_And_The_Distribution_Of_Duties_Disputed
begin

datatype ground_of_naturality = NaturalObject | AnimalLife | RationalSpecies | SusceptibleIndividual
datatype compared_movement = ComparedAnger | ComparedDesire

fun naturally_preferred :: "ground_of_naturality \<Rightarrow> compared_movement" where
  "naturally_preferred NaturalObject = ComparedDesire" |
  "naturally_preferred AnimalLife = ComparedDesire" |
  "naturally_preferred RationalSpecies = ComparedAnger" |
  "naturally_preferred SusceptibleIndividual = ComparedAnger"

definition natural_priority where
  "natural_priority g x y = (naturally_preferred g = x \<and> x \<noteq> y)"

lemma the_object_and_the_three_aspects_of_the_subject_give_two_different_orderings:
  shows "(natural_priority NaturalObject ComparedDesire ComparedAnger \<and> natural_priority AnimalLife ComparedDesire ComparedAnger) \<and>
    (natural_priority RationalSpecies ComparedAnger ComparedDesire \<and> natural_priority SusceptibleIndividual ComparedAnger ComparedDesire) \<and>
    AnimalLife \<noteq> RationalSpecies \<and> \<not> (\<exists>p. \<forall>g. naturally_preferred g = p)"
proof -
  have first: "natural_priority AnimalLife ComparedDesire ComparedAnger" by (simp add: natural_priority_def)
  have second: "natural_priority RationalSpecies ComparedAnger ComparedDesire" by (simp add: natural_priority_def)
  have asymmetry: "\<forall>g x y. natural_priority g x y \<longrightarrow> \<not> natural_priority g y x" unfolding natural_priority_def by blast
  have different: "AnimalLife \<noteq> RationalSpecies" using naturality_depends_on_the_comparison[OF first second asymmetry] .
  have variable: "\<not> (\<exists>p. \<forall>g. naturally_preferred g = p)"
  proof
    assume "\<exists>p. \<forall>g. naturally_preferred g = p"
    then obtain p where eq: "\<And>g. naturally_preferred g = p" by blast
    show False using eq[of NaturalObject] eq[of RationalSpecies] by simp
  qed
  show ?thesis using first second different variable unfolding natural_priority_def by simp
qed

lemma the_need_to_eat_does_not_make_every_preferred_preparation_a_common_requirement:
  assumes common: "\<And>p. required p food" and appeal: "envisages one prepared" and extra: "\<not> required one prepared"
    and move: "\<forall>p g. envisages p g \<longrightarrow> desires p g" and indifferent: "\<not> desires other prepared"
  shows "(required one food \<and> required other food) \<and> food \<noteq> prepared \<and> one \<noteq> other \<and> \<not> (\<forall>p g. desires p g \<longrightarrow> required p g)"
proof -
  have reading: "(\<exists>g. desires one g \<and> \<not> required one g) \<and> food \<noteq> prepared \<and> one \<noteq> other \<and> required other food"
    using a_common_need_can_be_shared_while_a_deliberated_preference_is_personal[where required=required and food=food and extra=prepared and envisages=envisages and desires=desires and one=one and other=other, OF common appeal extra move indifferent] .
  show ?thesis using reading common[of one] by blast
qed

lemma a_response_can_proceed_through_judgment_and_from_a_power_natural_to_human_beings:
  assumes passion: "angry p" and redress: "\<forall>x. angry x \<longrightarrow> seeks x" and compare: "\<forall>x. seeks x \<longrightarrow> compares x"
    and intellect: "\<forall>x. compares x \<longrightarrow> reasons x" and human: "\<And>x. reasons x \<Longrightarrow> fromHumanPower x"
    and deliberative: "\<And>x. compares x \<Longrightarrow> \<not> automatic x"
  shows "(reasons p \<and> fromHumanPower p \<and> \<not> automatic p) \<and> \<not> (\<forall>x. fromHumanPower x \<longrightarrow> automatic x)"
proof -
  have act: "reasons p" using anger_presupposes_a_comparison[OF passion redress compare intellect] .
  have non: "\<not> automatic p" using deliberative[of p] compare[rule_format, OF redress[rule_format, OF passion]] by blast
  show ?thesis using act human[OF act] non by blast
qed

lemma hearing_a_wrong_can_be_common_to_an_anger_that_abates_and_one_that_continues:
  assumes a: "reports first \<and> enjoined first \<and> heeds first" and b: "reports second \<and> enjoined second \<and> \<not> heeds second"
    and stirs: "\<And>e. reports e \<Longrightarrow> aroused e" and moderates: "\<And>e. enjoined e \<Longrightarrow> (calmed e \<longleftrightarrow> heeds e)"
  shows "(aroused first \<and> calmed first) \<and> (aroused second \<and> \<not> calmed second) \<and>
    first \<noteq> second \<and> \<not> (\<forall>e. enjoined e \<longrightarrow> \<not> heeds e \<longrightarrow> calmed e)"
  using a b stirs[of first] stirs[of second] moderates[of first] moderates[of second] by auto

lemma an_inclination_to_gentleness_and_an_inclination_to_respond_can_belong_to_the_same_person:
  shows "\<exists>suffered inclinedToRespond inclinedToCalm :: bool \<Rightarrow> bool.
    (\<forall>t. suffered t \<longleftrightarrow> inclinedToRespond t) \<and> (\<forall>t. \<not> suffered t \<longleftrightarrow> inclinedToCalm t) \<and>
    (inclinedToCalm False \<and> inclinedToRespond True) \<and> \<not> (\<forall>t. inclinedToCalm t) \<and> \<not> (\<forall>t. inclinedToRespond t)"
  by (rule exI[of _ "\<lambda>t::bool. t"], rule exI[of _ "\<lambda>t::bool. t"], rule exI[of _ "\<lambda>t::bool. \<not>t"], simp add: all_bool_eq ex_bool_eq)

lemma a_constitutional_resemblance_need_not_reproduce_a_particular_outburst:
  shows "\<exists>disposed erupts :: bool \<Rightarrow> bool. (\<forall>relative. disposed relative) \<and>
    (disposed True \<and> erupts True) \<and> (disposed False \<and> \<not> erupts False) \<and> \<not> (\<forall>relative. disposed relative \<longrightarrow> erupts relative)"
  by (rule exI[of _ "\<lambda>p::bool. True"], rule exI[of _ "\<lambda>p::bool. p"], simp add: all_bool_eq ex_bool_eq)

lemma nourishment_of_each_person_and_preservation_of_the_species_have_different_scopes:
  shows "\<exists>needsFood servesGeneration servesContemplation :: bool \<Rightarrow> bool.
    (\<forall>p. needsFood p) \<and> (\<exists>p. servesGeneration p) \<and>
    (\<exists>p. needsFood p \<and> servesContemplation p \<and> \<not> servesGeneration p) \<and> \<not> (\<forall>p. needsFood p \<longrightarrow> servesGeneration p)"
proof -
  have covered: "\<forall>d::bool. \<exists>p::bool. p = d"
    using a_community_can_cover_each_of_two_duties_even_when_no_individual_performs_both by (rule conjunct1)
  obtain other where vocation: "other = False" using covered[rule_format, of False] by blast
  have separate: "other \<noteq> True" using vocation by simp
  have generation: "\<exists>p. p = True" using covered[rule_format, of True] .
  show ?thesis
    apply (rule exI[of _ "\<lambda>_::bool. True"])
    apply (rule exI[of _ "\<lambda>p::bool. p = True"])
    apply (rule exI[of _ "\<lambda>p::bool. p = False"])
    using generation vocation separate by blast
qed


end
