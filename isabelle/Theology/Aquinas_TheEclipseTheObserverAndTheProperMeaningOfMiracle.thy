theory Aquinas_TheEclipseTheObserverAndTheProperMeaningOfMiracle
  imports Aquinas_TheOrderOfTheHouseAndTheOrderOfTheKingdom
begin

lemma the_creation_of_a_soul_can_lack_a_natural_producer_without_displacing_a_natural_operation:
  fixes soul :: "'work"
    and hasNaturalProducer miracle :: "'work \<Rightarrow> bool"
  assumes "\<not> hasNaturalProducer soul"
    "\<not> miracle soul"
  shows "(\<exists> e. \<not> hasNaturalProducer e \<and> \<not> miracle e) \<and> \<not> (\<forall> e. \<not> hasNaturalProducer e \<longrightarrow> miracle e)"
  using assms by blast

lemma requiring_a_difficult_unusual_effect_beyond_both_nature_and_hope_is_stronger_than_augustines_disjunctive_description_of_appearance:
  fixes caseOne :: "'work"
    and hard unusual aboveHope aboveCapacity :: "'work \<Rightarrow> bool"
  assumes "hard caseOne"
    "aboveCapacity caseOne"
    "\<not> unusual caseOne"
  shows "((hard caseOne \<or> unusual caseOne) \<and> (aboveHope caseOne \<or> aboveCapacity caseOne)) \<and> \<not> (hard caseOne \<and> unusual caseOne \<and> aboveHope caseOne \<and> aboveCapacity caseOne)"
  using assms by blast

lemma frequent_healing_the_natural_recovery_of_health_and_the_hope_of_resurrection_each_test_a_different_requirement:
  fixes healing fever rising :: "'event"
    and exceptional frequent kindNatural hoped :: "'event \<Rightarrow> bool"
  assumes "exceptional healing \<and> exceptional fever \<and> exceptional rising"
    "frequent healing \<and> kindNatural fever \<and> hoped rising"
  shows "\<not> (\<forall> e. exceptional e \<longrightarrow> \<not> frequent e) \<and> \<not> (\<forall> e. exceptional e \<longrightarrow> \<not> kindNatural e) \<and> \<not> (\<forall> e. exceptional e \<longrightarrow> \<not> hoped e)"
  using assms by blast

lemma the_horses_and_the_sick_in_the_leonine_apparatus_select_the_smallness_example_under_different_descriptions:
  fixes patient horse :: "'recipient"
    and ailing equine :: "'recipient \<Rightarrow> bool"
  assumes "ailing patient \<and> \<not> equine patient"
    "equine horse \<and> ailing horse"
  shows "(\<exists> r. ailing r \<and> equine r) \<and> (\<exists> r. ailing r \<and> \<not> equine r) \<and> \<not> (\<forall> r. ailing r \<longleftrightarrow> equine r)"
  using assms by blast

lemma an_unseen_act_of_knowing_appears_to_defeat_wonder_if_only_the_internal_act_itself_may_be_seen:
  fixes knowledge :: "'gift"
    and received directlySeen marvelous :: "'gift \<Rightarrow> bool"
  assumes "received knowledge"
    "\<not> directlySeen knowledge"
    "\<forall> g. marvelous g \<longrightarrow> directlySeen g"
  shows "received knowledge \<and> \<not> marvelous knowledge"
  using assms by blast

lemma the_name_wonder_in_augustines_reply_to_faustus_depends_on_what_is_familiar_to_the_witness:
  fixes witness expert :: "'person"
    and act :: "'event"
    and usualTo wonders :: "'person \<Rightarrow> 'event \<Rightarrow> bool"
  assumes "\<not> usualTo witness act"
    "usualTo expert act"
    "\<forall> p e. \<not> usualTo p e \<longrightarrow> wonders p e"
  shows "wonders witness act \<and> \<not> (\<forall> p. \<not> usualTo p act)"
  using assms by blast

lemma wonder_at_an_eclipse_differs_between_two_observers_and_cannot_prove_that_its_cause_is_hidden_from_all:
  fixes observer astronomer :: "'person"
    and eclipse :: "'event"
    and sees knows wonders :: "'person \<Rightarrow> 'event \<Rightarrow> bool"
  assumes "sees observer eclipse"
    "\<not> knows observer eclipse"
    "knows astronomer eclipse"
    "\<forall> p e. sees p e \<longrightarrow> \<not> knows p e \<longrightarrow> wonders p e"
    "\<forall> p e. knows p e \<longrightarrow> \<not> wonders p e"
  shows "(wonders observer eclipse \<and> \<not> wonders astronomer eclipse) \<and> \<not> (\<forall> e. (\<exists> p. wonders p e) \<longrightarrow> (\<forall> p. \<not> knows p e))"
  using the_same_eclipse_can_be_wonderful_to_one_observer[where observer=observer and astronomer=astronomer and eclipse=eclipse and sees=sees and knowsCause=knows and wonders=wonders, OF assms] assms(3) by blast

lemma ignorance_of_a_secondary_cause_even_by_every_present_witness_does_not_establish_a_cause_hidden_by_its_nature:
  fixes eclipse :: "'event"
    and present :: "'person \<Rightarrow> bool"
    and understands :: "'person \<Rightarrow> 'event \<Rightarrow> bool"
    and withinCreated :: "'event \<Rightarrow> bool"
  assumes "\<forall> p. present p \<longrightarrow> \<not> understands p eclipse"
    "withinCreated eclipse"
  shows "(\<exists> e. (\<forall> p. present p \<longrightarrow> \<not> understands p e) \<and> withinCreated e) \<and> \<not> (\<forall> e. (\<forall> p. present p \<longrightarrow> \<not> understands p e) \<longrightarrow> \<not> withinCreated e)"
  using assms by blast

lemma a_work_which_does_not_belong_to_the_order_of_created_causes_in_the_first_place_cannot_interrupt_that_order:
  fixes creation justification :: "'work"
    and divine belongs displaces :: "'work \<Rightarrow> bool"
  assumes "divine creation \<and> divine justification"
    "\<not> belongs creation \<and> \<not> belongs justification"
    "\<forall> e. displaces e \<longrightarrow> belongs e"
  shows "(divine creation \<and> \<not> displaces creation) \<and> (divine justification \<and> \<not> displaces justification) \<and> \<not> (\<forall> e. divine e \<longrightarrow> displaces e)"
  using assms by blast

lemma frequency_dignity_the_natural_effect_kind_and_graced_expectation_do_not_fix_how_a_particular_work_is_produced:
  fixes healing rising :: "'event"
    and naturalKind naturalMode repeated small graceHope natureHope :: "'event \<Rightarrow> bool"
  assumes "naturalKind healing \<and> \<not> naturalMode healing"
    "repeated healing \<and> small healing"
    "graceHope rising \<and> \<not> natureHope rising"
  shows "(\<exists> e. repeated e \<and> small e \<and> naturalKind e \<and> \<not> naturalMode e) \<and> \<not> (\<forall> e. graceHope e \<longrightarrow> natureHope e)"
  using assms by blast

lemma the_apostles_internal_knowledge_can_be_manifest_through_a_sensible_effect_while_remaining_invisible_in_itself:
  fixes knowledge :: "'gift"
    and speech :: "'effect"
    and seenGift shown :: "'gift \<Rightarrow> bool"
    and heard :: "'effect \<Rightarrow> bool"
    and manifests :: "'effect \<Rightarrow> 'gift \<Rightarrow> bool"
  assumes "\<not> seenGift knowledge"
    "heard speech \<and> manifests speech knowledge"
    "\<forall> e g. heard e \<longrightarrow> manifests e g \<longrightarrow> shown g"
  shows "(shown knowledge \<and> \<not> seenGift knowledge) \<and> \<not> (\<forall> g. shown g \<longrightarrow> seenGift g)"
  using assms by blast

end
