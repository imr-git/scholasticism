theory Aquinas_AngelicNature
  imports Aquinas_Evil
begin

lemma intellectual_likeness_requires_an_incorporeal_power:
  fixes creature intellectual whollyCorporeal :: "'e \<Rightarrow> bool"
    and receivesUniversal :: "'e \<Rightarrow> bool"
  assumes "(\<exists> x. creature x \<and> intellectual x)"
      "(\<forall> x. intellectual x \<longrightarrow> receivesUniversal x)"
      "(\<forall> x. whollyCorporeal x \<longrightarrow> \<not> receivesUniversal x)"
  shows "(\<exists> x. creature x \<and> intellectual x \<and> \<not> whollyCorporeal x)"
  using assms by blast

lemma an_intellectual_substance_cannot_be_materially_composite:
  fixes angel :: "'e"
    and immaterialOperation materialSubstance materialOperation :: "'e \<Rightarrow> bool"
  assumes "immaterialOperation angel"
      "(\<forall> x. materialSubstance x \<longrightarrow> materialOperation x)"
      "(\<forall> x. immaterialOperation x \<longrightarrow> \<not> materialOperation x)"
  shows "\<not> materialSubstance angel"
  using assms by blast

lemma abundance_of_the_immaterial_order:
  fixes intellectual bodily :: "'e"
    and morePerfect abundantInKind outnumbers :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "morePerfect intellectual bodily"
      "(\<forall> a b. morePerfect a b \<longrightarrow> abundantInKind a b)"
      "abundantInKind intellectual bodily \<longrightarrow> outnumbers intellectual bodily"
  shows "outnumbers intellectual bodily"
  using assms by blast

lemma distinct_angels_differ_in_species:
  fixes speciesOf :: "'e \<Rightarrow> 'f"
    and angel materiallyIndividuated :: "'e \<Rightarrow> bool"
  assumes "(\<forall> a b. a \<noteq> b \<longrightarrow> speciesOf a = speciesOf b \<longrightarrow> materiallyIndividuated a)"
      "(\<forall> a. angel a \<longrightarrow> \<not> materiallyIndividuated a)"
  shows "(\<forall> a b. angel a \<longrightarrow> a \<noteq> b \<longrightarrow> speciesOf a \<noteq> speciesOf b)"
  using assms by blast

lemma a_subsisting_form_is_naturally_incorruptible:
  fixes angel corruptible losesForm material :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. corruptible x \<longrightarrow> losesForm x)"
      "(\<forall> x. losesForm x \<longrightarrow> material x)"
      "(\<forall> x. angel x \<longrightarrow> \<not> material x)"
  shows "(\<forall> x. angel x \<longrightarrow> \<not> corruptible x)"
  using assms by blast

lemma perfect_intellectual_substance_requires_no_natural_organ:
  fixes perfect subsistsEmbodied receivesFromSenses :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. subsistsEmbodied x \<longrightarrow> receivesFromSenses x)"
      "(\<forall> x. perfect x \<longrightarrow> \<not> receivesFromSenses x)"
      "(\<exists> x. perfect x)"
  shows "(\<exists> x. perfect x \<and> \<not> subsistsEmbodied x)"
  using assms by blast

lemma a_public_angelic_apparition_requires_an_assumed_body:
  fixes visitor :: "'e"
    and appearance :: "'f"
    and publicVision bodilyMedium :: "'f \<Rightarrow> bool"
    and naturallyBodied assumesFor :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "publicVision appearance"
      "(\<forall> a. publicVision a \<longrightarrow> bodilyMedium a)"
      "(\<forall> a. bodilyMedium a \<longrightarrow> naturallyBodied visitor a \<or> assumesFor visitor a)"
      "(\<forall> a. \<not> naturallyBodied visitor a)"
  shows "assumesFor visitor appearance"
  using assms by blast

lemma bodily_motion_without_a_vital_operation:
  fixes assumedBody :: "'e"
    and outwardSound alive vitalSpeech :: "'e \<Rightarrow> bool"
  assumes "outwardSound assumedBody"
      "\<not> alive assumedBody"
      "(\<forall> x. vitalSpeech x \<longrightarrow> alive x)"
  shows "outwardSound assumedBody \<and> \<not> vitalSpeech assumedBody"
  using assms by blast

lemma presence_by_power_without_dimensional_contact:
  fixes angel :: "'e"
    and place :: "'f"
    and applies presentAt commensurate :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and hasMagnitude :: "'e \<Rightarrow> bool"
  assumes "applies angel place"
      "(\<forall> a l. applies a l \<longrightarrow> presentAt a l)"
      "(\<forall> a l. commensurate a l \<longrightarrow> hasMagnitude a)"
      "\<not> hasMagnitude angel"
  shows "presentAt angel place \<and> \<not> commensurate angel place"
  using assms by blast

lemma one_immediate_field_of_angelic_action:
  fixes angel :: "'e"
    and location immediate :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and fieldOf :: "'e \<Rightarrow> 'f"
  assumes "(\<forall> a p. location a p \<longrightarrow> immediate a p)"
      "(\<forall> a p. immediate a p \<longrightarrow> p = fieldOf a)"
  shows "(\<forall> p q. location angel p \<longrightarrow> location angel q \<longrightarrow> p = q)"
  using assms by metis

lemma uniqueness_of_a_complete_immediate_cause:
  fixes sharesPlace completeCause :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and effectAt :: "'f \<Rightarrow> 'f"
  assumes "(\<forall> a p. sharesPlace a p \<longrightarrow> completeCause a (effectAt p))"
      "(\<forall> a b x. completeCause a x \<longrightarrow> completeCause b x \<longrightarrow> a = b)"
  shows "(\<forall> a b p. sharesPlace a p \<longrightarrow> sharesPlace b p \<longrightarrow> a = b)"
  using assms by blast

lemma successive_applications_yield_local_motion:
  fixes angel :: "'e"
    and early late :: "'t"
    and region :: "'t \<Rightarrow> 'f"
    and applies :: "'e \<Rightarrow> 't \<Rightarrow> 'f"
    and moves :: "'e \<Rightarrow> 't \<Rightarrow> 't \<Rightarrow> bool"
  assumes "applies angel early = region early"
      "applies angel late = region late"
      "region early \<noteq> region late"
      "(\<forall> a u v. applies a u \<noteq> applies a v \<longrightarrow> moves a u v)"
  shows "moves angel early late"
  using assms by metis

lemma a_discontinuous_change_can_omit_an_intermediate_place:
  fixes start middle finish :: "'f"
    and atStep :: "bool \<Rightarrow> 'f"
  assumes "atStep False = start"
      "atStep True = finish"
      "middle \<noteq> start \<and> middle \<noteq> finish"
  shows "((\<exists> i. atStep i = start)) \<and> ((\<exists> j. atStep j = finish)) \<and> \<not> (\<exists> k. atStep k = middle)"
  using assms by (metis bool.exhaust)

lemma two_diverse_places_require_distinct_instants:
  fixes old new :: "'f"
    and last first :: "'t"
    and position :: "'t \<Rightarrow> 'f"
  assumes "position last = old"
      "position first = new"
      "old \<noteq> new"
  shows "last \<noteq> first"
  using assms by metis

end
