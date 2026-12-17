theory Integrated_Intellect
  imports Integrated_Constitution Substances30 Substances34 Substances35 Substances38 Substances39
begin

datatype divine_consideration = As_Possible | By_Vision

text \<open>XXX.15. These two respects qualify the objects of one divine knowledge.
  The stages belong to the history of creatures.\<close>
locale intellectual_order =
  fixes W :: "'a suarez_world" and now :: 't and present :: "'t \<Rightarrow> 'a \<Rightarrow> bool"
    and within_power :: "'a \<Rightarrow> bool" and knows :: "divine_consideration \<Rightarrow> 'a \<Rightarrow> bool"
    and intellectual own_subsistence communicated_as_nature :: "'a \<Rightarrow> bool"
  assumes current: "present now x \<longleftrightarrow> exists_here W x"
    and power_scope: "w_producible W x \<Longrightarrow> within_power x"
    and simple_intelligence: "within_power x \<Longrightarrow> knows As_Possible x"
    and vision_range: "knows By_Vision x \<longleftrightarrow> (\<exists>t. present t x)"
    and subsistence_unshared: "own_subsistence x \<Longrightarrow> \<not> communicated_as_nature x"
begin

definition first_created where
  "first_created x \<longleftrightarrow> exists_here W x \<and> w_substance W x \<and> x \<noteq> w_god W \<and> own_subsistence x"
definition created_person where
  "created_person x \<longleftrightarrow> (first_created x \<and> \<not> communicated_as_nature x) \<and> intellectual x"

text \<open>XXXIV.1. The first created substance subsists in its own right. A created
  person is an intellectual supposit. Current actuality supplies a stage at which
  that individual occurs.\<close>
lemma actual_created_intellectual_person:
  assumes a: "first_created a" and i: "intellectual a"
  shows "created_person a \<and> exists_here W a \<and> knows By_Vision a"
proof -
  have person: "(first_created a \<longleftrightarrow> (first_created a \<and> \<not> communicated_as_nature a)) \<and>
    (created_person a \<longleftrightarrow> first_created a \<and> intellectual a)"
    by (rule created_first_substance_and_person[where SingularSubsistent=first_created
        and Incommunicable="\<lambda>x. \<not> communicated_as_nature x"])
      (use subsistence_unshared in \<open>auto simp: created_person_def first_created_def\<close>)+
  then show ?thesis using a i current[of a] vision_range[of a] unfolding first_created_def by blast
qed

lemma possible_and_realized_objects:
  assumes can: "w_producible W p"
  shows "knows As_Possible p \<and>
   ((\<not> (\<exists>t. present t p)) \<longrightarrow> \<not> knows By_Vision p \<and> \<not> exists_here W p \<and> \<not> created_person p) \<and>
   (\<forall>t. present t p \<longrightarrow> knows By_Vision p)"
proof -
  have both: "(\<forall>x. w_producible W x \<longrightarrow> knows As_Possible x) \<and>
    (\<forall>x. (\<exists>t. present t x) \<longrightarrow> knows By_Vision x)"
    by (rule one_knowledge_of_possibles_and_actuals[where WithinPower="\<lambda>_ x. within_power x"
      and KnownAsPossible="\<lambda>_ x. knows As_Possible x" and KnownByVision="\<lambda>_ x. knows By_Vision x"
      and PresentToEternity="\<lambda>x. \<exists>t. present t x" and g="w_god W"])
      (use power_scope simple_intelligence vision_range in blast)+
  from both can current[of p] vision_range[of p] show ?thesis
    unfolding created_person_def first_created_def by blast
qed

end

locale intellectual_reception =
  fixes receives represents exact_image :: "'a \<Rightarrow> 'a \<Rightarrow> bool" and sensible :: "'a \<Rightarrow> bool"
    and presents_inherence :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
begin
definition apprehends where "apprehends i x \<longleftrightarrow> (\<exists>k. receives i k \<and> represents k x)"
definition common where "common i x \<longleftrightarrow> (\<exists>k y. receives i k \<and> represents k x \<and> represents k y \<and> y \<noteq> x)"
definition grasps_quiddity_through_senses where
  "grasps_quiddity_through_senses i x \<longleftrightarrow> (\<exists>k. receives i k \<and> sensible k \<and> exact_image k x)"
definition as_accident_of where
  "as_accident_of i a s \<longleftrightarrow> (\<exists>k. receives i k \<and> presents_inherence k a s \<and> represents k a \<and> represents k s)"

text \<open>XXXV.2. A common concept can reach a spirit without displaying its
  specific nature through an adequate sensible likeness.\<close>
theorem common_knowledge_of_spirit:
  assumes g: "common i a" and u: "\<And>k. sensible k \<Longrightarrow> \<not> exact_image k a"
  shows "\<not> grasps_quiddity_through_senses i a \<and> apprehends i a"
  by (rule knowledge_in_the_embodied_state[where AdequateLikenessOf=exact_image
      and UnderCommonConcept=common and SensibleRepresentation=sensible])
    (use g u in \<open>auto simp: common_def grasps_quiddity_through_senses_def apprehends_def\<close>)+

text \<open>XXXVIII.2. A quality can be perceived before one grasps its bearer.
  Representing this very inherence requires presenting that bearer.\<close>
theorem first_perception_of_an_accident:
  assumes r: "is_borne_by W a s" and p: "\<exists>k. receives i k \<and> sensible k \<and> represents k a"
    and prior: "\<not> apprehends i s"
  shows "is_borne_by W a s \<and> apprehends i a \<and> \<not> as_accident_of i a s"
proof -
  have "apprehends i a \<and> \<not> as_accident_of i a s"
    by (rule orders_of_knowing_substance_and_accident[where
      FullyKnowsAsAccidentAt="\<lambda>j b v. as_accident_of j b s" and UnderstandsSubstrateAt="\<lambda>j b v. apprehends j b"
      and PerceivesConcreteFeatureAt="\<lambda>j b v. \<exists>k. receives j k \<and> sensible k \<and> represents k b"
      and ApprehendsAt="\<lambda>j b v. apprehends j b" and i=i and a=a and s=s and t=i])
      (use p prior in \<open>auto simp: as_accident_of_def apprehends_def\<close>)+
  with r show ?thesis by blast
qed
end

datatype accident_genus = G_Quantity | G_Quality

text \<open>XXXIX.1, paragraph 19. Being bodily does not determine the genus of an
  accident. The two genus names have a different type from their instances.\<close>
theorem bodily_character_does_not_determine_genus:
  fixes genus :: "'a \<Rightarrow> accident_genus option"
  assumes q: "genus q = Some G_Quantity" and k: "genus k = Some G_Quality"
    and qm: "\<not> w_immaterial W q" and km: "\<not> w_immaterial W k"
  shows "\<not> (\<forall>x y i j. \<not> w_immaterial W x \<longrightarrow> \<not> w_immaterial W y \<longrightarrow> genus x = Some i \<longrightarrow> genus y = Some j \<longrightarrow> i=j)"
proof -
  let ?tag = "\<lambda>g. case g of G_Quantity \<Rightarrow> q | G_Quality \<Rightarrow> k"
  let ?has = "\<lambda>x t. \<exists>g. genus x = Some g \<and> t = ?tag g"
  let ?mat = "\<lambda>x y. \<not> w_immaterial W x \<and> \<not> w_immaterial W y"
  have distinct: "q \<noteq> k" using q k by auto
  have nq: "?has q q" using q by auto
  have nk: "?has k k" using k by auto
  have different: "\<not> (\<forall>x y i j. ?mat x y \<longrightarrow> ?has x i \<longrightarrow> ?has y j \<longrightarrow> i=j)"
    by (rule categorical_immediacy_with_crosscutting_divisions[where InHighestGenus="?has" and OnSameSideOfDivision="?mat" and a=q and b=k and k=q and l=k,
      OF nq nk distinct]) (use qm km in blast)
  then show ?thesis by metis
qed

datatype mind_topic = Body_Topic body_topic | Spirit | Possible_Spirit | Later_Spirit | Observer | Common_Mark | Sense_Image

fun lift_mind_pred where
  "lift_mind_pred P Q (Body_Topic t) = P t"
| "lift_mind_pred P Q x = Q x"

fun lift_mind_rel where
  "lift_mind_rel R (Body_Topic x) (Body_Topic y) = R x y"
| "lift_mind_rel R x y = False"

definition mind_made where "mind_made x y \<longleftrightarrow> lift_mind_rel (produces natural_world) x y \<or>
  (x = Body_Topic (Old_Topic First) \<and> (y = Spirit \<or> y = Observer \<or> y = Common_Mark \<or> y = Sense_Image))"

definition mind_world :: "mind_topic suarez_world" where
  "mind_world = \<lparr>
    w_actual = lift_mind_pred (exists_here natural_world) (\<lambda>x. x \<noteq> Possible_Spirit \<and> x \<noteq> Later_Spirit),
    w_real = lift_mind_pred (can_exist natural_world) (\<lambda>_. True),
    w_substance = lift_mind_pred (w_substance natural_world) (\<lambda>x. x\<noteq>Common_Mark \<and> x\<noteq>Sense_Image),
    w_immaterial = lift_mind_pred (w_immaterial natural_world) (\<lambda>x. x\<noteq>Observer \<and> x\<noteq>Sense_Image),
    w_categorized = lift_mind_pred (w_categorized natural_world) (\<lambda>_. True),
    w_reason = lift_mind_pred (is_thought_construct natural_world) (\<lambda>_. False),
    w_aggregate = lift_mind_pred (w_aggregate natural_world) (\<lambda>_. False),
    w_direct = lift_mind_pred (in_scope natural_world) (\<lambda>_. True),
    w_producible = lift_mind_pred (w_producible natural_world) (\<lambda>_. True),
    w_intelligible = lift_mind_pred (conceived_as_possible natural_world) (\<lambda>_. True),
    w_god = Body_Topic (Old_Topic First),
    w_material = (\<lambda>x y. lift_mind_rel (materially_supports natural_world) x y \<or> (x=Observer \<and> (y=Common_Mark \<or> y=Sense_Image))),
    w_formal = lift_mind_rel (gives_form_to natural_world), w_efficient = mind_made,
    w_final = lift_mind_rel (is_end_for natural_world),
    w_inheres = (\<lambda>x y. lift_mind_rel (is_borne_by natural_world) x y \<or> ((x=Common_Mark \<or> x=Sense_Image) \<and> y=Observer)),
    w_depends = (\<lambda>y x. lift_mind_rel (depends_on natural_world) y x \<or> mind_made x y \<or>
      ((y=Common_Mark \<or> y=Sense_Image) \<and> x=Observer)) \<rparr>"

definition mind_occurs where "mind_occurs t x \<longleftrightarrow> exists_here mind_world x \<or> (t \<and> x=Later_Spirit)"
definition spirits_or_human where
  "spirits_or_human x \<longleftrightarrow> x=Spirit \<or> x=Possible_Spirit \<or> x=Later_Spirit \<or> x=Observer"
fun mind_knows where
  "mind_knows As_Possible x = w_producible mind_world x"
| "mind_knows By_Vision x = (\<exists>t. mind_occurs t x)"

interpretation mind_order: intellectual_order mind_world False mind_occurs "w_producible mind_world"
  mind_knows spirits_or_human "\<lambda>x. spirits_or_human x \<and> exists_here mind_world x"
  "\<lambda>x. x=Body_Topic Fruit_Form"
  by unfold_locales (auto simp: mind_occurs_def spirits_or_human_def)

definition receives_mark where "receives_mark i k \<longleftrightarrow> i=Observer \<and> (k=Common_Mark \<or> k=Sense_Image)"
definition mark_represents where "mark_represents k x \<longleftrightarrow>
  (k=Common_Mark \<and> spirits_or_human x) \<or> (k=Sense_Image \<and> x=Body_Topic Warmth)"
interpretation mental_reception: intellectual_reception receives_mark mark_represents
  "\<lambda>k x. k=Sense_Image \<and> x=Body_Topic Warmth" "\<lambda>k. k=Sense_Image" "\<lambda>_ _ _. False" .

fun physical_genus where
  "physical_genus (Body_Topic (Old_Topic Size)) = Some G_Quantity"
| "physical_genus (Body_Topic Warmth) = Some G_Quality"
| "physical_genus _ = None"

text \<open>A current created intellectual substance, a merely possible spirit, and
  a spirit occurring later exemplify the distinct conditions. The human observer
  knows the first under the characteristic shared with the observer.\<close>
theorem spirits_distinguished_in_one_world:
  "mind_order.created_person Spirit \<and> w_substance mind_world Spirit \<and> w_immaterial mind_world Spirit \<and>
   produces mind_world (w_god mind_world) Spirit \<and> merely_possible mind_world Possible_Spirit \<and>
   mind_knows As_Possible Possible_Spirit \<and> \<not> mind_knows By_Vision Possible_Spirit \<and>
   \<not> mind_order.created_person Possible_Spirit \<and> merely_possible mind_world Later_Spirit \<and>
   mind_knows By_Vision Later_Spirit \<and> mental_reception.apprehends Observer Spirit \<and>
   \<not> mental_reception.grasps_quiddity_through_senses Observer Spirit"
proof -
  have first: "mind_order.first_created Spirit" and intel: "spirits_or_human Spirit"
    unfolding mind_order.first_created_def by (simp_all add: mind_world_def spirits_or_human_def)
  have power: "w_producible mind_world Possible_Spirit" "w_producible mind_world Later_Spirit"
    by (simp_all add: mind_world_def)
  have absent: "\<not> (\<exists>t. mind_occurs t Possible_Spirit)" and future: "mind_occurs True Later_Spirit"
    by (simp_all add: mind_occurs_def mind_world_def)
  have common: "mental_reception.common Observer Spirit"
    unfolding mental_reception.common_def
    by (intro exI[of _ Common_Mark] exI[of _ Observer]) (simp add: receives_mark_def mark_represents_def spirits_or_human_def)
  have know: "\<not> mental_reception.grasps_quiddity_through_senses Observer Spirit \<and> mental_reception.apprehends Observer Spirit"
    by (rule mental_reception.common_knowledge_of_spirit[OF common]) simp
  have basic: "w_substance mind_world Spirit \<and> w_immaterial mind_world Spirit \<and>
    produces mind_world (w_god mind_world) Spirit \<and> merely_possible mind_world Possible_Spirit \<and>
    merely_possible mind_world Later_Spirit" by (simp add: mind_world_def mind_made_def world_potential_def)
  from mind_order.actual_created_intellectual_person[OF first intel] mind_order.possible_and_realized_objects[OF power(1)]
    mind_order.possible_and_realized_objects[OF power(2)] absent future know basic show ?thesis by blast
qed

theorem embodied_observer_and_bodily_accidents:
  "(mental_reception.apprehends Observer (Body_Topic Warmth) \<and> \<not> mental_reception.as_accident_of Observer
     (Body_Topic Warmth) (Body_Topic (Old_Topic Fruit))) \<and>
   \<not> (\<forall>x y i j. \<not> w_immaterial mind_world x \<longrightarrow> \<not> w_immaterial mind_world y \<longrightarrow>
      physical_genus x=Some i \<longrightarrow> physical_genus y=Some j \<longrightarrow> i=j)"
proof -
  have r: "is_borne_by mind_world (Body_Topic Warmth) (Body_Topic (Old_Topic Fruit))"
    by (simp add: mind_world_def natural_world_def)
  have p: "\<exists>k. receives_mark Observer k \<and> k=Sense_Image \<and> mark_represents k (Body_Topic Warmth)"
    by (simp add: receives_mark_def mark_represents_def)
  have n: "\<not> mental_reception.apprehends Observer (Body_Topic (Old_Topic Fruit))"
    by (auto simp: mental_reception.apprehends_def receives_mark_def mark_represents_def spirits_or_human_def)
  have other: "\<not> (\<forall>x y i j. \<not> w_immaterial mind_world x \<longrightarrow> \<not> w_immaterial mind_world y \<longrightarrow>
      physical_genus x=Some i \<longrightarrow> physical_genus y=Some j \<longrightarrow> i=j)"
    by (rule bodily_character_does_not_determine_genus[where q="Body_Topic (Old_Topic Size)" and k="Body_Topic Warmth"])
      (simp_all add: mind_world_def natural_world_def sample_world_def)
  from mental_reception.first_perception_of_an_accident[OF r p n] other show ?thesis by blast
qed

end
