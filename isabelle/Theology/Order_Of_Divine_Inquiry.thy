theory Order_Of_Divine_Inquiry
  imports Aquinas_PersonalNames Aquinas_Prologues
begin

lemma the_unreceived_act_that_conserves_every_existing_thing_is_unbounded_and_present:
  fixes receives :: "'e \<Rightarrow> 'e \<Rightarrow> bool" and limited :: "'e \<Rightarrow> bool" and being :: "'e \<Rightarrow> 't \<Rightarrow> bool"
    and sustains present_to :: "'e \<Rightarrow> 'e \<Rightarrow> 't \<Rightarrow> bool"
  assumes limit: "\<forall>x. limited x \<longrightarrow> (\<exists>r. receives r x)" and own: "\<forall>r. \<not> receives r g"
    and conserves: "\<forall>x t. being x t \<longrightarrow> sustains g x t"
    and contact: "\<forall>a x t. sustains a x t \<longrightarrow> present_to a x t"
  shows "\<not> limited g \<and> (\<forall>x t. being x t \<longrightarrow> present_to g x t)"
proof -
  have unlimited: "\<not> limited g" by (rule subsisting_act_is_unbounded[where receives=receives and god=g and limited=limited, OF limit own])
  have "\<forall>x t. being x t \<longrightarrow> sustains g x t \<and> present_to g x t"
    by (rule immediate_conservation_entails_presence[where being=being and sustains=sustains and presentTo=present_to and god=g, OF conserves contact])
  with unlimited show ?thesis by blast
qed

lemma extension_past_each_bound_can_still_omit_a_place:
  "\<exists>occupied :: nat \<Rightarrow> bool. (\<forall>n. \<exists>p. n < p \<and> occupied p) \<and> \<not> (\<forall>p. occupied p)"
proof (rule exI[of _ "\<lambda>p. 0 < p"], intro conjI)
  show "\<forall>n :: nat. \<exists>p. n < p \<and> 0 < p" proof
    fix n :: nat
    show "\<exists>p. n < p \<and> 0 < p" by (rule exI[of _ "Suc n"]) simp
  qed
  show "\<not> (\<forall>p :: nat. 0 < p)" by simp
qed

lemma enduring_pure_actuality_has_neither_boundary_nor_successive_phases:
  fixes changes unrealized :: "'f \<Rightarrow> bool" and lives immutable begins ends successive :: "'e \<Rightarrow> bool"
  assumes transition: "\<forall>f. changes f \<longrightarrow> unrealized f" and pure: "\<forall>f. \<not> unrealized f"
    and fixed: "\<not> (\<exists>f. changes f) \<Longrightarrow> immutable g" and life: "lives g"
    and begin_change: "\<forall>x. begins x \<longrightarrow> \<not> immutable x" and end_change: "\<forall>x. ends x \<longrightarrow> \<not> immutable x"
    and sequence: "\<forall>x. lives x \<longrightarrow> successive x \<longrightarrow> \<not> immutable x"
  shows "lives g \<and> (\<not> begins g \<and> \<not> ends g) \<and> \<not> successive g"
proof -
  have stable: "immutable g"
    by (rule fixed, rule pure_act_excludes_every_change[where changes=changes and unrealized=unrealized, OF transition pure])
  have "\<forall>x. lives x \<longrightarrow> immutable x \<longrightarrow> (\<not> begins x \<and> \<not> ends x) \<and> \<not> successive x"
    by (rule eternity_without_boundary_or_succession[where enduring=lives and immutable=immutable and begins=begins and ends=ends and successive=successive, OF begin_change end_change sequence])
  with stable life show ?thesis by blast
qed

lemma knowledge_from_an_effect_can_ground_a_name_reaching_beyond_comprehension:
  fixes sign :: "'n \<Rightarrow> 'c" and concept_from refers comprehends :: "'c \<Rightarrow> 'e \<Rightarrow> bool"
  assumes ours: "ours n" and known: "known_effect x" and formed: "concept_from (sign n) x"
    and ascent: "\<And>c e. known_effect e \<Longrightarrow> concept_from c e \<Longrightarrow> refers c g"
    and limit: "\<forall>m. ours m \<longrightarrow> \<not> comprehends (sign m) g"
  shows "\<exists>m. ours m \<and> refers (sign m) g \<and> \<not> comprehends (sign m) g"
proof -
  have concept: "\<exists>m. ours m \<and> refers (sign m) g" using ours known formed ascent by blast
  show ?thesis by (rule a_name_reaches_its_object_through_a_concept[where ourName=ours and refers=refers and comprehends=comprehends and god=g and sign=sign, OF concept limit])
qed

lemma an_unexecuted_intelligible_account_can_be_known_without_an_external_effect:
  fixes made_at :: "'e \<Rightarrow> 't \<Rightarrow> bool" and intelligible account exemplar :: "'e \<Rightarrow> bool"
  assumes production: "\<forall>y. exemplar y \<longrightarrow> (\<exists>t. made_at y t)"
    and design: "\<forall>y t. made_at y t \<longrightarrow> exemplar y" and knowledge: "\<forall>y. intelligible y \<longrightarrow> account y"
    and possible: "intelligible x" and unmade: "\<forall>t. \<not> made_at x t"
  shows "account x \<and> \<not> exemplar x \<and> \<not> (\<exists>t. made_at x t)"
proof -
  have "(\<forall>y t. made_at y t \<longrightarrow> exemplar y) \<and> (\<forall>y. intelligible y \<longrightarrow> (\<forall>t. \<not> made_at y t) \<longrightarrow> account y \<and> \<not> exemplar y)"
    by (rule cognitive_idea_extends_beyond_production[where madeAt=made_at and hasExemplar=exemplar and intelligible=intelligible and hasAccount=account, OF production design knowledge])
  with possible unmade show ?thesis by blast
qed

lemma a_productive_operation_uses_a_known_and_willed_account:
  fixes effect :: "'e \<Rightarrow> bool" and plan :: "'e \<Rightarrow> 'f" and produces chosen :: "'f \<Rightarrow> 'e \<Rightarrow> bool" and known :: "'f \<Rightarrow> bool"
  assumes art: "\<forall>y. effect y \<longrightarrow> known (plan y)" and decision: "\<forall>y. effect y \<longrightarrow> chosen (plan y) y"
    and execution: "\<forall>f y. known f \<longrightarrow> chosen f y \<longrightarrow> produces f y" and actual: "effect x"
  shows "\<exists>f. known f \<and> chosen f x \<and> produces f x"
proof -
  have "\<forall>y. effect y \<longrightarrow> (\<exists>f. known f \<and> chosen f y \<and> produces f y)"
    by (rule productive_knowledge_requires_determination_by_will[where effect=effect and plan=plan and knownForm=known and chosen=chosen and produces=produces, OF art decision execution])
  with actual show ?thesis by blast
qed

lemma knowing_that_an_assertion_is_false_does_not_require_knowing_its_content_as_true:
  assumes "\<And>q. known q \<Longrightarrow> true_of q" "\<And>q. true_of (denial q) \<longleftrightarrow> \<not> true_of q" "known (denial p)"
  shows "true_of (denial p) \<and> \<not> known p \<and> denial p \<noteq> p" using assms by metis

lemma the_subject_of_an_immanent_act_of_understanding_is_living:
  fixes understands operation intrinsic :: "'f \<Rightarrow> 'e \<Rightarrow> bool" and alive :: "'e \<Rightarrow> bool"
  assumes act: "understands intellection g" and immanence: "\<And>a x. understands a x \<Longrightarrow> operation a x \<and> intrinsic a x"
    and criterion: "\<forall>x. alive x \<longleftrightarrow> (\<exists>a. operation a x \<and> intrinsic a x)"
  shows "alive g \<and> (\<exists>a. understands a g \<and> intrinsic a g)"
proof -
  have witness: "\<exists>a. operation a g \<and> intrinsic a g" using act immanence by blast
  have "alive g \<and> (\<forall>x. (\<forall>a. operation a x \<longrightarrow> \<not> intrinsic a x) \<longrightarrow> \<not> alive x)"
    by (rule life_and_an_intrinsic_source_of_operation[where animal=g and operationOf=operation and intrinsicTo=intrinsic and alive=alive, OF witness criterion])
  with act immanence show ?thesis by blast
qed

lemma sharing_the_object_of_love_does_not_transmit_the_passive_mode_of_human_appetite:
  "\<exists>(loves :: bool \<Rightarrow> unit \<Rightarrow> bool) (passive :: bool \<Rightarrow> bool). (\<forall>s. loves s ()) \<and> passive False \<and> \<not> passive True"
  by (rule exI[of _ "\<lambda>_ _. True"], rule exI[of _ "\<lambda>s. \<not> s"]) simp

lemma providential_order_connects_a_known_plan_to_a_willed_end:
  fixes plan :: "'e \<Rightarrow> 'f" and end_of :: "'e \<Rightarrow> 'g" and good created :: "'e \<Rightarrow> bool" and known :: "'f \<Rightarrow> bool"
  assumes hx: "good arrangement" and cause: "\<forall>x. good x \<longrightarrow> created x" and design: "\<forall>x. created x \<longrightarrow> known (plan x)"
    and intention: "\<And>x. created x \<Longrightarrow> willed (end_of x)"
  shows "known (plan arrangement) \<and> willed (end_of arrangement)"
proof -
  have "created arrangement \<and> known (plan arrangement)"
    by (rule order_to_an_end_preexists_in_the_divine_intellect[where order=arrangement and plan=plan and good=good and created=created and presentToIntellect=known, OF hx cause design])
  with intention show ?thesis by blast
qed

lemma providence_can_include_subjects_outside_the_special_inquiry_about_human_salvation:
  assumes "creature x" "\<not> human x" "\<And>y. creature y \<Longrightarrow> provided_for y" "\<And>y. salvation_topic y \<Longrightarrow> human y"
  shows "provided_for x \<and> \<not> salvation_topic x" using assms by blast

lemma personal_distinction_by_an_opposition_of_origin_preserves_one_essence:
  fixes generates opposite :: "'e \<Rightarrow> 'e \<Rightarrow> bool" and essence :: "'e \<Rightarrow> 'f"
  assumes generation: "generates father son" and direction: "\<And>a b. generates a b \<Longrightarrow> opposite a b"
    and irrefl: "\<forall>a. \<not> opposite a a" and unity: "essence father = essence son"
  shows "opposite father son \<and> father \<noteq> son \<and> essence father = essence son"
proof -
  have opposition: "opposite father son" using generation direction by blast
  have "father \<noteq> son \<and> essence father = essence son"
    by (rule opposed_relations_distinguish_without_dividing_essence[where a=father and b=son and opposed=opposite and essence=essence, OF opposition irrefl unity])
  with opposition show ?thesis by blast
qed

lemma the_filial_correlative_is_already_given_with_a_paternal_origin:
  fixes begets begotten_by :: "'e \<Rightarrow> 'e \<Rightarrow> bool" and principle :: "'e \<Rightarrow> bool"
  assumes gen: "begets father son" and converse: "\<And>a b. begotten_by a b \<longleftrightarrow> begets b a"
    and meaning: "\<forall>a. principle a \<longleftrightarrow> (\<exists>b. begets a b)"
  shows "principle father \<and> (\<exists>s. begotten_by s father)"
proof -
  have "principle father"
    by (rule the_father_is_a_principle_of_personal_origin[where father=father and son=son and proceedsFrom="\<lambda>s f. begets f s" and principle=principle, OF gen meaning])
  with gen converse show ?thesis by blast
qed

lemma an_operation_terminating_externally_has_a_different_description_from_an_immanent_act:
  assumes "terminus intellection = agent" "terminus volition = agent" "terminus work = recipient" "recipient \<noteq> agent"
  shows "terminus intellection = terminus volition \<and> work \<noteq> intellection \<and> work \<noteq> volition" using assms by auto

lemma desire_or_joy_witnesses_the_love_presupposed_in_the_human_comparison:
  fixes desired enjoyed loved :: "'g \<Rightarrow> bool"
  assumes exercise: "\<exists>g. desired g \<or> enjoyed g" and absent: "\<forall>g. desired g \<longrightarrow> loved g" and present: "\<forall>g. enjoyed g \<longrightarrow> loved g"
  shows "\<not> (\<forall>g. \<not> loved g)"
proof -
  have "\<exists>g. loved g" by (rule desire_and_joy_presuppose_love[where desired=desired and enjoyed=enjoyed and loved=loved, OF exercise absent present])
  then show ?thesis by blast
qed

lemma dependencies_of_a_beginner_place_procession_before_the_distinction_of_persons:
  fixes stage :: "'t \<Rightarrow> nat" and novice instructed :: "'r \<Rightarrow> bool" and needs :: "'r \<Rightarrow> 't \<Rightarrow> 't \<Rightarrow> bool"
  assumes beginning: "novice reader" and office: "\<And>r. novice r \<Longrightarrow> instructed r"
    and origin: "needs reader origin relation" and relation: "needs reader relation persons"
    and adequate: "\<And>r a b. instructed r \<Longrightarrow> needs r a b \<Longrightarrow> stage a < stage b"
  shows "stage origin < stage relation \<and> stage relation < stage persons \<and> stage origin < stage persons"
proof -
  have first: "instructed reader \<and> stage origin < stage relation \<and> \<not> stage relation \<le> stage origin"
    by (rule instruction_for_beginners_requires_an_order_they_can_follow[where stage=stage and novice=novice and instructed=instructed and needs=needs and reader=reader and p=origin and q=relation, OF beginning office origin adequate])
  have "instructed reader \<and> stage relation < stage persons \<and> \<not> stage persons \<le> stage relation"
    by (rule instruction_for_beginners_requires_an_order_they_can_follow[where stage=stage and novice=novice and instructed=instructed and needs=needs and reader=reader and p=relation and q=persons, OF beginning office relation adequate])
  with first show ?thesis by auto
qed

end
