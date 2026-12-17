theory Integrated_Agency
  imports Integrated_Causes CausesXXII CausesXXIII CausesXIX CausesXXIV CausesXXV CausesXXVI CausesXXVII
begin

datatype agency_order = In_Intention | In_Execution

text \<open>XXIII.4, §§8–12, and XXVII.2, §§4–7. A good moves the agent in
  intention by moving an act elicited by that agent. Execution runs from
  producer to product.\<close>
fun agency_prior :: "'a suarez_world \<Rightarrow> agency_order \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool" where
  "agency_prior W In_Intention g a = (\<exists>v. produces W a v \<and> is_end_for W g v)"
| "agency_prior W In_Execution a g = produces W a g"

datatype art_item = Art_First | Sculptor | Timber | Design | Carve | Defer | Shaping | Figure | Contour
datatype art_choice = Make_Now | Wait
datatype art_stage = Election | Completion

fun art_chosen where "art_chosen Make_Now = Carve" | "art_chosen Wait = Defer"
fun art_other where "art_other Make_Now = Defer" | "art_other Wait = Carve"

definition art_ready where "art_ready x \<longleftrightarrow> x = Art_First \<or> x = Sculptor \<or> x = Timber \<or> x = Design"
definition art_offered where "art_offered a x \<longleftrightarrow> a = Sculptor \<and> (x = Carve \<or> x = Defer)"
definition art_elected where "art_elected h a x \<longleftrightarrow> a = Sculptor \<and> x = art_chosen h"
definition art_joint where "art_joint h a x \<longleftrightarrow> art_offered a x \<and> art_elected h a x"
definition art_executed where "art_executed h s \<longleftrightarrow> h = Make_Now \<and> s = Completion"
definition art_shaped where "art_shaped x \<longleftrightarrow> x = Shaping \<or> x = Contour \<or> x = Figure"
definition art_present where
  "art_present h s x \<longleftrightarrow> art_ready x \<or> art_joint h Sculptor x \<or> (art_executed h s \<and> art_shaped x)"

text \<open>The sculptor envisages the figure as a beautiful work. The wood and
  the mental conception are already present before either election.\<close>
definition art_conceives where "art_conceives p a g \<longleftrightarrow> p = Design \<and> a = Sculptor \<and> g = Figure"
definition art_efficient where
  "art_efficient h s a x \<longleftrightarrow> (a = Art_First \<and> x \<noteq> Art_First \<and> art_present h s x) \<or>
    art_joint h a x \<or> (a = Sculptor \<and> art_executed h s \<and> art_shaped x)"
definition art_final where
  "art_final h s g x \<longleftrightarrow> (g = Art_First \<and> x \<noteq> Art_First \<and> art_present h s x) \<or>
    (art_conceives Design Sculptor g \<and>
      ((art_joint h Sculptor Carve \<and> x = Carve) \<or> (art_executed h s \<and> x = Shaping)))"
definition art_matter where
  "art_matter h s x y \<longleftrightarrow> x = Timber \<and> art_executed h s \<and> (y = Contour \<or> y = Figure)"
definition art_form where "art_form h s x y \<longleftrightarrow> x = Contour \<and> y = Figure \<and> art_executed h s"

text \<open>The artificial work is the wood under its acquired shape. Its mental
  design belongs to the artisan, its realized contour to the shaped timber.
  The first source and its goodness have one referent.\<close>
definition workshop :: "art_choice \<Rightarrow> art_stage \<Rightarrow> art_item suarez_world" where
  "workshop h s = \<lparr>w_actual = art_present h s, w_real = (\<lambda>_. True),
    w_substance = (\<lambda>x. x = Art_First \<or> x = Sculptor \<or> x = Timber),
    w_immaterial = (\<lambda>x. x = Art_First), w_categorized = (\<lambda>x. x \<noteq> Art_First),
    w_reason = (\<lambda>_. False), w_aggregate = (\<lambda>_. False), w_direct = (\<lambda>_. True),
    w_producible = (\<lambda>x. x \<noteq> Art_First), w_intelligible = (\<lambda>x. x \<noteq> Art_First),
    w_god = Art_First, w_material = art_matter h s, w_formal = art_form h s,
    w_efficient = art_efficient h s, w_final = art_final h s,
    w_inheres = (\<lambda>x y. (x = Design \<and> y = Sculptor) \<or> (x = Contour \<and> y = Timber \<and> art_executed h s) \<or>
      (art_joint h Sculptor x \<and> y = Sculptor)),
    w_depends = (\<lambda>y x. art_matter h s x y \<or> art_form h s x y \<or> art_efficient h s x y \<or> art_final h s x y)\<rparr>"

interpretation art_communication: world_communication "workshop h s" "proper_cause (workshop h s)"
    "\<lambda>x y. depends_on (workshop h s) y x" for h s
  by unfold_locales (auto simp: workshop_def proper_cause_def)

text \<open>XIX.9, §§3–7 and XXII.4, §§14–21. The sufficient offer includes the
  alternate positive act. Each history realizes one election.\<close>
lemma elective_concurrence:
  "art_joint h Sculptor (art_chosen h) \<and> art_offered Sculptor (art_other h) \<and> \<not> art_joint h Sculptor (art_other h)"
  apply (rule dm_22_04_offer_of_concurrence[where chooses="art_elected h"])
  apply (cases h; simp add: art_offered_def)
  apply (simp add: art_joint_def)
  by (cases h; simp add: art_elected_def)

text \<open>XIX.2 and XIX.9. One set of requisite conditions and one
  representation are compatible with contrary elections and different products.\<close>
lemma alternatives_under_same_requisites:
  "(\<forall>x. art_ready x \<longrightarrow> exists_here (workshop Make_Now Election) x \<and> exists_here (workshop Wait Election) x) \<and>
   art_conceives Design Sculptor Figure \<and> art_joint Make_Now Sculptor Carve \<and> art_joint Wait Sculptor Defer \<and>
   exists_here (workshop Make_Now Completion) Figure \<and> \<not> exists_here (workshop Wait Completion) Figure"
  using elective_concurrence[of Make_Now] elective_concurrence[of Wait]
  by (auto simp: workshop_def art_conceives_def art_present_def art_executed_def art_shaped_def
      art_joint_def art_offered_def art_elected_def art_ready_def)

text \<open>XXIII.1, §§7–14 and XXIII.4, §§8–12. The intended figure already
  explains the choice while the figure itself remains unproduced.\<close>
lemma finality_before_completion:
  "produces (workshop Make_Now Election) Sculptor Carve \<and> is_end_for (workshop Make_Now Election) Figure Carve \<and>
   depends_on (workshop Make_Now Election) Carve Figure \<and> merely_possible (workshop Make_Now Election) Figure"
proof -
  let ?W = "workshop Make_Now Election"
  have choice: "art_joint Make_Now Sculptor Carve" using elective_concurrence[of Make_Now] by simp
  have caused: "produces ?W Sculptor Carve \<and> is_end_for ?W Figure Carve \<and> art_elected Make_Now Sculptor Carve"
    by (rule dm_23_04_exercise_of_attraction[where elicits="art_joint Make_Now"
          and attractedBy="\<lambda>x g. art_joint Make_Now Sculptor x \<and> x = Carve \<and> art_conceives Design Sculptor g"])
       (use choice in \<open>auto simp: workshop_def art_efficient_def art_final_def art_conceives_def art_joint_def\<close>)
  then have "proper_cause ?W Figure Carve" unfolding proper_cause_def by blast
  then have "depends_on ?W Carve Figure" using art_communication.proper_cause_iff_received_dependence by blast
  with caused show ?thesis by (simp add: world_potential_def workshop_def art_present_def art_ready_def
      art_joint_def art_offered_def art_executed_def)
qed

text \<open>XXV.2, §§9–15. The intrinsic exemplar regulates the work through the
  artisan whose conception represents it. Actual direction requires exercise.\<close>
definition art_directs where
  "art_directs W p a g \<longleftrightarrow> art_conceives p a g \<and> is_borne_by W p a \<and> produces W a g"

lemma execution_criterion:
  "(art_directs (workshop h s) Design Sculptor Figure \<longleftrightarrow> art_joint h Sculptor Carve \<and> s = Completion) \<and>
   (art_directs (workshop h s) Design Sculptor Figure \<longleftrightarrow> exists_here (workshop h s) Figure)"
  by (cases h; cases s; simp add: art_directs_def workshop_def art_conceives_def art_efficient_def
      art_executed_def art_shaped_def art_present_def art_ready_def art_joint_def art_offered_def art_elected_def)

lemma exemplar_and_reciprocal_priority:
  "let W = workshop Make_Now Completion in
   art_directs W Design Sculptor Figure \<and> materially_supports W Timber Figure \<and> gives_form_to W Contour Figure \<and>
   \<not> gives_form_to W Design Figure \<and> is_end_for W Figure Shaping \<and>
   agency_prior W In_Intention Figure Sculptor \<and> agency_prior W In_Execution Sculptor Figure \<and>
   \<not> agency_prior W In_Intention Sculptor Figure \<and> \<not> agency_prior W In_Execution Figure Sculptor"
proof -
  let ?W = "workshop Make_Now Completion"
  have production: "produces ?W Sculptor Shaping" "produces ?W Sculptor Figure"
    by (simp_all add: workshop_def art_efficient_def art_executed_def art_shaped_def)
  have end_role: "is_end_for ?W Figure Shaping" by (simp add: workshop_def art_final_def art_conceives_def art_executed_def)
  have intention: "agency_prior ?W In_Intention Figure Sculptor" using end_role production(1) by auto
  show ?thesis using intention end_role production(2)
    by (auto simp: Let_def workshop_def art_directs_def art_conceives_def art_form_def art_matter_def
      art_executed_def art_efficient_def art_final_def art_joint_def art_offered_def)
qed

text \<open>XVIII.1, XXIII.9, §§3–4, 8–10, XXIV.2, §§8, 11–14, and XXVI.3.
  One created action has both efficient agents and ordered ends. The artisan
  explicitly envisages the figure. Divine goodness orders the positive act
  without introducing a dependence of God upon the act or its product.\<close>
lemma source_and_secondary_ends:
  "let W = workshop Make_Now Election in
   produces W Art_First Carve \<and> produces W Sculptor Carve \<and> is_end_for W Art_First Carve \<and>
   is_end_for W Figure Carve \<and> \<not> art_conceives Design Sculptor Art_First \<and>
   (\<forall>x. \<not> depends_on W Art_First x) \<and> world_intermediate W Sculptor"
proof -
  let ?W = "workshop Make_Now Election"
  have choice: "art_joint Make_Now Sculptor Carve" using elective_concurrence[of Make_Now] by simp
  have present: "art_present Make_Now Election Carve" using choice unfolding art_present_def by blast
  have first: "produces ?W Art_First Carve" "is_end_for ?W Art_First Carve"
    using present by (simp_all add: workshop_def art_efficient_def art_final_def)
  have intermediate: "world_intermediate ?W Sculptor"
  proof -
    have "produces ?W Art_First Sculptor"
      by (simp add: workshop_def art_efficient_def art_present_def art_ready_def)
    with finality_before_completion show ?thesis unfolding world_intermediate_def by blast
  qed
  from first finality_before_completion intermediate show ?thesis
    by (simp add: Let_def art_conceives_def workshop_def art_matter_def art_form_def art_efficient_def
      art_joint_def art_offered_def art_shaped_def art_final_def art_executed_def)
qed

text \<open>XIX.4, §§4–7, 13–15. Actual joint carving excludes a simultaneous
  contrary election. The other history retains the sufficient offer.\<close>
theorem alternate_exercise_with_concurrence:
  "(\<exists>h. art_offered Sculptor Carve \<and> \<not> art_elected h Sculptor Carve) \<and>
   \<not> (art_joint Make_Now Sculptor Carve \<and> art_elected Make_Now Sculptor Defer)"
proof (rule dm_19_04_concurrence_and_the_alternative[where
    allAntecedentRequisites=art_offered and w=Sculptor and a=Carve
    and canOmit="\<lambda>a v. \<exists>h. art_offered a v \<and> \<not> art_elected h a v"
    and actualConcurrenceWith="art_joint Make_Now" and elicits="art_elected Make_Now"
    and omits="\<lambda>a _. art_elected Make_Now a Defer"])
  show "art_offered Sculptor Carve \<longrightarrow> (\<exists>h. art_offered Sculptor Carve \<and> \<not> art_elected h Sculptor Carve)"
    by (intro impI exI[of _ Wait]; simp add: art_elected_def)
qed (auto simp: art_offered_def art_joint_def art_elected_def)

text \<open>XXIV.2, §§8–10, 13–15. The election has an ultimate end beyond
  what the artisan explicitly envisages in the design.\<close>
theorem order_beyond_explicit_intention:
  "let W = workshop Make_Now Election in
    (\<exists>v. art_elected Make_Now Sculptor v \<and> is_end_for W Art_First v) \<and>
    \<not> (\<exists>v. art_elected Make_Now Sculptor v \<and> is_end_for W Art_First v \<and> art_conceives Design Sculptor Art_First)"
proof -
  let ?W = "workshop Make_Now Election"
  let ?sought = "\<lambda>a g. \<exists>v. art_elected Make_Now a v \<and> is_end_for ?W g v"
  have actual: "art_elected Make_Now Sculptor Carve" by (simp add: art_elected_def)
  show ?thesis unfolding Let_def
    by (rule dm_24_02_ultimate_end_and_created_intention[where a=Sculptor and prox=Figure and god=Art_First
        and seeksForSakeOf="?sought" and ultimatelyOrderedTo="?sought" and explicitlyConceives="art_conceives Design"
        and explicitlyIntends="\<lambda>a g. \<exists>v. art_elected Make_Now a v \<and> is_end_for ?W g v \<and> art_conceives Design a g"])
       (use actual finality_before_completion source_and_secondary_ends[unfolded Let_def]
        in \<open>auto simp: art_conceives_def\<close>)
qed

text \<open>XXV.2, §§9–15. The plan contributes through its bearer and remains
  extrinsic to the figure that the sculptor produces.\<close>
theorem bearer_of_the_exemplar:
  "let W = workshop Make_Now Completion in
    (\<exists>a. is_borne_by W Design a \<and> produces W a Figure) \<and> \<not> gives_form_to W Design Figure"
proof -
  let ?W = "workshop Make_Now Completion"
  show ?thesis unfolding Let_def
    by (rule dm_25_02_exemplar_and_efficiency[where determinesExecution="art_directs ?W" and art=Sculptor
        and constitutesProductivePrinciple="\<lambda>p a. is_borne_by ?W p a \<and> produces ?W a Figure"
        and belongsToEfficientOrder="\<lambda>p x. \<exists>a. is_borne_by ?W p a \<and> produces ?W a x"
        and intrinsicConstituent="\<lambda>p x. materially_supports ?W p x \<or> gives_form_to ?W p x"])
       (use exemplar_and_reciprocal_priority[unfolded Let_def]
        in \<open>auto simp: art_directs_def workshop_def art_matter_def art_form_def\<close>)
qed

text \<open>XXVI.3, §§3–7, 9–13. For each producer of this election an end can
  be exhibited in the order appropriate to that producer.\<close>
theorem end_for_each_producer:
  assumes edge: "produces (workshop Make_Now Election) a Carve"
  shows "\<exists>g. is_end_for (workshop Make_Now Election) g Carve \<and>
    ((a = Art_First \<and> g = Art_First) \<or> (a = Sculptor \<and> g = Figure))"
proof -
  let ?W = "workshop Make_Now Election"
  let ?aim = "\<lambda>b g. (b = Art_First \<and> g = Art_First) \<or> (b = Sculptor \<and> g = Figure)"
  have agents: "a = Art_First \<or> a = Sculptor" using edge by (auto simp: workshop_def art_efficient_def art_joint_def art_offered_def)
  have is_actual: "exists_here ?W Carve" by (simp add: workshop_def art_present_def art_joint_def art_elected_def art_offered_def)
  have ends: "is_end_for ?W Art_First Carve" "is_end_for ?W Figure Carve"
    using source_and_secondary_ends[unfolded Let_def] finality_before_completion by blast+
  have "\<exists>b g. (b = a \<and> produces ?W b Carve) \<and> (is_end_for ?W g Carve \<and> ?aim a g)"
    by (rule dm_26_03_several_causes[where caused="exists_here ?W" and e=Carve
        and efficientlyProduces="\<lambda>b x. b = a \<and> produces ?W b x" and actsFor="\<lambda>b _ g. b = a \<and> ?aim b g"
        and finalCauseOf="\<lambda>g x. is_end_for ?W g x \<and> ?aim a g"])
       (use is_actual agents edge ends in blast)+
  then show ?thesis by blast
qed

text \<open>XXVII.2, §§4–7. The design indexes consideration in intention; the
  shaping indexes consideration in execution. The opposite priorities
  cannot coincide in the same respect.\<close>
definition art_priority_at where
  "art_priority_at W x y r \<longleftrightarrow> (r = Design \<and> agency_prior W In_Intention x y) \<or>
    (r = Shaping \<and> agency_prior W In_Execution x y)"

theorem respects_of_artistic_priority:
  "let W = workshop Make_Now Completion in
    art_priority_at W Figure Sculptor Design \<and> art_priority_at W Sculptor Figure Shaping \<and> Design \<noteq> Shaping"
proof -
  let ?W = "workshop Make_Now Completion"
  show ?thesis unfolding Let_def
    by (rule dm_27_02_reciprocal_causes[where movesToAct="agency_prior ?W In_Intention"
        and realizes="agency_prior ?W In_Execution" and priorIn="art_priority_at ?W"])
       (use exemplar_and_reciprocal_priority[unfolded Let_def] in \<open>auto simp: art_priority_at_def\<close>)
qed

end
