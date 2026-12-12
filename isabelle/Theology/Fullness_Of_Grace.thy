theory Fullness_Of_Grace
  imports Order_Of_Assumption Moral_Virtues_In_Glory
begin

lemma proximity_orders_participation:
  fixes near degree :: "'s \<Rightarrow> nat"
  assumes "\<And>s. near s \<le> near christ" "\<And>a b. near a \<le> near b \<Longrightarrow> degree a \<le> degree b"
  shows "\<forall>s. degree s \<le> degree christ" using assms by blast

lemma operation_and_communication_each_require_a_gift:
  assumes "\<And>s. enjoys s \<Longrightarrow> elevated s" "\<And>s. elevated s \<Longrightarrow> has_gift s"
    "\<And>s. communicates s \<Longrightarrow> has_gift s"
  shows "(enjoys christ \<longrightarrow> has_gift christ) \<and> (communicates christ \<longrightarrow> has_gift christ)"
  using assms by blast

lemma from_a_perfected_source_to_the_virtues_of_the_powers:
  fixes power :: "'act \<Rightarrow> 'power"
  assumes "\<And>a. proper a \<Longrightarrow> \<exists>v. perfects v (power a) \<and> fits v a"
  shows "\<forall>p. (\<exists>a. proper a \<and> power a = p) \<longrightarrow> (\<exists>v. perfects v p)" using assms by blast

lemma vision_from_conception_excludes_faith:
  assumes first: "\<And>t. beatified t god"
    and sees: "\<forall>t obj. beatified t obj \<longrightarrow> vision t obj" and unseen: "\<forall>t obj. faith t obj \<longrightarrow> \<not> vision t obj"
  shows "\<forall>t. \<not> faith t god"
proof
  fix t show "\<not> faith t god"
    by (rule faith_and_vision_exclude_each_other_for_the_same_object[OF first sees unseen])
qed

lemma fruition_and_the_expectation_of_bodily_glory:
  assumes fruition: "enjoys a god" and has: "\<forall>s obj. enjoys s obj \<longrightarrow> possesses s obj"
    and awaited: "\<forall>s obj. hopes s obj \<longrightarrow> \<not> possesses s obj" and future: "hopes a bodily_glory"
  shows "\<not> hopes a god \<and> hopes a bodily_glory \<and> bodily_glory \<noteq> god"
  using attainment_of_the_hoped_for_end_terminates_hope[OF fruition has awaited] future by blast

lemma the_giver_can_receive_in_the_assumed_nature:
  "\<exists>gives receives. gives True \<and> receives False \<and> \<not> receives True \<and> \<not> gives False"
  by (rule exI[of _ "\<lambda>t. t"], rule exI[of _ "\<lambda>t. \<not> t"]) simp

lemma movement_by_the_spirit_fits_each_power_for_its_act:
  assumes "\<And>p. moved p" "\<And>p. moved p \<Longrightarrow> \<exists>g. disposes g p"
    "\<And>g p. disposes g p \<Longrightarrow> ready p"
  shows "\<forall>p. ready p" using assms by blast

lemma reverence_can_remain_without_servile_fear:
  "\<exists>venerates dreads. venerates True \<and> \<not> dreads True \<and>
    \<not> (\<forall>p. venerates p \<longrightarrow> dreads p)"
  by (rule exI[of _ "\<lambda>p. p"], rule exI[of _ "\<lambda>_. False"]) (simp add: all_bool_eq)

lemma means_of_teaching_and_their_exercise:
  assumes "\<And>g. needed g \<Longrightarrow> able g" "needed g" "\<not> exercises g occasion"
  shows "able g \<and> \<not> (\<forall>x. able x \<longrightarrow> exercises x occasion)" using assms by blast

lemma a_seer_can_announce_what_is_hidden_from_his_fellows:
  "\<exists>sees announces shares_way. shares_way True \<and> shares_way False \<and> sees True True \<and> announces True True \<and> \<not> sees False True \<and>
    \<not> (\<forall>p q. shares_way p \<longrightarrow> shares_way q \<longrightarrow> sees p True \<longrightarrow> sees q True)"
  by (rule exI[of _ "\<lambda>p _. p"], rule exI[of _ "\<lambda>p _. p"], rule exI[of _ "\<lambda>_. True"]) (simp add: all_bool_eq)

lemma two_dimensions_of_fullness:
  fixes near degree :: "'s \<Rightarrow> nat"
  assumes closest: "\<And>s. near s \<le> near christ"
    and influx: "\<And>a b. near a \<le> near b \<Longrightarrow> degree a \<le> degree b"
    and all_effects: "\<And>e. realized e \<Longrightarrow> from_source christ e"
  shows "(\<forall>s. degree s \<le> degree christ) \<and> (\<forall>e. realized e \<longrightarrow> from_source christ e)"
  using proximity_orders_participation[where near=near and degree=degree and christ=christ, OF closest influx] all_effects by blast

lemma fullness_for_an_office_can_be_particular:
  "\<exists>required supplied. (\<forall>s e. required s e \<longrightarrow> supplied s e) \<and>
    (\<forall>e. supplied True e) \<and> \<not> supplied False True \<and> supplied False False"
  by (rule exI[of _ "\<lambda>s e. s \<or> \<not> e"], rule exI[of _ "\<lambda>s e. s \<or> \<not> e"]) simp

lemma finite_subject_and_unrestricted_range:
  fixes capacity :: nat
  shows "\<exists>degree (reaches :: 'effect \<Rightarrow> bool). degree \<le> capacity \<and>
    (\<forall>e. reaches e) \<and> \<not> (\<exists>n. degree < n \<and> n \<le> degree)"
  by (rule exI[of _ capacity], rule exI[of _ "\<lambda>_. True"]) simp

lemma habit_at_the_maximum_and_progress_in_works:
  fixes limit :: nat
  shows "\<not> (\<exists>n. limit < n \<and> n \<le> limit) \<and>
      (\<exists>(habit :: bool \<Rightarrow> nat) (works :: bool \<Rightarrow> nat). habit False = limit \<and> habit True = limit \<and>
        works False < works True \<and> limit < limit + 1)"
  apply (intro conjI)
   apply simp
  by (rule exI[of _ "\<lambda>_. limit"], rule exI[of _ "\<lambda>t. if t then 1 else 0"]) simp

lemma habitual_grace_presupposes_the_acting_subject:
  assumes irr: "\<And>x. \<not> prior x x" and transitive: "\<And>x y z. prior x y \<Longrightarrow> prior y z \<Longrightarrow> prior x z"
    and identity: "subject = uniting" and agent: "prior subject habit"
  shows "prior uniting habit \<and> \<not> prior habit uniting"
proof -
  have order: "prior uniting habit" using identity agent by simp
  have no_reverse: "\<not> prior uniting uniting \<and> \<not> prior habit uniting"
    by (rule grace_as_term_and_as_consequence_cannot_mediate[where prior=prior and result=uniting,
          OF irr transitive refl order])
  show ?thesis using order no_reverse by blast
qed

lemma firmness_alone_does_not_specify_faith:
  "\<exists>firm obedient sees believes. (\<forall>s. firm s \<and> obedient s) \<and> (\<forall>s. believes s = (\<not> sees s))
    \<and> believes False \<and> sees True \<and> \<not> believes True"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>s. s"],
    rule exI[of _ "\<lambda>s. \<not> s"]) simp

lemma one_mission_can_call_for_only_one_language:
  "\<exists>can_speak uses. (\<forall>l. can_speak l) \<and> uses False \<and> \<not> uses True"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>l. \<not> l"]) simp

lemma sanctified_from_the_first_instant_without_prior_guilt:
  "\<exists>(inhabits :: nat \<Rightarrow> bool) just guilty. (\<forall>t. inhabits t \<longrightarrow> just t) \<and>
    inhabits 0 \<and> just 0 \<and> \<not> (\<exists>t::nat. t < 0 \<and> guilty t)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>_. False"]) simp

lemma growth_in_degree_need_not_widen_scope:
  "\<exists>acts :: nat \<Rightarrow> bool \<Rightarrow> bool. (\<forall>n. acts n False) \<and>
    (\<forall>n e. acts n e \<longrightarrow> acts (n+1) e) \<and> \<not> (\<exists>n. \<forall>e. acts n e)"
  by (rule exI[of _ "\<lambda>_ e. \<not> e"]) (simp add: all_bool_eq)

lemma priority_from_missions_and_from_divine_presence:
  assumes "uniting = son_mission" "habit = spirit_mission"
    "presence = uniting" "influence = habit"
  shows "(prior son_mission spirit_mission \<longrightarrow> prior uniting habit) \<and> (prior presence influence \<longrightarrow> prior uniting habit)"
  using assms by simp

end
