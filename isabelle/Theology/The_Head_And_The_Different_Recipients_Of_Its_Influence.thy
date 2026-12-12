theory The_Head_And_The_Different_Recipients_Of_Its_Influence
  imports Head_And_Members
begin

lemma the_objection_from_augustine_requires_giving_the_spirit_by_authority_for_every_kind_of_headship:
  fixes humanHead givesMovement givesByAuthority :: "bool"
  assumes "humanHead \<longrightarrow> givesMovement"
    "givesMovement \<longrightarrow> givesByAuthority"
    "\<not> givesByAuthority"
  shows "\<not> humanHead"
  using assms by blast

lemma a_human_action_can_communicate_a_saving_effect_instrumentally_while_the_principal_gives_by_authority:
  fixes humanAct :: "'a"
    and gift :: "'e"
    and instrument :: "'a \<Rightarrow> bool"
    and confers principal :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "instrument humanAct"
    "\<forall> a. instrument a \<longrightarrow> confers a gift"
    "\<not> principal humanAct gift"
  shows "(confers humanAct gift \<and> \<not> principal humanAct gift) \<and> \<not> (\<forall> a e. confers a e \<longrightarrow> principal a e)"
  using assms by blast

lemma one_head_above_another_contradicts_the_natural_body_rule_only_when_that_rule_is_transferred_to_every_community:
  fixes god christ :: "'p"
    and headOf :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "headOf god christ"
    "\<forall> x y z. headOf x y \<longrightarrow> \<not> headOf y z"
  shows "\<not> (\<exists> z. headOf christ z)"
  using assms by blast

lemma the_objection_from_the_heart_presupposes_that_particular_dependence_excludes_universal_ecclesial_influence:
  fixes isHead receivesFromHeart universal :: "bool"
  assumes "isHead \<longrightarrow> receivesFromHeart"
    "receivesFromHeart \<longrightarrow> \<not> universal"
    "universal"
  shows "\<not> isHead"
  using assms by blast

lemma the_same_body_can_have_a_visible_head_and_an_invisible_source_of_its_unity:
  fixes christ spirit :: "'p"
    and publicPreeminence invisibleLife visibleAsHead :: "'p \<Rightarrow> bool"
  assumes "publicPreeminence christ"
    "\<forall> p. publicPreeminence p \<longrightarrow> visibleAsHead p"
    "invisibleLife spirit"
    "\<forall> p. invisibleLife p \<longrightarrow> \<not> visibleAsHead p"
  shows "visibleAsHead christ \<and> invisibleLife spirit \<and> christ \<noteq> spirit"
  using assms by blast

lemma the_universal_scope_of_the_head_in_ephesians_includes_each_community_belonging_to_the_church:
  fixes parish :: "'c"
    and belongs headed :: "'c \<Rightarrow> bool"
  assumes "belongs parish"
    "\<forall> c. belongs c \<longrightarrow> headed c"
  shows "belongs parish \<and> headed parish"
  using assms by blast

lemma the_body_would_be_excluded_if_receiving_grace_principally_were_required_for_every_effect_of_headship:
  fixes body :: "'b"
    and primary headed :: "'b \<Rightarrow> bool"
  assumes "\<not> primary body"
    "\<forall> b. headed b \<longrightarrow> primary b"
  shows "\<not> headed body"
  using assms by blast

lemma the_objection_from_nonrational_animals_requires_mere_bodiliness_to_suffice_for_ecclesial_headship:
  fixes humanBody animalBody :: "'b"
    and sharesBody :: "'b \<Rightarrow> 'b \<Rightarrow> bool"
    and headed :: "'b \<Rightarrow> bool"
  assumes "sharesBody humanBody animalBody"
    "\<forall> x y. sharesBody x y \<longrightarrow> headed x \<longrightarrow> headed y"
    "\<not> headed animalBody"
  shows "\<not> headed humanBody"
  using assms by blast

lemma the_bodys_relation_to_a_rational_soul_blocks_the_inference_from_human_to_animal_bodies:
  fixes humanBody animalBody :: "'b"
    and bodily disposedToRational :: "'b \<Rightarrow> bool"
  assumes "bodily humanBody \<and> bodily animalBody"
    "disposedToRational humanBody"
    "\<not> disposedToRational animalBody"
  shows "(bodily humanBody \<and> bodily animalBody) \<and> \<not> (\<forall> b. bodily b \<longrightarrow> disposedToRational b) \<and> humanBody \<noteq> animalBody"
  using assms by blast

lemma genealogical_derivation_excludes_priority_only_if_headship_requires_earlier_material_origin:
  fixes christ ancestor :: "'p"
    and descends heads :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "descends christ ancestor"
    "\<forall> x y. heads x y \<longrightarrow> \<not> descends x y"
  shows "\<not> heads christ ancestor"
  using assms by blast

lemma the_direction_of_material_descent_can_be_reversed_for_the_gift_of_immortal_life:
  fixes christ ancestor :: "'p"
    and materialFrom lifeFrom :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "materialFrom christ ancestor"
    "lifeFrom ancestor christ"
    "\<not> materialFrom ancestor christ"
  shows "(materialFrom christ ancestor \<and> lifeFrom ancestor christ) \<and> \<not> (\<forall> x y. lifeFrom x y \<longrightarrow> materialFrom x y)"
  using assms by blast

lemma pauls_promised_conformation_of_a_body_to_christs_glory_supplies_a_bodily_effect:
  fixes body :: "'b"
    and transformed bodilyEffect purelyInward :: "'b \<Rightarrow> bool"
  assumes "transformed body"
    "\<forall> b. transformed b \<longrightarrow> bodilyEffect b"
    "\<forall> b. bodilyEffect b \<longrightarrow> \<not> purelyInward b"
  shows "bodilyEffect body \<and> \<not> purelyInward body"
  using assms by blast

lemma a_person_wholly_outside_membership_would_refute_universal_headship_if_only_members_can_be_headed:
  fixes unbeliever :: "'p"
    and belongs headed :: "'p \<Rightarrow> bool"
  assumes "\<not> belongs unbeliever"
    "\<forall> p. headed p \<longrightarrow> belongs p"
  shows "\<not> (\<forall> p. headed p)"
  using assms by blast

lemma applying_the_spotless_description_of_the_glorious_church_to_each_believers_present_state_would_exclude_a_sinner:
  fixes believer :: "'p"
    and stained headed :: "'p \<Rightarrow> bool"
  assumes "stained believer"
    "\<forall> p. headed p \<longrightarrow> \<not> stained p"
  shows "\<not> (\<forall> p. headed p)"
  using assms by blast

lemma the_objection_from_shadow_and_body_requires_former_service_of_the_figure_to_exclude_relation_to_the_reality:
  fixes patriarch :: "'p"
    and servesFigure reachesChrist belongs :: "'p \<Rightarrow> bool"
  assumes "servesFigure patriarch"
    "\<forall> p. servesFigure p \<longrightarrow> \<not> reachesChrist p"
    "\<forall> p. belongs p \<longrightarrow> reachesChrist p"
  shows "\<not> belongs patriarch"
  using assms by blast

lemma the_patriarchs_faith_can_reach_the_same_christ_by_rites_they_took_as_figures_of_him:
  fixes patriarch christ :: "'p"
    and rite :: "'i"
    and represents :: "'i \<Rightarrow> 'p"
    and trustsThrough :: "'p \<Rightarrow> 'i \<Rightarrow> bool"
    and trusts loves :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and belongs :: "'p \<Rightarrow> bool"
  assumes "trustsThrough patriarch rite"
    "represents rite = christ"
    "\<forall> p i. trustsThrough p i \<longrightarrow> trusts p (represents i)"
    "loves patriarch christ"
    "\<forall> p. trusts p christ \<longrightarrow> loves p christ \<longrightarrow> belongs p"
  shows "trusts patriarch christ \<and> belongs patriarch"
  using assms by blast

lemma the_scope_of_propitiation_in_first_john_supports_universal_headship_with_a_further_relational_premise:
  fixes benefitOfPropitiation relationToHead :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. benefitOfPropitiation p"
    "\<forall> p. benefitOfPropitiation p \<longrightarrow> relationToHead p"
  shows "\<forall> p. relationToHead p"
  using assms by blast

lemma the_objection_from_hebrews_excludes_angelic_headship_only_if_every_member_must_share_the_heads_species:
  fixes christ angel :: "'p"
    and sameSpecies headOf :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "\<not> sameSpecies christ angel"
    "\<forall> x y. headOf x y \<longrightarrow> sameSpecies x y"
  shows "\<not> headOf christ angel"
  using assms by blast

lemma the_rational_soul_can_share_a_generic_likeness_with_an_angel_without_sharing_a_bodily_species:
  fixes christ angel :: "'p"
    and rational :: "'p \<Rightarrow> bool"
    and conforms sameSpecies :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "rational christ \<and> rational angel"
    "\<forall> x y. rational x \<longrightarrow> rational y \<longrightarrow> conforms x y"
    "\<not> sameSpecies christ angel"
  shows "(conforms christ angel \<and> \<not> sameSpecies christ angel) \<and> \<not> (\<forall> x y. conforms x y \<longrightarrow> sameSpecies x y)"
  using assms by blast

lemma defining_the_church_only_as_the_congregation_of_believers_on_the_way_would_exclude_the_angels_who_see:
  fixes angel :: "'p"
    and sees walksByFaith member headed :: "'p \<Rightarrow> bool"
  assumes "sees angel"
    "\<forall> p. sees p \<longrightarrow> \<not> walksByFaith p"
    "\<forall> p. member p \<longrightarrow> walksByFaith p"
    "\<forall> p. headed p \<longrightarrow> member p"
  shows "\<not> headed angel"
  using assms by blast

lemma a_single_head_can_preside_over_the_congregations_of_pilgrims_and_of_those_who_enjoy_fruition:
  fixes endOf :: "'b \<Rightarrow> 'e"
    and fruition :: "'e"
    and human angel member headed :: "'b \<Rightarrow> bool"
  assumes "\<forall> b. human b \<or> angel b \<longrightarrow> endOf b = fruition"
    "\<forall> b. endOf b = fruition \<longrightarrow> member b"
    "\<forall> b. member b \<longrightarrow> headed b"
  shows "(\<forall> b. human b \<longrightarrow> headed b) \<and> (\<forall> b. angel b \<longrightarrow> headed b)"
  by (rule different_natures_can_share_one_end_and_head[where end_of=endOf and fruition=fruition and member=member]) (use assms in blast)+

lemma assigning_every_effect_of_the_incarnate_word_to_body_alone_would_exclude_influence_on_an_angel:
  fixes angel :: "'p"
    and bodily influenced :: "'p \<Rightarrow> bool"
  assumes "\<not> bodily angel"
    "\<forall> p. influenced p \<longrightarrow> bodily p"
  shows "\<not> influenced angel"
  using assms by blast

lemma the_humanity_joined_to_the_word_can_be_instrumental_in_an_effect_beyond_its_bodily_likeness:
  fixes humanity :: "'a"
    and angel :: "'p"
    and joined :: "'a \<Rightarrow> bool"
    and spirituallyReached bodily :: "'p \<Rightarrow> bool"
    and actsOn :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "joined humanity"
    "spirituallyReached angel \<and> \<not> bodily angel"
    "\<forall> a p. joined a \<longrightarrow> spirituallyReached p \<longrightarrow> actsOn a p"
  shows "actsOn humanity angel \<and> \<not> (\<forall> p. actsOn humanity p \<longrightarrow> bodily p)"
  using assms by blast

lemma extending_colossians_to_the_other_orders_requires_the_same_ground_of_headship_to_hold_in_them:
  fixes principality power :: "'o"
    and headed angelic sameGround :: "'o \<Rightarrow> bool"
  assumes "headed principality \<and> headed power"
    "\<forall> orderName. angelic orderName \<longrightarrow> sameGround orderName"
    "\<forall> orderName. sameGround orderName \<longrightarrow> headed orderName"
  shows "(headed principality \<and> headed power) \<and> (\<forall> orderName. angelic orderName \<longrightarrow> headed orderName)"
  using assms by blast

end
