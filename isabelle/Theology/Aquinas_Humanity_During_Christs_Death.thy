theory Aquinas_Humanity_During_Christs_Death
  imports Aquinas_TertiaRedemption Aquinas_HumanSoul Lombard_Death_And_Personal_Union_Arguments
begin

lemma removal_of_bodily_life_excludes_the_human_under_the_order_of_genera:
  fixes triduum :: "'stage" and human animal alive :: "'stage \<Rightarrow> bool"
  assumes species: "\<forall>t. human t \<longrightarrow> animal t"
    and genus: "\<forall>t. animal t \<longrightarrow> alive t" and death: "\<not> alive triduum"
  shows "\<not> animal triduum \<and> \<not> human triduum"
  using assms by blast

lemma aquinas_requires_animation_where_lombard_relies_on_continuing_personal_assumption_during_death:
  fixes living triduum :: "'stage" and soul flesh :: "'part"
    and heldByWord :: "'stage \<Rightarrow> 'part \<Rightarrow> bool"
    and informs humanAbsolutely :: "'stage \<Rightarrow> bool"
  assumes assumed: "man_by_assumption heldByWord soul flesh living"
    and retained: "\<forall>p. heldByWord living p \<longrightarrow> heldByWord triduum p"
    and formerlyHuman: "humanAbsolutely living"
    and essential: "\<forall>t. humanAbsolutely t \<longrightarrow> informs t"
    and death: "\<not> informs triduum"
  shows "man_by_assumption heldByWord soul flesh triduum \<and> \<not> humanAbsolutely triduum \<and>
    (humanAbsolutely living \<and> living \<noteq> triduum \<and> \<not> informs triduum) \<and>
    \<not> (\<forall>t. man_by_assumption heldByWord soul flesh t \<longrightarrow> humanAbsolutely t)"
proof -
  have life: "informs living" using formerlyHuman essential by blast
  have abiding: "man_by_assumption heldByWord soul flesh triduum \<and>
      \<not> informs triduum \<and> living \<noteq> triduum \<and>
      \<not> (\<forall>t. man_by_assumption heldByWord soul flesh t \<longrightarrow> informs t)"
    by (rule the_word_retains_both_assumed_parts_while_death_ends_their_union_with_each_other[
        where living=living and triduum=triduum and soul=soul and flesh=flesh
          and heldByWord=heldByWord and soulInformsFlesh=informs, OF assumed retained life death])
  have separated: "\<not> informs triduum" using abiding by blast
  have noComposite: "\<not> humanAbsolutely triduum"
    by (rule death_excludes_actual_human_composition_during_the_interval[
        where interval=triduum and soulInformsBody=informs and humanWithoutQualification=humanAbsolutely,
          OF separated essential])
  show ?thesis using abiding noComposite formerlyHuman by blast
qed

lemma a_person_may_be_named_through_the_intellectual_soul_without_being_that_soul_alone:
  fixes peter soul :: "'being" and sight :: "'act" and carries :: "'being \<Rightarrow> 'act \<Rightarrow> bool"
    and principal names :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes sees: "carries peter sight" and soulAlone: "\<not> carries soul sight"
    and principalPart: "principal soul peter" and designation: "\<forall>x y. principal x y \<longrightarrow> names x y"
  shows "names soul peter \<and> peter \<noteq> soul \<and> \<not> (\<forall>x y. names x y \<longrightarrow> x = y)"
proof -
  have different: "peter \<noteq> soul"
    by (rule the_subject_of_sensation_is_more_than_the_soul_alone[
        where person=peter and soul=soul and sight=sight and carries=carries, OF sees soulAlone])
  show ?thesis using different principalPart designation by blast
qed

lemma the_persistence_of_priesthood_does_not_supply_the_missing_union_of_soul_and_body:
  fixes ordinary christ :: "'person" and triduum :: "'stage"
    and character priest source :: "'person \<Rightarrow> bool" and informs humanAbsolutely :: "'stage \<Rightarrow> bool"
  assumes retainsCharacter: "character ordinary" and office: "\<forall>p. character p \<longrightarrow> priest p"
    and origin: "source christ" and greaterReason: "\<forall>p q. priest p \<longrightarrow> source q \<longrightarrow> priest q"
    and separation: "\<not> informs triduum" and essential: "\<forall>t. humanAbsolutely t \<longrightarrow> informs t"
  shows "priest ordinary \<and> priest christ \<and> \<not> humanAbsolutely triduum \<and> \<not> (priest christ \<longrightarrow> humanAbsolutely triduum)"
proof -
  have noComposite: "\<not> humanAbsolutely triduum"
    by (rule death_excludes_actual_human_composition_during_the_interval[
        where interval=triduum and soulInformsBody=informs and humanWithoutQualification=humanAbsolutely,
          OF separation essential])
  show ?thesis using retainsCharacter office origin greaterReason noComposite by blast
qed

end
