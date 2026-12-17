theory One_Intellect_And_Two_Offices_Of_The_Will
  imports Moral_Theological_Virtues
begin

datatype theological_faculty = TUnderstanding | TWill
datatype theological_office = OAssent | OPursuit | OUnion
fun office_seat :: "theological_office \<Rightarrow> theological_faculty" where
  "office_seat OAssent = TUnderstanding" | "office_seat OPursuit = TWill" | "office_seat OUnion = TWill"

lemma the_division_by_office_yields_exactly_three_habits_with_two_belonging_to_the_will:
  fixes role :: "'h \<Rightarrow> theological_office" and assign :: "theological_office \<Rightarrow> 'h"
  assumes covers: "\<forall>h. assign (role h) = h" and fits: "\<forall>off. role (assign off) = off"
  shows "(\<forall>h. h = assign OAssent \<or> h = assign OPursuit \<or> h = assign OUnion) \<and>
    (assign OAssent \<noteq> assign OPursuit \<and> assign OAssent \<noteq> assign OUnion \<and> assign OPursuit \<noteq> assign OUnion) \<and>
    (office_seat (role (assign OPursuit)) = TWill \<and> office_seat (role (assign OUnion)) = TWill)"
proof -
  have exhaustion: "\<forall>h. h = assign OAssent \<or> h = assign OPursuit \<or> h = assign OUnion"
  proof
    fix h
    show "h = assign OAssent \<or> h = assign OPursuit \<or> h = assign OUnion"
      using covers by (cases "role h"; metis)
  qed
  have diff: "assign OAssent \<noteq> assign OPursuit \<and> assign OAssent \<noteq> assign OUnion \<and> assign OPursuit \<noteq> assign OUnion"
    using fits by (metis theological_office.distinct)
  show ?thesis using exhaustion diff fits by simp
qed

lemma revealed_assent_intention_of_attainable_good_and_union_in_love_are_pairwise_distinct:
  fixes assents tends unites :: "'a \<Rightarrow> bool"
  assumes b: "assents faith" and h: "tends hope" and c: "unites charity"
    and movement: "\<forall>x. tends x \<longrightarrow> \<not> assents x" and seek: "\<not> unites hope" and assent_alone: "\<not> unites faith"
  shows "faith \<noteq> hope \<and> faith \<noteq> charity \<and> hope \<noteq> charity"
proof -
  have d: "faith \<noteq> hope \<and> hope \<noteq> charity"
    by (rule faith_hope_and_charity_supply_three_operations[where assents=assents and tends=tends and unites=unites and faith=faith and hope=hope and charity=charity, OF b h c movement seek])
  show ?thesis using d c assent_alone by auto
qed

lemma natural_inclination_to_intend_and_conform_at_one_end_does_not_supply_either_at_the_higher_end:
  fixes intends conforms :: "'e \<Rightarrow> bool"
  assumes "intends lower \<and> conforms lower" "\<not> intends higher \<and> \<not> conforms higher"
  shows "lower \<noteq> higher \<and> (intends lower \<and> conforms lower) \<and> \<not> (\<forall>e. intends e) \<and> \<not> (\<forall>e. conforms e)"
  using assms by blast

lemma imperfection_in_sight_and_possession_does_not_decide_the_excellence_of_faith_and_hope:
  fixes unseen unpossessed above excellent :: "'a \<Rightarrow> bool"
  assumes "unseen faith \<and> above faith" "unpossessed hope \<and> above hope" "\<forall>a. above a \<longrightarrow> excellent a"
    "(unseen ordinary \<or> unpossessed ordinary) \<and> \<not> excellent ordinary"
  shows "(excellent faith \<and> excellent hope) \<and> \<not> (\<forall>a. unseen a \<or> unpossessed a \<longrightarrow> \<not> excellent a) \<and>
    \<not> (\<forall>a. unseen a \<or> unpossessed a \<longrightarrow> excellent a)"
  using assms by blast

end
