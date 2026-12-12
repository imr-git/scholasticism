theory Integrated_World
  imports DM_I_1
begin

text \<open>Topics are considered under a description at a fixed stage of production.
  Causes point to their recipients. Inherence and dependence point back to the
  subject or cause. The common vocabulary places no laws on the relations.\<close>

record 'a suarez_world =
  w_actual :: "'a \<Rightarrow> bool"
  w_real :: "'a \<Rightarrow> bool"
  w_substance :: "'a \<Rightarrow> bool"
  w_immaterial :: "'a \<Rightarrow> bool"
  w_categorized :: "'a \<Rightarrow> bool"
  w_reason :: "'a \<Rightarrow> bool"
  w_aggregate :: "'a \<Rightarrow> bool"
  w_direct :: "'a \<Rightarrow> bool"
  w_producible :: "'a \<Rightarrow> bool"
  w_intelligible :: "'a \<Rightarrow> bool"
  w_god :: "'a"
  w_material :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  w_formal :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  w_efficient :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  w_final :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  w_inheres :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  w_depends :: "'a \<Rightarrow> 'a \<Rightarrow> bool"

definition world_potential :: "'a suarez_world \<Rightarrow> 'a \<Rightarrow> bool" where
  "world_potential W x \<longleftrightarrow> w_real W x \<and> \<not> w_actual W x"

definition proper_cause :: "'a suarez_world \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool" where
  "proper_cause W x y \<longleftrightarrow> (w_material W x y \<or> w_formal W x y) \<or> w_efficient W x y \<or> w_final W x y"

text \<open>These predicates describe a topic at the selected stage. Quantification
  includes objects of thought. Aptitude for existence includes actual entities.
  Material support includes both matter and bearers of particular features. An
  end can explain a process without itself being an agent.\<close>

abbreviation exists_here where
  "exists_here W \<equiv> w_actual W"

abbreviation can_exist where
  "can_exist W \<equiv> w_real W"

abbreviation in_scope where
  "in_scope W \<equiv> w_direct W"

abbreviation is_thought_construct where
  "is_thought_construct W \<equiv> w_reason W"

abbreviation conceived_as_possible where
  "conceived_as_possible W \<equiv> w_intelligible W"

abbreviation materially_supports where
  "materially_supports W \<equiv> w_material W"

abbreviation gives_form_to where
  "gives_form_to W \<equiv> w_formal W"

abbreviation produces where
  "produces W \<equiv> w_efficient W"

abbreviation is_end_for where
  "is_end_for W \<equiv> w_final W"

abbreviation is_borne_by where
  "is_borne_by W \<equiv> w_inheres W"

abbreviation merely_possible where
  "merely_possible W \<equiv> world_potential W"

abbreviation depends_on where "depends_on W \<equiv> w_depends W"

datatype world_topic = First | Tree | Fruit | Size | Possible_Tree | Blind | Heap_Topic

definition sample_world :: "world_topic suarez_world" where
  "sample_world = \<lparr>
    w_actual = (\<lambda>x. x = First \<or> x = Tree \<or> x = Fruit \<or> x = Size),
    w_real = (\<lambda>x. x \<noteq> Blind \<and> x \<noteq> Heap_Topic),
    w_substance = (\<lambda>x. x = First \<or> x = Tree \<or> x = Fruit \<or> x = Possible_Tree),
    w_immaterial = (\<lambda>x. x = First),
    w_categorized = (\<lambda>x. x = Tree \<or> x = Fruit \<or> x = Size \<or> x = Possible_Tree),
    w_reason = (\<lambda>x. x = Blind), w_aggregate = (\<lambda>x. x = Heap_Topic),
    w_direct = (\<lambda>x. x \<noteq> Blind \<and> x \<noteq> Heap_Topic),
    w_producible = (\<lambda>x. x = Tree \<or> x = Fruit \<or> x = Size \<or> x = Possible_Tree),
    w_intelligible = (\<lambda>x. x = Tree \<or> x = Fruit \<or> x = Size \<or> x = Possible_Tree),
    w_god = First, w_material = (\<lambda>x y. x = Tree \<and> y = Size),
    w_formal = (\<lambda>_ _. False),
    w_efficient = (\<lambda>x y. (x = First \<and> (y = Tree \<or> y = Fruit \<or> y = Size)) \<or> (x = Tree \<and> y = Fruit)),
    w_final = (\<lambda>_ _. False), w_inheres = (\<lambda>x y. x = Size \<and> y = Tree),
    w_depends = (\<lambda>y x. (x = First \<and> (y = Tree \<or> y = Fruit \<or> y = Size)) \<or> (x = Tree \<and> (y = Fruit \<or> y = Size))) \<rparr>"

end
