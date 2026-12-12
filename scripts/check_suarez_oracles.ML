(* Check every matching declaration in the cited theory, including both
   scope_tests and scope_evidence for the first section. *)
local
  fun theory base =
    (case filter (fn n => Long_Name.base_name n = base) (Thy_Info.get_names ()) of
       [name] => Thy_Info.get_theory name
     | _ => error ("Missing or ambiguous theory " ^ base));
  fun declarations [_, _, _, _, _, name, file, _] =
    let
      val thy = theory (Path.explode file |> Path.split_ext |> fst |> Path.file_name);
      val locals = Locale.get_locales thy |> map Long_Name.base_name;
      fun matches (_, (n, _)) =
        let val ns = Long_Name.qualifier n in
          Long_Name.base_name n = Long_Name.base_name name andalso
          (ns = Context.theory_base_name thy orelse member (op =) locals (Long_Name.base_name ns))
        end;
      val qs = Global_Theory.dest_thm_names thy |> filter matches |> map #2;
      val _ = if null qs then error ("Missing " ^ name) else
        if length qs > 1 then writeln (name ^ " " ^ commas (map Thm_Name.print qs)) else ();
    in map (fn q => Global_Theory.get_thm_name thy (q, Position.none)) qs end
    | declarations _ = error "Malformed sections.tsv row";
  val rows = File.read (Path.explode "docs/suarez/sections.tsv") |> split_lines
      |> filter_out (fn s => s = "") |> tl |> map (String.fields (fn c => c = #"\t"));
  val facts = maps declarations rows;
in
  val _ = length rows = 328 orelse error "Unexpected section count";
  val _ = null (Thm_Deps.all_oracles facts) orelse error "Oracle dependency found";
  val _ = writeln ("328 rows, " ^ string_of_int (length facts) ^ " matching Isabelle facts, no oracle dependencies.");
end;
