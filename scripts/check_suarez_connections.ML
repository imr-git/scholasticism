(* Run from the project root after "isabelle build -b -D isabelle":
   isabelle process -d isabelle -l Suarez -f scripts/check_suarez_connections.ML

   Thm_Deps exposes the first named facts in Isabelle's internal derivation
   graph. Compare their proof identities with the original source declaration. *)

local
  fun table name =
    File.read (Path.explode ("docs/suarez/" ^ name)) |> split_lines
    |> filter_out (fn line => line = "") |> tl
    |> map (String.fields (fn c => c = #"\t"));

  val section_theories =
    table "sections.tsv"
    |> map (fn [dm, section, id, _, _, _, file, _] =>
           (id, (dm, section, Path.explode file |> Path.split_ext |> fst |> Path.file_name))
         | _ => error "Malformed sections.tsv row")
    |> Symtab.make;

  fun project_theory base =
    (case filter (fn n => Long_Name.base_name n = base) (Thy_Info.get_names ()) of
       [name] => Thy_Info.get_theory name
     | _ => error ("Missing or ambiguous loaded theory " ^ quote base));

  (* An interpretation exports additional facts with the same basename.
     Resolve the original global or locale declaration in the indicated theory. *)
  fun declaration thy base =
    let
      val matches = Global_Theory.dest_thm_names thy
        |> filter (fn (_, (name, _)) => Long_Name.base_name name = base);
      val locales = Locale.get_locales thy |> map Long_Name.base_name;
      fun declared (_, (name, _)) =
        let val space = Long_Name.qualifier name
        in space = Context.theory_base_name thy orelse member (op =) locales (Long_Name.base_name space) end;
    in
      (case filter declared matches of
         [entry] => entry
       | _ => error ("Missing or ambiguous theorem " ^ quote base ^ " in " ^
           Context.theory_base_name thy ^ " (" ^ commas (map (Thm_Name.print o #2) matches) ^ ")"))
    end;

  fun check [dm, section, id, source, application, theory_name] =
    let
      val (d, s, source_theory) =
        (case Symtab.lookup section_theories id of
           SOME entry => entry
         | NONE => error ("Unknown edition ID " ^ id));
      val _ = (dm, section) = (d, s) orelse error ("Wrong section for edition ID " ^ id);
      val thy = project_theory theory_name;
      val source_base = Long_Name.base_name source;
      val (source_id, source_name) = declaration (project_theory source_theory) source_base;
      val (_, application_name) = declaration thy (Long_Name.base_name application);
      val proof = Global_Theory.get_thm_name thy (application_name, Position.none);
      val deps = Thm_Deps.thm_deps thy [proof];
      val _ = exists (fn (id, _) => id = source_id) deps orelse
        error ("No direct named derivation dependency from " ^ Thm_Name.print application_name ^
          " to " ^ Thm_Name.print source_name);
    in () end
    | check _ = error "Malformed connections.tsv row";

  val rows = table "connections.tsv";
  fun audit row =
    (case Exn.capture check row of
       Exn.Res () => NONE
     | Exn.Exn exn => SOME ("DM " ^ commas (take 2 row) ^ " / " ^ Runtime.exn_message exn));
  val failures = map_filter audit rows;
  val _ = null failures orelse error (cat_lines failures);
  val _ = map hd rows = map string_of_int (1 upto 54) orelse
    error ("Verified " ^ string_of_int (length rows) ^
      " available derivation links; expected one row for each of the 54 disputations in order");
in
  val _ = writeln "Verified 54 direct source-to-application links in Isabelle's named proof dependencies.";
end;
