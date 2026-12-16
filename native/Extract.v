(** Lists stay Crane's persistent cons lists. Mapping them to [std::deque]
    makes every cons copy the whole list, which turns building the solver's
    pruning tables from milliseconds into minutes. *)
From Crane Require Import Mapping.Std Mapping.NatInt Mapping.Real Monads.ITree.
From Crane Require Import Mapping.Descriptor Mapping.Cpp.
From Crane Require Mapping.ZIntDefs.
From Crane Require Extraction.
From Corelib Require PrimString.
Import PrimString.PStringNotations.
From Stdlib Require Import BinPos List.
Import ListNotations Crane.Cpp.
From Rubik Require Import Cube.Sticker Native.App.
(** A mapping is in force only where its module is imported. *)
From Rubik Require Import Native.Bindings.Raylib Native.Bindings.Job
  Native.Bindings.Proc.
Local Open Scope pstring_scope.

(** Triples become value arrays, so solver snapshots share no reference counts
    across threads. *)
#[export] Instance triple_mapping (A : Type) : TypeMapping (triple A) :=
  {| type_headers := ["array"];
     type_cpp := Apply "std::array" [TypeArg (StoredComponent "entry"); ValueArg "3"];
     type_components := [{| component_name := "entry"; component_type := KnownType A |}];
     type_copy := CopyComponents ["entry"];
     type_access := ReadOnlyValue ReadByConstReference;
     type_views := NoViews (triple A);
     type_interface :=
       AlgebraicInterface
         [{| ctor_source := Ref (@Triple A);
             ctor_build := Expr "std::array<%stored(entry), 3>{%a0, %a1, %a2}";
             ctor_view :=
               Some {| view_requirement := CanonicalObservation;
                       case_test := "true";
                       case_fields :=
                         [(0, CanonicalBorrowProjection "%scrut[0]");
                          (1, CanonicalBorrowProjection "%scrut[1]");
                          (2, CanonicalBorrowProjection "%scrut[2]")] |} |}];
     type_model := Structural;
     type_lifetime := NativeRAII;
     type_release := OrdinaryRelease;
     type_numerals := None |}.

(** Table indices are binary numbers, so a lookup is a walk down the bits
    rather than arithmetic on a machine word. Crane's own mapping sends
    [positive] to a 32-bit unsigned int; the edge-placement indices need
    thirty-three bits, so it is a 64-bit one here. Crane refuses two mappings of
    one type, so [Mapping.ZInt], which brings the narrow one, is not imported;
    [Z], which only real literals use, is mapped below. *)
#[export] Instance wide_positive_mapping : TypeMapping positive :=
  {| type_headers := ["cstdint"];
     type_cpp := Int U64;
     type_components := [];
     type_copy := BitCopy;
     type_access := ReadOnlyValue ReadByValue;
     type_views := NoViews positive;
     type_interface :=
       AlgebraicInterface
         [{| ctor_source := Ref xH;
             ctor_build := Expr "UINT64_C(1)";
             ctor_view :=
               Some {| view_requirement := PreferredObservation;
                       case_test := "%scrut == 1";
                       case_fields := [] |} |};
          {| ctor_source := Ref xI;
             ctor_build := Expr "(2 * %a0 + 1)";
             ctor_view :=
               Some {| view_requirement := PreferredObservation;
                       case_test := "%scrut % 2 != 0";
                       case_fields := [(0, OwnedProjection "%scrut / 2")] |} |};
          {| ctor_source := Ref xO;
             ctor_build := Expr "(2 * %a0)";
             ctor_view :=
               Some {| view_requirement := PreferredObservation;
                       case_test := "%scrut % 2 == 0";
                       case_fields := [(0, OwnedProjection "%scrut / 2")] |} |}];
     type_model := Structural;
     type_lifetime := NativeRAII;
     type_release := OrdinaryRelease;
     type_numerals :=
       Some {| numeral_cases :=
                 [{| numeral_constructor := Ref xI; numeral_action := NumeralDoublePlusOne 0 |};
                  {| numeral_constructor := Ref xO; numeral_action := NumeralDouble 0 |};
                  {| numeral_constructor := Ref xH; numeral_action := NumeralOne |}];
               numeral_emitter := IntegerToken "UINT64_C(" ")";
               numeral_converters := [] |} |}.
#[export] Instance z_mapping : TypeMapping BinNums.Z := ZIntDefs.z_mapping.
Crane Check Mapping positive Selects wide_positive_mapping.

Set Crane Loopify.
Set Crane Extraction Output Directory ".".
(** [main] is the whole program: extraction emits the C++ entry point from it,
    so the executable is the generated file and nothing else. *)
Crane Extraction "rubik" main.
