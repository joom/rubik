(** * The desktop program *)

From Crane Require Import Mapping.Std Mapping.NatInt Mapping.Real Monads.ITree.
From Crane Require Extraction.
From Stdlib Require Import BinPos.
From Rubik Require Import Search.Tables Native.App.
(** A mapping is in force only where its module is imported. *)
From Rubik Require Import Native.Mappings Native.Bindings.Raylib
  Native.Bindings.Job Native.Bindings.Proc.
Crane Check Mapping positive Selects wide_positive_mapping.

(** Recursion becomes loops, and a list or a table is one pointer to a shared
    block. A constant such as a pruning table is then never reference counted,
    so the search and its worker thread read it for free. [NonAtomicRc] would
    not be sound here: the solver runs on a thread of its own. *)
Set Crane Loopify.
Set Crane SharedVariant.

(** Run the breadth-first searches now and put their six tables in the program
    as data, rather than repeating them at every launch. Rereading a table also
    lays it out compactly, which makes the search itself faster. This compiles
    and runs C++, so the [clang++] on the path must be able to build it. *)
Crane Bake Tables.twist_table Tables.flip_table Tables.slice_table
  Tables.cornerperm_table Tables.udperm_table Tables.sliceperm_table.

Set Crane Extraction Output Directory ".".
(** [main] is the whole program: extraction emits the C++ entry point from it,
    so the executable is the generated file and nothing else. *)
Crane Extraction "rubik" main.
