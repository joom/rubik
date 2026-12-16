(** * The program for the browser

    The same program as [Extract.v], except that it builds its pruning tables
    when the page loads. A baked table is tied to the integer sizes of the
    machine that baked it, which are not WebAssembly's, and would add megabytes
    to the download. *)

From Crane Require Import Mapping.Std Mapping.NatInt Mapping.Real Monads.ITree.
From Crane Require Extraction.
From Stdlib Require Import BinPos.
From Rubik Require Import Native.App.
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

Set Crane Extraction Output Directory ".".
Crane Extraction "rubik_web" main.
