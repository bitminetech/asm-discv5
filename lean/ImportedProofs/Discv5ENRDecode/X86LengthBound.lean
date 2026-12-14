import ImportedProofs.Discv5ENRDecode.X86Block

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)


open Crypto.X86_64 (Event)

def Limited (limit : Nat) {α : Type} (f : Crypto.X86_64.Linked.Family α)
    (a : Authority) (s : Cpu) (events : List Event) (t : Cpu) : Prop :=
  LinkedReplay f a s events t ∧ events.length ≤ limit

/-- Count instructions from the checked block lists. The remaining variables
    are the lengths of the preceding segments and the unvisited key bytes. -/
macro "count_steps" : tactic =>
  `(tactic| (try simp only [List.length_append, Crypto.P256.PointLoad.X86_64.parent_trace_length,
                  Block.ops, List.length_cons, List.length_nil])
             <;> omega)

end Discv5.ENRDecode.X86_64
