import ImportedProofs.Discv5ENRDecode.X86PublicRegs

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

theorem parent_split (xs ys : List Instr) (s : Cpu) :
    parentTrace (xs ++ ys) s = parentTrace xs s ++ parentTrace ys (execute xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    rw [List.cons_append, parentTrace, parentTrace, List.cons_append, ih]
    rfl

end Discv5.ENRDecode.X86_64
