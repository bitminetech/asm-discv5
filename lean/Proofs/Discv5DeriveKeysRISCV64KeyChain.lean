import Proofs.Discv5DeriveKeysRISCV64KeyDecode

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.RISCV64.Linked (Images Loaded Replay)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.Keccak256 (byteLength DecodedBytes CodeLoaded)
open Crypto.ARM64.Imported (address_reconstruct allPerm_true_iff)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxHeartbeats 4500000
set_option maxRecDepth 40000

variable {base : Addr} {s t u v : CPU} {op : Op} {off : Nat} {bytes : List (Array UInt8)}

open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

inductive Certified : CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : Certified s [] s
  | cons {s t : CPU} {es : List (List Access)} (op : KeyOp)
      (can : CanRun s op) (permit : (op.accesses s).all (Access.permitted s.mem) = true)
      (rest : Certified (op.step s) es t) : Certified s (op.accesses s :: es) t

variable {es fs : List (List Access)}

theorem Certified.append (left : Certified s es t) (right : Certified t fs u) :
    Certified s (es ++ fs) u := by
  induction left with
  | nil => exact right
  | cons op can permit _ ih => exact .cons op can permit (ih right)

private theorem certified_replay {I : Type} {family : Images I}
    (trace : Replay family t es u) (prog : Progress s t)
    (ready : ∀ {v : CPU} {r : I} {op : Op}, Progress s v →
      family.fetch r v = some op → CanRun v (.core op)) : Certified t es u := by
  induction trace with
  | nil => exact .nil _
  | @step t u r op tail fetched permit _ ih =>
    have next := prog.advance (Replay.step (images := family) (r := r) fetched permit (.nil _))
    exact .cons (.core op) (ready prog fetched) permit (ih next)

theorem Path.certified (path : Path s.pc t es u) (h : Resources s) (prog : Progress s t)
    (padding : s.mem.canExec s.pc (byteLength instructions + 2) = true) :
    Certified t es u := by
  generalize eq : s.pc = base at path
  induction path with
  | main trace =>
    subst base
    exact certified_replay trace prog (fun p f => main_can_run h p padding f)
  | chunk trace slice =>
    subst base
    apply certified_replay trace prog
    intro v r op p f
    exact slice.section.canRun (slice.loaded p.wrapper) f p.wrapper
      ((allPerm_eq_of_perm p.perm (·.x) _ _).trans padding)
  | tag grant => exact .cons orTag grant.canRun grant.allowed (.nil _)
  | append left _ ih jh =>
    have progress : Progress s _ := (eq ▸ left : Path s.pc _ _ _).progress prog
    exact (ih prog).append (jh progress)


end Discv5.Imported.Secp256k1ECDH.RISCV64
