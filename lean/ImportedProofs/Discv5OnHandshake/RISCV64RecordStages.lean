import ImportedProofs.Discv5OnHandshake.RISCV64RecordScan

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.Reference (ByteList)
open Discv5.IDVerify.RISCV64 (peerWindow peerWindow_length peerWindow_append)

set_option maxRecDepth 38000
set_option maxHeartbeats 3600000

variable {s t u v : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start mid out : RegisterMachine}
  {env : Nat → Option (PeerWrite layout ram)} {tick : Nat}
  {groups : List (List Access)} {i n : Nat} {stop base : Addr} {es : List Access}
  {peers : List (Option (PeerWrite layout ram))}

open Discv5.Imported.Secp256k1PointAffine.RISCV64 (UserPeerTrace)

private theorem op_pc (op : Crypto.X25519.Invert.RISCV64.Op) (s : CPU) :
    Access.fetch s.pc op.width ∈ op.accesses s := by
  cases op with
  | shiftRight => exact List.mem_cons_self
  | core a =>
    cases a <;> try exact List.mem_cons_self
    next b =>
      cases b <;> try exact List.mem_cons_self
      next c =>
        cases c <;> exact List.mem_cons_self

theorem user_retired {instructions}
    (path : UserPeerTrace layout ram m peers groups instructions out)
    (idle : Quiet peers)
    (safe : Covered (· ≠ stop) (groups.flatten.flatMap nativeObservation)) :
    Retired stop m groups.length out := by
  induction path with
  | nil => exact .nil
  | cons s op view _ _ _ _ _ _ step _ _ _ _ ih =>
    obtain ⟨rfl,quiet⟩ := idle.tail
    rw [List.flatten_cons,List.flatMap_append] at safe
    refine .cons ?_ step (ih quiet safe.split.2)
    have code : Covered (· ≠ stop) (fetchGranules s.pc op.width) :=
      fun e he => safe.split.1 e (List.mem_flatMap.mpr ⟨_,op_pc op s,he⟩)
    exact fun bad => code.pc (Option.some.inj (view.regs.pc.symm.trans bad))

theorem Chain.retired_plain {tr : Trace}
    (path : Chain layout ram linked env tick m tr out)
    (idle : ∀ k, env k = none) (safe : tr.inside linked (· ≠ stop))
    (plain : tr.withoutHash = true) : Retired stop m tr.steps out := by
  induction path with
  | scan run => exact run.retired (.window idle) safe
  | zero run _ =>
    obtain ⟨_,_,entry,_,_,_,_,_,steps⟩ := run
    have done := retired_zero (stop := stop) entry (.refl _) steps (.window idle)
      (fun e he => (safe e he).1)
    rw [peerWindow_length] at done
    exact done
  | header run _ _ =>
    have done := retired_header (stop := stop) run.entry (.refl _) run.path (.window idle)
      (fun e he => (safe e he).1)
    rw [peerWindow_length] at done
    exact done
  | parse run _ => exact run.retired (.window idle) safe
  | hash => cases plain
  | point run | verify run =>
    obtain ⟨_,_,pre,body,post,eq,a,_,b,first,child,last⟩ := run.run
    have quiet : Quiet (pre ++ body ++ post) := eq ▸ Quiet.window idle
    obtain ⟨_,proof⟩ := child.trace
    obtain ⟨one,two,three⟩ := safe
    have start := first.retired quiet.split.1.split.1 one
    have core := user_retired proof quiet.split.1.split.2 two
    have finish := last.retired quiet.split.2 three
    rw [a] at start
    rw [b] at finish
    exact (start.append core).append finish
  | join _ _ ih jh =>
    rw [Trace.withoutHash,Bool.and_eq_true] at plain
    exact (ih safe.1 plain.1).append (jh safe.2 plain.2)

end Discv5.ENRDecode.RISCV64
