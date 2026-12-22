import Equal.Discv5RecordChangeRISCV64
import ImportedProofs.Secp256k1Sign.StepPacketResumeRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
open LeanRV64D Crypto.RISCV64
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (TranslatedMemory)

set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference RecordBuild.signature Change.wire

variable {l : LinkLayout} {layout : TranslatedMemory} {p : Placement} {x : Input} {req : Request}
    {capacity used : Nat} {before saved : StateBytes}

open Discv5.Reseed.RISCV64 (VirtualState NativeEffects)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Crypto.RISCV64.SailPort
variable {parent : Address} {s : CPU}

variable {t w : CPU} {sk : Vector UInt8 32} {live keep : Address → Prop}
    {event : EntrySet.Entry} {b : Bucket.RISCV64.Placement} {m n k out : RegisterMachine}

variable {u z v : CPU} {more also : Address → Prop}
    {a child : NestedBuild l layout p (Change.next x req.writes)}

open Crypto.Baseline (BorrowScope)
variable {r : Runtime layout p.ordinary} {scope : BorrowScope}

open Discv5.Copy.RISCV64 (virtualMemory LinuxBoundary codeRegion)
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
variable {buffer : Address} {actual : Nat} {key alt : Fn} {stack : Address → Prop}

variable {snapshot : List Copy.RISCV64.Access} {tick : Nat} {ep : Bool}
    {caller call : RegisterMachine} {event : EntrySet.Entry}

structure StepByte (d : Ticket l r b m x req sk key live keep buffer actual capacity used)
    (q : Address) : Prop where
  saved : live q
  recovery : d.provision.backup q
  publish : d.provision.stackFrame q

theorem Transaction.step_frame
    {d : Ticket l r b m x req sk key live keep buffer actual capacity used}
    {final f states calls} (h : Transaction d final f states calls)
    {q : Address} (loan : StepByte d q) :
    (returnedState f).mem.read8 q = r.initial.mem.read8 q := by
  obtain ⟨_,_,n,out,t,v,save,_,before,_,_,rest⟩ := h
  have start := d.op.retains save before.mapped d.provision.assets.seen d.provision.off
  refine Eq.trans ?_ (start q loan.saved)
  cases path : calls.signing with
  | some tr =>
    rw [path] at rest
    exact rest.2.1.2 q ⟨loan.recovery,loan.publish⟩
  | none =>
    rw [path] at rest
    obtain ⟨_,_,_,_,⟨_,kept⟩,_⟩ := rest
    exact kept q loan.recovery

end Discv5.RecordChange.RISCV64
