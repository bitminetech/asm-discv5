import ImportedProofs.Secp256k1Sign.RecordChangeProvisionRISCV64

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

abbrev TailTrace := Sum (List Copy.RISCV64.Access) EmitRecord.RISCV64.Transcript

def CopyExit (r : Runtime layout p.ordinary) (tick : Nat) (k : RegisterMachine)
    (s : CPU) (final : RegisterMachine) (v : CPU) (events : List Copy.RISCV64.Access) :=
  Recovery.Grant layout p r.initial.pc s k ∧
    ∃ out, Recovery.Restored p r.initial.pc s k out events ∧
      v = projection layout out (toRestore r.initial.pc s) ∧
      r.localRun (tick + events.length) out v .exit final

def PublishExit (r : Runtime layout p.ordinary) (b : Bucket.RISCV64.Placement)
    (tick : Nat) (k : RegisterMachine) (s : CPU) (actual : Nat)
    (final : RegisterMachine) (v : CPU) (events : EmitRecord.RISCV64.Transcript)
    (atDone : CPU → Prop) :=
  ∃ (pub : Publication b (r.initial.pc + relative .emit) actual k), ∃ out j,
    pub.Done out events ∧ v = skipRestore (projection layout out s) ∧
    r.localRun (tick + events.length) out (projection layout out s) .done j ∧
    r.localRun (tick + events.length + Segment.done.code.length) j v .exit final ∧ atDone (projection layout out s)

structure NativeReceipt (r : Runtime layout p.ordinary) (x : Input) (req : Request)
    (sk : Vector UInt8 32) (key : Fn) (buffer : Address) (capacity used : Nat)
    (final : RegisterMachine) (v : CPU) (states : Journey CPU) : Prop where
  receipt : Receipt r.initial v states x req sk key buffer capacity used
  native : Running r final (returnedState v)

def restoreTick (tick : Nat) :=
  tick + Segment.status.code.length + Segment.decrement.code.length + Segment.restore.code.length + 1

def emitTick (tick : Nat) :=
  tick + Segment.status.code.length + Segment.emit.code.length + 1

def Settled (r : Runtime layout p.ordinary) (b : Bucket.RISCV64.Placement) (t w y : CPU)
    (last : RegisterMachine) (tick : Nat)
    (x : Input) (req : Request) (sk : Vector UInt8 32) (key : Fn)
    (buffer : Address) (actual capacity used : Nat) (final : RegisterMachine) (v : CPU)
    (states : Journey CPU) (tail : TailTrace) :=
  NativeReceipt r x req sk key buffer capacity used final v states ∧
    let q := RecordBuild.RISCV64.exitState y
    match tail with
    | .inl events => route x req sk = .failed ∧ ∃ k, FailureRun r tick last k q ∧
        CopyExit r (restoreTick tick) k (unbuild q) final v events ∧
        states = journey r.initial t w q (unbuild q) r.initial v req.endpoint
    | .inr events => route x req sk = .published ∧ ∃ k, SuccessRun r tick last k q ∧
        PublishExit r b (emitTick tick) k (publishCall r.initial.pc y) actual final v events
          (fun u => states = journey r.initial t w q r.initial u v req.endpoint)

variable {e : a.Environment} {tick : Nat} {snapshot : List Copy.RISCV64.Access}
    {y : CPU} {last : RegisterMachine} {tr : List Access}

theorem AtBuild.restore_grant
    (h : AtBuild r.initial t w x req a live keep)
    (run : SignedRun r.initial w x req a capacity used e tick y last tr)
    (res : ReturnResources r b m n t x req a.key key live keep buffer actual capacity used snapshot)
    (cpu : Running r k (toRestore r.initial.pc (unbuild (RecordBuild.RISCV64.exitState y))))
    (failed : route x req a.key = .failed) :
    let s := unbuild (RecordBuild.RISCV64.exitState y)
    Recovery.Failed r.initial s x req a.key ∧ Recovery.Grant layout p r.initial.pc s k := by
  let d := res.provision
  obtain ⟨bad,grant,_⟩ := h.failed run d.fallback d.assets.held d.off cpu.mapped
    (d.boundary k cpu.system cpu.ram) failed
  exact ⟨bad,grant⟩

theorem AtBuild.reverted {events}
    (h : AtBuild r.initial t w x req a live keep)
    (run : SignedRun r.initial w x req a capacity used e tick y last tr)
    (res : ReturnResources r b m n t x req a.key key live keep buffer actual capacity used snapshot)
    (cpu : Running r k (toRestore r.initial.pc (unbuild (RecordBuild.RISCV64.exitState y))))
    (failed : route x req a.key = .failed)
    (path : FailureRun r (tick + budget l (Change.next x req.writes)) last k (RecordBuild.RISCV64.exitState y))
    (restored : Recovery.Restored p r.initial.pc (unbuild (RecordBuild.RISCV64.exitState y)) k out events) :
    ∃ final v states,
      Settled r b t w y last (tick + budget l (Change.next x req.writes)) x req a.key key
        buffer actual capacity used final v states (.inl events) ∧
      Retained (fun q => res.provision.backup q ∧ res.provision.stackFrame q)
        t.mem.read8 (returnedState v).mem.read8 := by
  let d := res.provision
  obtain ⟨bad,grant⟩ := h.restore_grant run res cpu failed
  have endState := d.restore_native cpu bad grant restored
  obtain ⟨post,valid⟩ := h.rolled run d.fullLoan d.sub res.save d.fallback d.assets.held d.off
    cpu.mapped (d.boundary _ cpu.system cpu.ram) res.mapped endState.mapped endState.gp endState.tp
    failed res.val restored
  have receipt := post.receipt valid res.original res.val d.assets.room res.first d.span d.saved
  obtain ⟨final,steps,done⟩ := endState.finish_native
    (restoreTick (tick + budget l (Change.next x req.writes)) + events.length) receipt.exit d.exit
  exact ⟨final,_,_,⟨⟨receipt,done⟩,failed,k,path,⟨grant,out,restored,rfl,steps⟩,rfl⟩,
    post.kept.restrict (fun _ hit => hit.1)⟩

end Discv5.RecordChange.RISCV64
