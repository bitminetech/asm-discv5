import ImportedProofs.Secp256k1Sign.RecordChangeDeniedRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeTicketRISCV64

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
    {caller call : RegisterMachine}

def earlyTick (tick : Nat) (ep : Bool) :=
  beforeBuilder ep tick + Segment.restore.code.length + 1

def EarlySteps (r : Runtime layout p.ordinary) (tick : Nat) (ep : Bool) (caller call : RegisterMachine)
    (v : CPU) :=
  ∃ k, StatusRun r tick ep caller v k ∧
    InvokeRun r (beforeBuilder ep tick) k (afterSetter ep v) .restore .restore call

theorem Ticket.early_steps
    (d : Ticket l r b m x req sk key live keep buffer actual capacity used)
    (cpu : Running r caller v) (tick : Nat)
    (back : SetterReturn r.initial.pc ep t v)
    (prog : Progress r.initial.pc ep t v x req sk before saved)
    (bad : full x req.writes = true) :
    ∃ call, EarlySteps r tick ep caller call v ∧
      Running r call (toRestore r.initial.pc (afterSetter ep v)) ∧
      Recovery.RestoreTransit layout p r.initial v caller call ep live := by
  obtain ⟨u,path,ready⟩ := cpu.check tick back
  have pos : (afterSetter ep v).pc = r.initial.pc + 138 := by
    rcases prog.2.2.2 with yes|no
    · have := yes.1
      rw [bad] at this
      contradiction
    · exact no.2.1
  obtain ⟨n,steps,start⟩ := ready.restore_native (beforeBuilder ep tick) pos
  have mem := (enter_restore pos).2.2.2.2.2.2.trans prog.2.1
  have frame : Retained live (virtualMemory p caller) (virtualMemory p n) := by
    intro q hq
    have seen := d.provision.assets.seen q hq
    change (n.mem[(p.physical q).toNat]?).getD 0 = (caller.mem[(p.physical q).toNat]?).getD 0
    rw [d.op.save.physical,start.mapped.ram _ seen,cpu.mapped.ram _ seen,mem]
  exact ⟨n,⟨u,path,steps⟩,start,cpu.mapped,frame,start.mapped,d.provision.boundary n start.system start.ram⟩

def EarlyCompletion (d : Ticket l r b m x req sk key live keep buffer actual capacity used)
    (caller : RegisterMachine) (tick : Nat) (t v : CPU)
    (final : RegisterMachine) (f : CPU) (states : Journey CPU) (events : List Copy.RISCV64.Access) :=
  NativeReceipt r x req sk key buffer capacity used final f states ∧
    full x req.writes = true ∧ (states = fullJourney r.initial t v f req.endpoint ∧
      Retained d.provision.backup t.mem.read8 (returnedState f).mem.read8) ∧
    ∃ call, EarlySteps r tick req.endpoint caller call v ∧
      CopyExit r (earlyTick tick req.endpoint) call (afterSetter req.endpoint v) final f events

theorem Ticket.early {events}
    (d : Ticket l r b m x req sk key live keep buffer actual capacity used)
    (save : Saved p r.initial m n snapshot) (prior : Running r n t)
    (path : EarlySteps r tick req.endpoint caller call v)
    (bad : full x req.writes = true)
    (grant : Recovery.Grant layout p r.initial.pc (afterSetter req.endpoint v) call)
    (run : Recovery.Restored p r.initial.pc (afterSetter req.endpoint v) call out events)
    (endState : Running r out (projection layout out (toRestore r.initial.pc (afterSetter req.endpoint v))))
    (post : RolledBack r.initial t (projection layout out (toRestore r.initial.pc (afterSetter req.endpoint v)))
      d.provision.backup x req sk key used)
    (valid : (fullJourney r.initial t v (projection layout out
        (toRestore r.initial.pc (afterSetter req.endpoint v))) req.endpoint).Valid
      (Positioned (addresses r.initial)) req.endpoint (route x req sk)) :
    ∃ final f states, EarlyCompletion d caller tick t v final f states events := by
  have held := d.op.retains save prior.mapped d.provision.assets.seen d.provision.off
  have receipt := post.receipt valid d.op.data d.val d.provision.assets.room
    held d.provision.span d.provision.saved
  obtain ⟨final,steps,done⟩ := endState.finish_native
    (earlyTick tick req.endpoint + events.length) receipt.exit d.provision.exit
  exact ⟨final,_,_,⟨receipt,done⟩,bad,⟨rfl,post.kept⟩,call,path,grant,out,run,rfl,steps⟩

end Discv5.RecordChange.RISCV64
