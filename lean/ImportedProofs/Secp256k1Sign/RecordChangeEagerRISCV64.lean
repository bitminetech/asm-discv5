import ImportedProofs.Secp256k1Sign.RecordChangeMotionRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.RecordBuild
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
open LeanRV64D Crypto.RISCV64
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (TranslatedMemory)

set_option maxRecDepth 44000
set_option maxHeartbeats 350000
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

open Discv5.Reseed.RISCV64 (KeepsEager projection_eager step_eager)

noncomputable def setterProjection (layout : TranslatedMemory) (s : CPU) (n out : RegisterMachine)
    (c : Call) (ops : List Instruction) :=
  let t := projection layout n (saveCall s)
  projection layout out (entryState c s.pc (applyArgs ops (applyArgs selectEvent t)))

theorem setter_eager (layout : TranslatedMemory) (s : CPU) (n out : RegisterMachine)
    (c : Call) (ops : List Instruction) :
    KeepsEager s.mem (setterProjection layout s n out c ops).mem := by
  have opening : KeepsEager s.mem (saveCall s).mem := by
    rw [show (saveCall s).mem = (openedState s).mem by simp [saveCall,entryState,CPU.put]]
    exact args_eager prepare s
  have snap := opening.trans (projection_eager layout n (saveCall s).mem)
  let t := projection layout n (saveCall s)
  have rew (u : CPU) : (projection layout out (entryState c s.pc u)).mem = (projection layout out u).mem := by
    simp only [projection,entryState,CPU.put]
  unfold setterProjection
  dsimp only
  rw [rew]
  exact ((snap.trans (args_eager selectEvent t)).trans
    (args_eager ops (applyArgs selectEvent t))).trans (projection_eager layout out (applyArgs ops (applyArgs selectEvent t)).mem)

theorem PreparedCall.eager (h : PreparedCall s t w x req sk live keep)
    (old : KeepsEager s.mem w.mem) :
    KeepsEager s.mem (signingCall s.pc (afterSetter req.endpoint w)).mem := by
  let a := afterSetter req.endpoint w
  have counted : KeepsEager a.mem (signingCall s.pc a).mem :=
    by
      have addr := (enter_build _ s.pc (show (execute (adjust true) a).pc = s.pc + 112 from by
        rw [(adjust_effect true a).1]
        have ip : a.pc = s.pc + 102 := by
          rcases h.progress.2.2.2 with path | path
          · exact path.2.1
          · exact False.elim (by have := h.reach.data.room;rw [path.1] at this;contradiction)
        rw [ip,BitVec.add_assoc];rfl)).2.2.2.2
      rw [signingCall,addr,(adjust_effect true a).2.1]
      exact Discv5.Reseed.RISCV64.store_eager .double _ _ _
  exact (show KeepsEager s.mem a.mem from by rw [show a.mem = w.mem from h.progress.2.1];exact old).trans counted

end Discv5.RecordChange.RISCV64
