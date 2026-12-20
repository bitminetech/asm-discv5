import ImportedProofs.Secp256k1Sign.RecordChangeIssuedARM64
import ImportedProofs.Secp256k1Sign.RecordChangeJourneyARM64


namespace Discv5.RecordChange.ARM64

open Arm64
open Discv5.Baseline (Address)
open Discv5.EmitRecord.ARM64
open Discv5.RecordBuild (Input stateAt)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {actual : Nat} {s u : State}

variable {initial second : State} {x : Input} {req : Request}
    {sk other : Vector UInt8 32} {key alt : Fn} {buffer : Address} {used : Nat}
    {a : Publication actual s} {b : Publication actual u}

open Crypto.ARM64.Imported

structure Closing (initial v : State) : Prop where
  pc : v.pc = initial.pc + 184
  stack : v.sp = initial.sp - 96
  live : v.status = .Running

def skipRestore (t : State) := runDecoded [.b 32] t

theorem Issued.closing {t tr}
    (h : Issued actual initial s x req sk key buffer used a) (done : a.Done t tr) :
    t.pc = initial.pc + 152 ∧ t.sp = initial.sp - 96 ∧
    Closing initial (skipRestore t) ∧ (skipRestore t).mem = t.mem := by
  obtain ⟨live,ip,sp,_⟩ := _root_.ARM64.discv5_emit_record.equal.abi _ _ _ _ a.entry done.1
  have back := ip.trans h.back
  have stack := sp.trans h.stack
  refine ⟨back,stack,⟨?_,stack,live⟩,rfl⟩
  change t.pc + 32 = _
  rw [back,BitVec.add_assoc];rfl

variable {r v : State}

theorem Recovery.Restored.closing {tr}
    (bad : Recovery.Failed initial r x req sk)
    (run : Recovery.Restored initial.pc r v tr) :
    Closing initial v := by
  obtain ⟨_,_,_,_,_,sp,live,_⟩ := enter_restore bad.ip
  exact ⟨run.2.1,(congrArg State.sp run.2.2.1).trans (sp.trans bad.stack),
    (congrArg State.status run.2.2.1).trans (live.trans bad.running)⟩

theorem Closing.finish (h : Closing initial v)
    (saved : StackSaved initial v) (access : BlockAccess v .exit) :
    Positioned (addresses initial) x req sk v .exit ∧
    RecordBuild.ARM64.Returned initial (runDecoded leave v) ∧ (runDecoded leave v).mem = v.mem := by
  have slots : v.spAligned = true ∧
      ∀ i : Fin 12, v.mem.canRead (v.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := access
  exact ⟨exit_position h.pc h.stack saved access,
    finish_frame saved h.stack h.live (by simpa [State.spAligned] using slots.1) slots.2⟩

end Discv5.RecordChange.ARM64
