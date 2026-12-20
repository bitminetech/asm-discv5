import ImportedProofs.Secp256k1Sign.RecordChangeStart
import ImportedProofs.Secp256k1Sign.RecordChangeAdjustARM64
import ImportedProofs.Secp256k1Sign.RecordChangePairARM64

namespace Discv5.RecordChange.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.IDVerify.ARM64 (move_effect)
open Discv5.RecordBuild (stateAt Input)
open Discv5.RecordBuild.Change
open Discv5.Baseline (Address)

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000
attribute [local irreducible] runDecoded

def toBuild (s : State) := runDecoded [branch .build] (runDecoded [mov .x0 .x20] s)

theorem enter_build (s : State) (base : Address) (pc : s.pc = base + 132) :
    let t := toBuild s
    t.pc = base - BitVec.ofNat 64 (distance .build) ∧ t.readReg64 .lr = base + 140 ∧
    t.readReg64 .x0 = s.readReg64 .x20 ∧ t.sp = s.sp ∧ t.status = s.status ∧ t.mem = s.mem := by
  have move : runDecoded [mov .x0 .x20] s =
      (s.writeReg64 .x0 (s.readReg64 .x20)).advancePC := move_effect s 0 20
  have atSite : (runDecoded [mov .x0 .x20] s).pc = base + BitVec.ofNat 64 (site .build) := by
    rw [move]
    change s.pc + 4 = _
    rw [pc,BitVec.add_assoc];rfl
  rw [toBuild,call_effect .build base _ atSite,move]
  simp [State.setPC,State.advancePC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,
    pc,BitVec.add_assoc]

variable {x : Input} {req : Request} {sk : Vector UInt8 32} {before saved : StateBytes}
    {source current : ReadByte} {s : State} {base : Address}

theorem start_build (pc : s.pc = base + 120)
    (read : s.mem.canRead (s.readReg64 .x20 + 104) 8 = true)
    (write : s.mem.canWrite (s.readReg64 .x20 + 104) 8 = true)
    (accepted : Accepted x req sk before saved source current (s.readReg64 .x20))
    (stable : Same (stateAt s.mem (s.readReg64 .x20)) (window current (s.readReg64 .x20))) :
    let t := toBuild (runDecoded (adjust (op true)) s)
    t.pc = base - BitVec.ofNat 64 (distance .build) ∧ t.readReg64 .lr = base + 140 ∧
    t.readReg64 .x0 = s.readReg64 .x20 ∧ t.sp = s.sp ∧ t.status = s.status ∧
    BuildStart x req sk before saved t.mem (t.readReg64 .x0) := by
  obtain ⟨ip,live,sp,_,regs⟩ := adjust_effect true read write
  have nextPC : (runDecoded (adjust (op true)) s).pc = base + 132 := by
    rw [ip,pc,BitVec.add_assoc];rfl
  obtain ⟨target,back,arg,stack,ok,mem⟩ := enter_build _ _ nextPC
  have ptr := arg.trans (regs 20 (by decide))
  refine ⟨target,back,ptr,stack.trans sp,ok.trans live,?_⟩
  rw [mem,ptr]
  exact accepted.start stable (adjust_bytes true read write x.seq (accepted.sequence stable))

open Discv5.RecordBuild.ARM64 (NestedBuild statePtr)

theorem build_journal {l} (c : NestedBuild l base (RecordBuild.Change.next x req.writes))
    (h : BuildStart x req c.key before saved c.cpu.mem (statePtr c.cpu)) :
    Journal (req := req) c before saved := ⟨h.seq,h.backup,h.staged⟩

end Discv5.RecordChange.ARM64
