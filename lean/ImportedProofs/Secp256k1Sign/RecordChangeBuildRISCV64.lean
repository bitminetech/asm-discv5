import ImportedProofs.Secp256k1Sign.RecordChangeStart
import ImportedProofs.Secp256k1Sign.RecordChangeAdjustRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangePairRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeCallRISCV64

namespace Discv5.RecordChange.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild (stateAt Input)
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.RISCV64 (execute NestedBuild statePtr)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000
attribute [local irreducible] execute

def toBuild (base : Addr) (s : CPU) :=
  entryState .build base ((⟨.add 10 0 18,2⟩ : Instruction).step s)

theorem enter_build (s : CPU) (base : Addr) (pc : s.pc = base + 112) :
    let t := toBuild base s
    t.pc = base + relative .build ∧ t.reg 1 = base + 118 ∧
    t.reg 10 = s.reg 18 ∧ t.reg 2 = s.reg 2 ∧ t.mem = s.mem := by
  simp (config := {decide := true}) [toBuild,entryState,Instruction.step,CPU.reg,CPU.put,
    CPU.advance,pc,BitVec.add_assoc]

variable {x : Input} {req : Request} {sk : Vector UInt8 32} {before saved : StateBytes}
    {source current : ReadByte} {s : CPU} {base : Addr}

theorem start_build (pc : s.pc = base + 102)
    (accepted : Accepted x req sk before saved source current (s.reg 18))
    (stable : Same (stateAt s.mem (s.reg 18)) (window current (s.reg 18))) :
    let t := toBuild base (execute (adjust true) s)
    t.pc = base + relative .build ∧ t.reg 1 = base + 118 ∧
    t.reg 10 = s.reg 18 ∧ t.reg 2 = s.reg 2 ∧
    BuildStart x req sk before saved t.mem (t.reg 10) := by
  obtain ⟨ip,_,regs⟩ := adjust_effect true s
  have nextPC : (execute (adjust true) s).pc = base + 112 := by
    rw [ip,pc,BitVec.add_assoc];rfl
  obtain ⟨target,back,arg,stack,mem⟩ := enter_build _ _ nextPC
  have ptr := arg.trans (regs 18 (by decide))
  refine ⟨target,back,ptr,stack.trans (regs 2 (by decide)),?_⟩
  rw [mem,ptr]
  exact accepted.start stable (adjust_bytes true s x.seq (accepted.sequence stable))

theorem build_journal {l layout p}
    (c : NestedBuild l layout p (RecordBuild.Change.next x req.writes))
    (h : BuildStart x req c.key before saved c.cpu.mem (statePtr c.cpu)) :
    Journal (req := req) c before saved := ⟨h.seq,h.backup,h.staged⟩

end Discv5.RecordChange.RISCV64
