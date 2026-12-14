import ImportedProofs.Discv5ENRDecode.X86LeafSchedule
import ImportedProofs.Discv5ENRDecode.X86HeaderEntry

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
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Crypto.Baseline (BorrowScope KeepsBorrowed)
open Crypto.X86_64 (Environment)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

namespace WriteHeader
open Discv5.RLPHeader.X86_64 (instructions observe outputOperand)

theorem header_step {s : Cpu} {op : Instr} {outer : BorrowScope} {actual : Mem}
    (member : op ∈ instructions) (live : s.ms = none)
    (reads : ∀ p, (observe op s).read = some p → ∀ i < 8, outer.protected (p + BitVec.ofNat 64 i))
    (agree : KeepsBorrowed outer s.mem.read actual.read) :
    Matched outer (step op s) (step op {s with mem := actual}) := by
  rcases s with ⟨regs, ip, flags, mem, fs, gs, xmm, mxcsr, mmx, oracle, ms⟩
  change ms = none at live
  subst ms
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact borrowed_return rfl (reads _ rfl) agree
    | (simp only [step, Cpu.stopped, Op.lockIllegal]
       exact ⟨rfl, agree⟩)
    | (simp [step, Cpu.stopped, Op.lockIllegal, Cpu.setRipChecked]
       split <;> (try split) <;> exact ⟨rfl, agree⟩)
    | (simp [step, Cpu.stopped, Op.lockIllegal, Cpu.getReg, Regs.get]
       split <;> exact ⟨rfl, agree⟩)
    | (simp [step, Cpu.stopped, Op.lockIllegal, bitScanStep, (show bitcntEncodable .bsr .q = true from rfl), Cpu.undefBit,
         Cpu.readOperand, Cpu.getReg, Regs.get]
       split <;> exact ⟨rfl, agree⟩)
    | (simp [step, Cpu.stopped, Op.lockIllegal, outputOperand, Cpu.writeOperand, Cpu.writeMem,
         Ea.addr, Ea.offset, Regs.get, Mem.writeSize, Size.bytes, Mem.writeN]
       exact ⟨rfl, write_borrowed agree _ _⟩)

end WriteHeader

end Discv5.ENRDecode.X86_64
