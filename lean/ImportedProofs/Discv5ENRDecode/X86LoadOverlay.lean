import ImportedProofs.Discv5ENRDecode.X86LeafSchedule
import ImportedProofs.Discv5ENRDecode.X86LoadEntry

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

namespace ReadBigEndian
open Discv5.LoadBE.X86_64 (instructions observe clear test branch shiftByte loadByte combine
  advancePointer decreaseCount again ret)

theorem load_step {s : Cpu} {op : Instr} {outer : BorrowScope} {actual : Mem}
    (member : op ∈ instructions) (live : s.ms = none)
    (reads : ∀ p n, (observe op s).2 = some (p, n) → ∀ i < n, outer.protected (p + BitVec.ofNat 64 i))
    (agree : KeepsBorrowed outer s.mem.read actual.read) :
    Matched outer (step op s) (step op {s with mem := actual}) := by
  rcases s with ⟨regs, ip, flags, mem, fs, gs, xmm, mxcsr, mmx, oracle, ms⟩
  change ms = none at live
  subst ms
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [clear, step, Cpu.stopped, Op.lockIllegal]; exact ⟨rfl, agree⟩
  · simp [test, step, Cpu.stopped, Op.lockIllegal]; exact ⟨rfl, agree⟩
  · simp [branch, step, Cpu.stopped, Op.lockIllegal, Cpu.setRipChecked]
    split <;> (try split) <;> exact ⟨rfl, agree⟩
  · simp [shiftByte, step, Cpu.stopped, Op.lockIllegal]; exact ⟨rfl, agree⟩
  · have held : outer.protected regs.rdi := by
      simpa using reads regs.rdi 1 (by simp [observe, loadByte, Ea.addr, Ea.offset, Regs.get, Size.bytes])
        0 (by decide)
    simp [loadByte, step, Cpu.stopped, Op.lockIllegal, Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset,
      Mem.readSize, Mem.readN, Regs.get, Size.bytes, agree _ held]
    exact ⟨rfl, agree⟩
  · simp [combine, step, Cpu.stopped, Op.lockIllegal]; exact ⟨rfl, agree⟩
  · simp [advancePointer, step, Cpu.stopped, Op.lockIllegal]; exact ⟨rfl, agree⟩
  · simp [decreaseCount, step, Cpu.stopped, Op.lockIllegal]; exact ⟨rfl, agree⟩
  · simp [again, step, Cpu.stopped, Op.lockIllegal, Cpu.setRipChecked]
    split <;> exact ⟨rfl, agree⟩
  · exact borrowed_return rfl (reads _ _ rfl) agree

end ReadBigEndian

end Discv5.ENRDecode.X86_64
