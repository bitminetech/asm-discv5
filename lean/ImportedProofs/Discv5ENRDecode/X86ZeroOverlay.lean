import ImportedProofs.Discv5ENRDecode.X86Overlay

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

namespace Fill
open Discv5.Zero.X86_64 (loadCounter clear zeroBytes setResult ret instructions image observe iterationExit)
open private Discv5.Zero.X86_64.applies from Proofs.Discv5ZeroX86_64

theorem zero_step {s : Cpu} {op : Instr} {outer : BorrowScope} {actual : Mem}
    (member : op ∈ instructions) (live : s.ms = none)
    (reads : ∀ p n, (observe s op).read = some (p, n) → ∀ i < n, outer.protected (p + BitVec.ofNat 64 i))
    (agree : KeepsBorrowed outer s.mem.read actual.read) :
    Matched outer (step op s) (step op {s with mem := actual}) := by
  have actualLive : ({s with mem := actual} : Cpu).ms = none := live
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · rw [loadCounter, step_mov_reg_reg .q .rcx .rsi live, step_mov_reg_reg .q .rcx .rsi actualLive]
    exact ⟨rfl, agree⟩
  · rw [clear, step_xor_reg_reg .d .rax .rax live, step_xor_reg_reg .d .rax .rax actualLive]
    exact ⟨rfl, agree⟩
  · by_cases zero : s.regs.rcx = 0
    · rw [iterationExit _ live zero, iterationExit _ actualLive zero]
      exact ⟨rfl, agree⟩
    · have nonempty : (s.regs.rcx == 0#64) = false := by simpa using zero
      simp [zeroBytes, step, Cpu.stopped, live, Op.lockIllegal, Discv5.Zero.X86_64.applies, nonempty,
        RepPrefix.terminates, stringIter, Cpu.getReg, Cpu.writeMem, Cpu.setReg, Cpu.setRip, Mem.writeSize,
        Mem.writeN, Size.bytes, Regs.get]
      exact ⟨rfl, write_borrowed agree _ _⟩
  · rw [setResult, step_mov_reg_reg .q .rax .rdi live, step_mov_reg_reg .q .rax .rdi actualLive]
    exact ⟨rfl, agree⟩
  · exact borrowed_return live (reads _ _ rfl) agree

end Fill

end Discv5.ENRDecode.X86_64
