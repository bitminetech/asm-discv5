import Proofs.Discv5DeriveKeysRISCV64CopyRun

namespace Discv5.DeriveKeys.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Entry Call Placement Kept LinuxBoundary codeRegion count pointer link)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState projectedCPU projected_reg)

set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

variable {s u : CPU} {piece : Piece} {layout : TranslatedMemory}
  {p : Placement} {m out : RegisterMachine}

structure CopyRun (piece : Piece) (s u t : CPU) (layout : TranslatedMemory) (p : Placement)
    (m out : RegisterMachine) (events : List Discv5.Copy.RISCV64.Access) : Prop where
  entry : Entry p (copyBase s) m
  run : Call (copyBase s) m out events
  length : events.length = 7 * piece.size + 2
  native : VirtualState layout out t
  kept : Kept m out
  projection : t = copyResult layout piece s u out
  stack : t.reg 2 = frameSP s
  pc : t.pc = resumePC piece s
  cursor : t.reg 10 = workspace s + BitVec.ofNat 64 (piece.offset + piece.size)
  payload : piece.Transferred u.mem t.mem (workspace s) (inputs s)
  progress : AccessFrame u.mem t.mem
  regs : ∀ r ∈ ([3, 4, 19, 20, 21] : List Reg), t.reg r = u.reg r

theorem project_kept (view : VirtualState layout m u) (kept : Kept m out) (mem : Memory)
    (r : Reg) (reg : LeanRV64D.Register)
    (f : _ → Addr) (same : ∀ n : RegisterMachine, readGpr n r = (n.regs.get? reg).map f)
    (frozen : Discv5.Copy.RISCV64.WritableRegister reg = false) :
    (projectedCPU out mem).reg r = u.reg r := by
  rw [projected_reg, same out, kept.protectedRegisters reg frozen, ← same m, view.regs.gprs]
  rfl

theorem CopySite.invoke (e : CopySite piece s u) (h : Layout s) (image : CopyImage s)
    (view : VirtualState layout m u) (grant : CopyMapping layout p piece s)
    (ram : LinuxBoundary p m (codeRegion (copyBase s)) (nativeSource piece s) (nativeDest piece s)) :
    ∃ t out events, CopyRun piece s u t layout p m out events := by
  have entry := e.entry h image view grant.mapping grant.code grant.link ram
  have proof := _root_.RISCV64.discv5_copy.equal
  obtain ⟨⟨out, events, call, steps⟩, _⟩ := proof.termination _ _ _ entry
  obtain ⟨_, cursor⟩ := proof.reference _ _ _ _ _ entry call
  obtain ⟨kept, _, pc⟩ := proof.abi _ _ _ _ _ entry call
  obtain ⟨dst, _, len, lr⟩ := e.registers view
  obtain ⟨afterView, progress, payload⟩ := e.project h image view grant entry call
  have amount : Discv5.Copy.RISCV64.count m = BitVec.ofNat 64 piece.size := by rw [← len]; simp
  refine ⟨copyResult layout piece s u out, out, events, entry, call, ?_, afterView, kept, rfl,
    ?_, ?_, ?_, payload, progress, ?_⟩
  · rw [steps, show (Discv5.Copy.RISCV64.output m).size = piece.size from len]
  · exact (project_kept view kept _ 2 .x2 id (fun _ => rfl) rfl).trans e.stack
  · change (out.regs.get? .PC).getD 0 = _
    rw [pc, lr]; rfl
  · unfold copyResult
    rw [projected_reg, show readGpr out 10 = (out.regs.get? .x10).map id from rfl,
      cursor, dst, amount, BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl
  · intro r inside
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl | rfl
    · exact project_kept view kept _ 3 .x3 id (fun _ => rfl) rfl
    · exact project_kept view kept _ 4 .x4 id (fun _ => rfl) rfl
    · exact project_kept view kept _ 19 .x19 id (fun _ => rfl) rfl
    · exact project_kept view kept _ 20 .x20 id (fun _ => rfl) rfl
    · exact project_kept view kept _ 21 .x21 id (fun _ => rfl) rfl

end Discv5.DeriveKeys.RISCV64
