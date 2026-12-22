import ImportedProofs.Secp256k1Sign.StepBoundarySafeX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (localAccesses)

set_option linter.unusedSimpArgs false

theorem decisions_data (s : Cpu) (k : Word) :
    cursorData (decisions k) s = List.replicate (decisions k).length (some []) ∧
      (decisions k).length ≤ 9 := by
  simp only [decisions,routeTests,choices,checks,argCode]
  split_ifs <;> exact ⟨rfl,by decide⟩

def pollRows (stack : Word) : ReadRows := [some [⟨false,stack,8⟩],some []]

theorem poll_data (s : Cpu) : cursorData loopCode s = pollRows s.regs.rsp := by
  simp (config := {decide := true}) [loopCode,cursorData,pollRows,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Regs.get,Regs.set,Value.writeView_q,
    Value.trunc_q,advance,advanced,position]

def issueRows (stack cursor : Word) : ReadRows :=
  [some [⟨true,stack+16,8⟩],some [⟨false,cursor,8⟩],some [⟨false,stack+16,8⟩],some [⟨false,cursor+8,8⟩],some []]

theorem issue_data (s : Cpu) (live : s.ms = none) :
    cursorData issue s = issueRows s.regs.rsp (position s) := by
  have save : step ⟨.mov .q (.mem (Crypto.ChaCha20.X86_64.fromReg .rsp 16)) (.reg .r15),5⟩ s =
      {s with mem := savedEvent s, rip := s.rip+5} := by
    rw [step_mov_mem_reg .q _ .r15 live rfl]
    simp [Ea.addr,Ea.offset,Crypto.ChaCha20.X86_64.fromReg,Regs.get,savedEvent,position,Cpu.getReg]
  have read : (savedEvent s).readSize .q (s.regs.rsp+16) = position s :=
    Discv5.Bucket.X86_64.read_write_word _ _ _
  simp only [issue,cursorData]
  rw [save,advance_effect _ (by exact live),step_mov_reg_mem .q .rsi _ (by exact live) rfl]
  simp (config := {decide := true}) [issueRows,Crypto.Poly1305.X86_64.move,Cpu.readMem,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Regs.get,Regs.set,Value.writeView_q,
    Value.trunc_q,advance,advanced,read,position]

  exact read

theorem dispatch_data (s : Cpu) (live : s.ms = none) :
    cursorData (dispatchOps s) s =
      issueRows s.regs.rsp (position s) ++ List.replicate (decisions (kindWord s)).length (some []) := by
  rw [dispatchOps,cursorData_append,issue_data _ live,(decisions_data _ _).1]

theorem tail_data (s : Cpu) : cursorData tailMove s = [some []] := rfl

theorem success_data (s : Cpu) : cursorData successOps s = [some []] := rfl

end Discv5.Step.X86_64
