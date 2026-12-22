import ImportedProofs.Secp256k1Sign.StepRouteDataX86_64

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
open Discv5.OnDatagram.X86_64 (store_imm)

def queueRows (output events : Word) : ReadRows :=
  [some [⟨true,output+8,8⟩],some [⟨true,output+16,8⟩],some [⟨false,events+8,8⟩],some []]

theorem queue_data (s : Cpu) (live : s.ms = none) :
    cursorData queueCode s = queueRows s.regs.r14 s.regs.r12 := by
  simp only [queueCode,rangeCode,List.take_succ_cons,List.take_zero,List.cons_append,List.nil_append,cursorData]
  rw [store_imm _ _ 24 _ live rfl,store_imm _ _ 0 _ (by exact live) rfl]
  simp (config := {decide := true}) [queueRows,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Regs.get,Regs.set,Value.writeView_q,
    Value.trunc_q,advance,advanced,position]

def storeRows (root work : Word) : ReadRows :=
  [some [⟨true,root+152,8⟩],some [⟨true,work+24,8⟩],some [⟨true,work+8,8⟩],some [⟨true,work+16,8⟩],some [],some []]

theorem store_data (s : Cpu) (live : s.ms = none) :
    cursorData clockStores s = storeRows s.regs.rbx (s.regs.r13) := by
  simp only [clockStores,cursorData]
  rw [step_mov_mem_reg .q _ .rax live rfl,step_mov_mem_reg .q _ .rax (by exact live) rfl,
    step_mov_mem_reg .q _ .rbx (by exact live) rfl]
  simp (config := {decide := true}) [storeRows,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Regs.get,Regs.set,Value.writeView_q,
    Value.trunc_q,advance,advanced,position]

def timeRows (tick root : Word) : ReadRows :=
  [some [⟨false,tick,8⟩],some [⟨false,root+152,8⟩],some [],some []]

theorem time_data (s : Cpu) (live : s.ms = none) :
    cursorData clockTest s = timeRows s.regs.rbp s.regs.rbx := by
  simp only [clockTest,cursorData]
  rw [step_mov_reg_mem .q .rax _ live rfl]
  simp (config := {decide := true}) [timeRows,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Regs.get,Regs.set,Value.writeView_q,
    Value.trunc_q,advance,advanced,position]

end Discv5.Step.X86_64
