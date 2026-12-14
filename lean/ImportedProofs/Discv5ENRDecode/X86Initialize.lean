import ImportedProofs.Discv5ENRDecode.X86SequenceRun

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

open Rlp.Reference (Record)
open Discv5.Bucket.X86_64 (read_write_word)

def setImmediate (s : Cpu) (dst : GPR) (value : Val) (n : Nat) : Cpu :=
  {s with regs := s.regs.set dst value, rip := s.rip + BitVec.ofNat 64 n}

def writeImmediate (s : Cpu) (dst : GPR) (disp value : Val) (n : Nat) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.get dst + disp) value, rip := s.rip + BitVec.ofNat 64 n}

theorem run_immediate (a : Authority) (s : Cpu) (dst : GPR) (value : Val) (n : Nat) (live : s.ms = none) :
    Run a s [⟨.mov .q (.reg dst) (.imm value), n⟩] (setImmediate s dst value n) := by
  refine ⟨⟨⟨[], rfl, by simp⟩, trivial⟩, ?_, live⟩
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [step_mov_reg_imm _ _ _ live]
  simp [setImmediate, Value.writeView_q]

set_option maxHeartbeats 1600000 in
theorem run_write (a : Authority) (s : Cpu) (dst : GPR) (disp value : Val) (n : Nat)
    (live : s.ms = none) (write : DataPermitted a ⟨true, s.regs.get dst + disp, 8⟩) :
    Run a s [⟨.mov .q (.mem (baseAddress dst disp)) (.imm value), n⟩]
      (writeImmediate s dst disp value n) := by
  refine ⟨⟨⟨[⟨true, s.regs.get dst + disp, 8⟩], ?_, by simpa using write⟩, trivial⟩, ?_, live⟩
  · change some [(⟨true, (baseAddress dst disp).addr s (s.rip + BitVec.ofNat 64 n), 8⟩ :
      Crypto.ARM64.Imported.DataAccess)] = _
    rw [address_at]
  · simp only [execute, List.foldl_cons, List.foldl_nil]
    simp [writeImmediate, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Operand.locked, Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip,
      baseAddress, Ea.addr, Ea.offset, Value.trunc_q]

def initPairs (t : Cpu) :=
  let seq := storeWord t .r12 72 .rax 5
  let index := setImmediate seq .r15 3 7
  let prev := writeImmediate index .rsp 8 0 9
  let flag := writeImmediate prev .rsp 16 0 9
  writeImmediate flag .rsp 24 0 9

variable {base : Val} {layout : LinkLayout} {a : Authority} {s t : Cpu} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

theorem SequenceReady.run (ready : SequenceReady s t a off wire rows)
    (g : TableRights s a) (write : DataPermitted a ⟨true, s.regs.get .rdx + 72#64, 8⟩) :
    Run a t Block.at256.ops (initPairs t) := by
  have out : DataPermitted a ⟨true, t.regs.get .r12 + 72, 8⟩ := by
    rw [ready.regs.output]; exact write
  have sp : t.regs.get .rsp = localBase s := ready.regs.stack
  have first := run_store a t .r12 72 .rax 5 ready.regs.live out
  have seq := run_immediate a _ .r15 3 7 first.live
  have prev := run_write a _ .rsp 8 0 9 seq.live (by
    change DataPermitted a ⟨true, t.regs.get .rsp + 8, 8⟩
    rw [sp]; exact g.write 8 (by decide))
  have flag := run_write a _ .rsp 16 0 9 prev.live (by
    change DataPermitted a ⟨true, t.regs.get .rsp + 16, 8⟩
    rw [sp]; exact g.write 16 (by decide))
  have key := run_write a _ .rsp 24 0 9 flag.live (by
    change DataPermitted a ⟨true, t.regs.get .rsp + 24, 8⟩
    rw [sp]; exact g.write 24 (by decide))
  exact (((first.append seq).append prev).append flag).append key

end Discv5.ENRDecode.X86_64
