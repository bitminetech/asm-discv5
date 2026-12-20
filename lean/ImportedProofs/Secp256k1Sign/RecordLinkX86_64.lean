import ImportedProofs.Secp256k1Sign.RecordSequenceX86_64
import Proofs.HMACSHA256.X86FrameMemory
import Proofs.HMACSHA256.ARM64Memory
import Proofs.X86_64.Memory64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.X86_64 (byteView_read64 read64_write64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory pushedMemory)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.RLPUInt.X86_64 (output continuation SamePublic Authority Entry)

set_option maxRecDepth 25000
set_option maxHeartbeats 1600000
attribute [local irreducible] execute

def sequenceCall (l : LinkLayout) (s : Cpu) : Cpu := enter .sequence l s.rip (execute entry s)

structure AtSequence (l : LinkLayout) (s t : Cpu) : Prop where
  pc : t.rip = s.rip + BitVec.ofInt 64 (targetOffset l .sequence)
  stack : t.regs.rsp = s.regs.rsp - 2176#64
  dst : t.regs.rdi = s.regs.rsp - 2168#64
  seq : t.regs.rsi = s.mem.readSize .q (s.regs.rdi + 104#64)
  back : continuation t = s.rip + 32#64
  memory : t.mem = (pushedMemory s 6).writeSize .q (s.regs.rsp - 2176#64) (s.rip + 32#64)

theorem at_sequence (l : LinkLayout) {s : Cpu} (opened : Entered s (execute entry s))
    (apart : ∀ j : Fin 8, 48 ≤ (s.regs.rdi + 104#64 + BitVec.ofNat 64 j.val - savedBase s).toNat) :
    AtSequence l s (sequenceCall l s) := by
  have saved : (pushedMemory s 6).readSize .q (s.regs.rdi + 104#64) =
      s.mem.readSize .q (s.regs.rdi + 104#64) := by
    rw [byteView_read64,byteView_read64,← frame_saved_memory .entry]
    apply read64_eq_of_cells
    intro j
    have keep := frame_saved_outside .entry s _ (apart j)
    simp only [Crypto.X86_64.byteView, Arm64.Memory.ofFn,keep]
  have sp : (execute entry s).regs.get .rsp - 8#64 = s.regs.rsp - 2176#64 := by
    rw [opened.stack,BitVec.sub_sub]
    rfl
  refine ⟨rfl,sp,opened.payload.trans opened.stack,?_,?_,?_⟩
  · change (execute entry s).regs.get .rsi = _
    rw [opened.sequence,opened.memory]
    exact saved
  · change ((execute entry s).mem.writeSize .q ((execute entry s).regs.get .rsp - 8#64)
        (s.rip + 32#64)).readSize .q ((execute entry s).regs.get .rsp - 8#64) = _
    rw [read64_write64]
  · unfold sequenceCall enter
    simp only [opened.memory,sp]
    rfl

theorem AtSequence.same {l : LinkLayout} {s t a b : Cpu}
    (one : AtSequence l s a) (two : AtSequence l t b)
    (base : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp)
    (seq : s.mem.readSize .q (s.regs.rdi + 104#64) = t.mem.readSize .q (t.regs.rdi + 104#64)) :
    SamePublic a b := by
  unfold SamePublic
  rw [one.pc,two.pc,one.dst,two.dst,one.seq,two.seq,one.stack,two.stack,one.back,two.back,base,sp,seq]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem AtSequence.encode {l : LinkLayout} {s t : Cpu} {x : Input} {a : Authority}
    (args : AtSequence l s t) (grant : Entry a t)
    (word : s.mem.readSize .q (s.regs.rdi + 104#64) = x.seq.toBitVec) :
    ∃ u trace, EncodedSequence a x t u trace :=
  encode_sequence grant (args.seq.trans word)

end Discv5.RecordBuild.X86_64
