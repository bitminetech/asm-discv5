import ImportedProofs.Secp256k1Sign.RecordSequenceARM64

namespace Discv5.RecordBuild.ARM64
open Arm64
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside read64_eq_of_cells)
open Discv5.RLPUInt.ARM64 (length output continuation SamePublic Entry)

set_option maxRecDepth 25000
set_option maxHeartbeats 1600000
attribute [local irreducible] runDecoded

def sequenceCall (l : LinkLayout) (s : State) : State := child l s.pc .sequence (runDecoded prepare s)

structure AtSequence (l : LinkLayout) (s t : State) : Prop where
  pc : t.pc = target l s.pc .sequence
  stack : t.sp = s.sp - 2208
  dst : (output t).base = s.sp - 2208
  seq : length t = s.mem.read64 (s.readReg64 .x0 + 104)
  back : continuation t = s.pc + 0x30
  memory : t.mem = frameMem s 96

theorem at_sequence (l : LinkLayout) {s : State} (opened : Opened s (runDecoded prepare s))
    (apart : ∀ j : Fin 8, 96 ≤ (s.readReg64 .x0 + 104 + BitVec.ofNat 64 j.val - (s.sp - 96)).toNat) :
    AtSequence l s (sequenceCall l s) := by
  have saved : (frameMem s 96).read64 (s.readReg64 .x0 + 104) =
      s.mem.read64 (s.readReg64 .x0 + 104) :=
    read64_eq_of_cells _ (fun j => writeWords_outside _ _ _ 12 _ (apart j))
  refine ⟨rfl,opened.stack,opened.payload.trans opened.stack,?_,?_,opened.memory⟩
  · change (runDecoded prepare s).readReg64 .x1 = _
    rw [opened.sequence, opened.memory, saved]
  · change (runDecoded prepare s).pc + 4 = _
    rw [opened.pc, BitVec.add_assoc]
    rfl

theorem AtSequence.same {l : LinkLayout} {s t a b : State}
    (one : AtSequence l s a) (two : AtSequence l t b)
    (base : s.pc = t.pc) (sp : s.sp = t.sp)
    (seq : s.mem.read64 (s.readReg64 .x0 + 104) = t.mem.read64 (t.readReg64 .x0 + 104)) :
    SamePublic a b := by
  unfold SamePublic
  rw [one.pc,two.pc,one.dst,two.dst,one.seq,two.seq,one.stack,two.stack,one.back,two.back,base,sp,seq]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem AtSequence.encode {l : LinkLayout} {s t : State} {x : Input}
    (args : AtSequence l s t) (grant : Entry t)
    (word : s.mem.read64 (s.readReg64 .x0 + 104) = x.seq.toBitVec) :
    ∃ u trace, EncodedSequence x t u trace :=
  encode_sequence grant (args.seq.trans word)

end Discv5.RecordBuild.ARM64
