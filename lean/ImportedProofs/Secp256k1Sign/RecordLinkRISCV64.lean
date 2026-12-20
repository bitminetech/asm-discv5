import ImportedProofs.Secp256k1Sign.RecordSequenceRISCV64

namespace Discv5.RecordBuild.RISCV64
open Crypto.RISCV64 (CPU)
open Discv5.RLPUInt.RISCV64
open Discv5.StoreBE.RISCV64 (Placement)

theorem AtSequence.same {l : LinkLayout} {s t : CPU} {a b : Machine}
    (one : AtSequence l s a) (two : AtSequence l t b)
    (sp : s.reg 2 = t.reg 2)
    (seq : s.mem.read64 (s.reg 10 + 104) = t.mem.read64 (t.reg 10 + 104)) :
    SamePublic a b := by
  simp only [SamePublic, pointer, inputValue, link, one.dst, two.dst, one.seq, two.seq,
    one.ret, two.ret, one.stack, two.stack, frameSP, sp, seq, and_self]

theorem AtSequence.encode {l : LinkLayout} {s : CPU} {t : Machine} {x : Input} {p : Placement}
    (args : AtSequence l s t) (grant : Entry p t (sequenceBase l))
    (word : s.mem.read64 (s.reg 10 + 104) = x.seq.toBitVec) :
    ∃ u trace, EncodedSequence p l x t u trace :=
  encode_sequence grant (by simpa only [inputValue,args.seq,Option.getD_some] using word)

end Discv5.RecordBuild.RISCV64
