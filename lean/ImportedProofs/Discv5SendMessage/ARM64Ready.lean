import ImportedProofs.Discv5SendMessage.ARM64Pass

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}

variable {r m : Arm64.Memory}

def encodeStart (base : Address) (l : Layout) (s : State) :=
  let h := outputHeader base l.scratch.base s
  sendEncode base h


theorem prepare_encode {initial : State}
    (v : l.Valid i) (sep : CodeSeparate l code)
    (input : Inputs r l i) (prep : Prepared l i r m) (route : DataSame l m s.mem)
    (args : Routed s l i)
    (entry : SaveEntry initial) (cur : Cursor initial 71 s)
    (image : ∀ q, (callerCode initial).Contains q → code q)
    (work : s.readReg64 (.gpr 28) = l.scratch.base)
    (head : s.readReg64 (.gpr 22) = l.header.base) (dst : s.readReg64 (.gpr 19) = l.target.base)
    (sp : s.sp = l.childSP)
    (grant : ∀ off : Nat, off+8 ≤ 24 → s.mem.canWrite (l.output.base+BitVec.ofNat 64 off) 8 = true) :
    let t := encodeStart initial.pc l s
    Replay initial.pc (continuation initial) s
      (outputHeaderTrace initial.pc l.scratch.base ++ encodeTrace initial.pc) t ∧
      t.pc = childPC initial.pc .encode ∧ t.readReg64 .lr = sitePC initial.pc 81 ∧ t.sp = l.childSP ∧
      EncoderArgs t (l.encoder (selected i) 0) ∧ AtEncoder l i r t.mem ∧
      Preserved l code s.mem t.mem := by
  let b := outputHeader initial.pc l.scratch.base s
  have write : HeaderEffect (scope l code).protected s.mem b.mem l.output.base 1304 0 :=
    output_effect (s := s) initial.pc l.scratch.base (field_header (off := 6776) v (by decide) code)
  have outside := header_outside (off := 6776) v sep (by decide)
  obtain ⟨first,next⟩ := output_header entry cur work grant
    (fun k hk j hj h => outside k hk j hj (image _ h))
  have second := send_encode entry next
  exact ⟨first.append second,rfl,rfl,sp,⟨head,dst,args.1,args.2,rfl⟩,
    to_encoder v sep input prep route write (.refl _ _ _)⟩

end Discv5.SendMessage.ARM64
