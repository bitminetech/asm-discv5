import ImportedProofs.Discv5SendMessage.X86_64Pass

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}

variable {r m : Arm64.Memory}

def encodeStart (base : Address) (l : Layout) (s : Cpu) :=
  let h := outputHeader base l.scratch.base s
  sendEncode base h


theorem prepare_encode {initial : Cpu}
    (v : l.Valid i) (sep : CodeSeparate l code)
    (input : Inputs r l i) (prep : Prepared l i r m) (route : DataSame l m (byteView s.mem))
    (args : Routed s l i)
    (entry : SaveEntry initial) (cur : Cursor initial 65 s)
    (image : ∀ q, (callerCode initial).Contains q → code q)
    (work : s.regs.r15 = l.scratch.base)
    (head : s.regs.r13 = l.header.base) (dst : s.regs.rbx = l.target.base)
    (sp : s.regs.rsp = (spillsArea l).base)
    (a : l.isa = .x86_64) (valid : canonical (childPC initial.rip .encode) = true) :
    let t := encodeStart initial.rip l s
    Replay initial.rip (continuation initial) s
      (outputHeaderTrace initial.rip l.scratch.base ++ encodeTrace initial.rip s.regs.rsp) t ∧
      t.rip = childPC initial.rip .encode ∧ continuation t = sitePC initial.rip 74 ∧ t.regs.rsp = l.childSP ∧
      EncoderArgs t (l.encoder (selected i) 0) ∧ AtEncoder l i r (byteView t.mem) ∧
      Preserved l code (byteView s.mem) (byteView t.mem) := by
  let b := outputHeader initial.rip l.scratch.base s
  have write : HeaderEffect (scope l code).protected (byteView s.mem) (byteView b.mem) l.output.base 1304 0 :=
    output_effect (s := s) initial.rip l.scratch.base (field_header (off := 6776) v (by decide) code)
  have outside := header_outside (off := 6776) v sep (by decide)
  obtain ⟨first,next⟩ := output_header entry cur work
    (fun k hk j hj h => outside k hk j hj (image _ h))
  have second := send_encode entry next valid
  have pair := header_pair v a args write
  obtain ⟨ptr,link,frame⟩ := push_frame (s := b) (code := code) v a (sitePC initial.rip 74) sp
  have key : b.mem.readSize .q s.regs.rsp = secretPtr l i := by rw [sp]; exact pair.first
  have msg : b.mem.readSize .q (s.regs.rsp+8) = bodyPtr l i := by rw [sp]; exact pair.second
  exact ⟨first.append second,rfl,link,ptr,⟨head,dst,key,msg,rfl⟩,
    to_encoder v sep input prep route write frame⟩

end Discv5.SendMessage.X86_64
