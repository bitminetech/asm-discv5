import ImportedProofs.Discv5NodesPack.X86_64Leave

namespace Discv5.NodesPack.X86_64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}


open PacketEncode.X86_64 (fixedRegs)


variable {R : Request} {I : Input}

open Discv5.Bucket.X86_64 (writeN_outside)
open SendMessage (Within offset_within)

theorem Start.slot (o : Start l I R flag code initial) :
    Within ⟨level l,8⟩ (NodesSend.outer l) := by
  have g := o.space.child o.data
  have sz : (NodesSend.outer l).bytes = 64 := by rw [NodesSend.outer,Reply.upper,o.arch]
  have sub : Within (SendMessage.Layout.atOffset (NodesSend.outer l) 56 8) (NodesSend.outer l) :=
    offset_within g.outer_valid (by rw [sz]) (by decide)
  have addr : (NodesSend.outer l).base + BitVec.ofNat 64 56 = level l := by
    unfold level NodesSend.outer Reply.upper Layout.linkBytes
    rw [o.arch,BitVec.add_assoc]
    rfl
  rw [← addr]
  exact sub

theorem Storage.push (o : Start l I R flag code initial) (w : Storage l code initial r i s)
    (addr value : Address) (sp : addr = level l) (eq : t.mem = s.mem.writeSize .q addr value) :
    Storage l code initial r i t ∧ Unchanged l (byteView s.mem) (byteView t.mem) ∧
      SameBytes (byteView s.mem) (byteView t.mem) (outer l) := by
  have away (q) (free : ¬ (NodesSend.outer l).Contains q) :
      (byteView t.mem).read8 q = (byteView s.mem).read8 q := by
    rw [eq]
    apply writeN_outside _ _ _ _ 8
    intro j hj hit
    apply free
    rw [hit,sp]
    exact o.slot.2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _ o.slot.1 j hj)
  have all : SameBytes (byteView s.mem) (byteView t.mem) (outer l) :=
    ⟨o.space.valid,fun q h => away q (o.space.separate q (.inr h))⟩
  have data : Unchanged l (byteView s.mem) (byteView t.mem) :=
    fun q h => away q (fun z => (o.space.data w.inputs.valid h).2.2 (.inl z))
  have part : Within (spillsArea l) (outer l) :=
    offset_within o.space.valid (by rw [o.parent]) (by decide)
  exact ⟨⟨w.inputs.transfer data,fun q h => (away q (o.space.separate q (.inl h))).trans (w.text q h),
    w.saved.trans (all.inside part)⟩,data,all⟩

theorem Start.locals (o : Start l I R flag code initial)
    (same : SameBytes (byteView s.mem) (byteView t.mem) (outer l))
    (top : s.regs.rsp = (stack initial).base) (k : Nat) (fit : k+8 ≤ 80) :
    t.mem.readSize .q (s.regs.rsp+BitVec.ofNat 64 k) =
      s.mem.readSize .q (s.regs.rsp+BitVec.ofNat 64 k) := by
  rw [o.parent] at same
  have eq := same.word k fit
  rw [top,byteView_read64,byteView_read64]
  exact eq

end Discv5.NodesPack.X86_64
