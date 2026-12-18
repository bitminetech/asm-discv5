import ImportedProofs.Discv5HandleMessage.Placement
import ImportedProofs.Discv5HandleMessage.X86_64FieldResult

namespace Discv5.HandleMessage.X86_64
open SendMessage (Layout Word)
open Crypto.Baseline (Authority Region)
open X86

set_option maxRecDepth 14000
set_option maxHeartbeats 900000

variable {l : Layout} {d : SendMessage.Input} {m : Arm64.Memory} {body : ByteArray}
  {pl : Rlp.Baseline.Placement} {auth : Authority} {s : Cpu}

structure ParserMapping (pl : Rlp.Baseline.Placement) (s : Cpu) : Prop where
  codeSize : Rlp.X86_64.image.size ≤ pl.code.bytes
  loaded : Rlp.X86_64.ImageLoaded pl.code.base s.mem
  stack : pl.stack.bytes = 56
  link : pl.callerLink.bytes = 8
  canonicalReturn : canonical pl.returnAddress = true
  text : ∀ q, pl.code.Contains q → canonical q = true
  frame : ∀ q, pl.stack.Contains q → canonical q = true

theorem parser_entry (v : l.Valid d) (size : RLPDecode.Site.admits .message body)
    (space : DecoderSpace l pl auth) (mapping : ParserMapping pl s)
    (data : Prepared l m body s.mem.read)
    (pc : s.rip = pl.code.base + BitVec.ofNat 64 (Rlp.X86_64.routine .decode).offset)
    (live : s.ms = none) (direction : s.flags.df = false)
    (src : s.regs.rdi = (encodedArea l).base)
    (dst : s.regs.rsi = (OnPong.itemsArea l).base)
    (align : s.regs.rsp.toNat % 16 = 8)
    (top : s.regs.rsp.toNat + 8 = pl.stack.base.toNat + 56)
    (link : pl.callerLink.base = s.regs.rsp)
    (ret : s.mem.readSize .q s.regs.rsp = pl.returnAddress)
    (scratch : ∀ q, l.scratch.Contains q → canonical q = true) :
    Rlp.Baseline.Entry RLPDecode.X86.target .decode (decoder l body size).call pl auth s := by
  have stackTop := top.trans (congrArg (pl.stack.base.toNat + ·) mapping.stack.symm)
  refine ⟨rfl,data.valid v size,space.valid v size,mapping.stack,mapping.codeSize,
    mapping.loaded,pc,live,direction,?_,align,stackTop,link,mapping.link,ret,mapping.canonicalReturn,?_⟩
  · change [s.regs.rdi,s.regs.rsi] = [(encodedArea l).base,(OnPong.itemsArea l).base]
    rw [src,dst]
  · rintro q ⟨r,hr,hq⟩
    change r ∈ [pl.code,pl.stack,encodedArea l,OnPong.itemsArea l] at hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact mapping.text q hq
    · exact mapping.frame q hq
    · exact scratch q ((encoded_inside v).2 q hq)
    · exact scratch q ((items_inside v).2 q hq)

end Discv5.HandleMessage.X86_64
