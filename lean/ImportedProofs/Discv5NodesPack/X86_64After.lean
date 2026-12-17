import ImportedProofs.Discv5NodesPack.X86_64Delegate
import ImportedProofs.Discv5NodesPack.X86_64Keep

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

variable {n k : Nat} {j : Site} {R : Request} {I : Input}
variable {auth : MsgFinish.X86_64.Authority}
variable {c : Driver l code R I}
variable {u : Cpu}
open SendMessage (Within offset_within)

theorem Sent.returned (o : Start l I R flag code initial) (w : Sent l code initial flag r i n s u)
    (eq : feed I R n = prepare i (packet r))
    (en : NodesSend.X86_64.Entry auth (packet r) (c n) u) {ys} (body : NodesSend.X86_64.Execution (c n) u ys t) :
    Inv l code initial flag (.repeat n r (after (prepare i (packet r)))) t := by
  have h := w.regs
  have abi := links.send.abi auth l (feed I R n) (packet r) (loan l code) (c n) u en _ _ body
  have out := (links.send.reference auth l (feed I R n) (packet r) (loan l code) (c n) u en _ _ body).1
  have race := links.send.concurrency auth l (feed I R n) (packet r) (loan l code) (c n) u en _ _ body
  have keep := NodesSend.X86_64.retains_pack en.env body
  rw [eq] at out
  have inputs := w.mem.inputs.send o.space out keep
  have all : SameBytes (byteView u.mem) (byteView t.mem) (outer l) :=
    ⟨o.space.valid,fun q hit => race.text q (.inr hit)⟩
  have part : Within (spillsArea l) (outer l) :=
    offset_within o.space.valid (by rw [o.parent]) (by decide)
  obtain ⟨b,bp,c12,d,e,f⟩ := abi.saved
  have top : t.regs.rsp = (stack initial).base := by
    rw [abi.sp,w.args.sp,← o.sp,BitVec.sub_add_cancel]
  exact ⟨abi.pc.trans w.back,
    ⟨f.trans h.work,
    d.trans h.idx,
    b.trans h.limit,
    bp.trans h.mode,
    c12.trans h.total,
    e.trans h.packets,
    abi.fixed.trans h.fixed,
    top,
    abi.running,
    SendMessage.X86_64.direction abi.fixed w.args.direction⟩,
    inputs,fun q hit => (race.text q (.inl hit)).trans (w.mem.text q hit),
    w.mem.saved.trans (all.inside part)⟩

end Discv5.NodesPack.X86_64
