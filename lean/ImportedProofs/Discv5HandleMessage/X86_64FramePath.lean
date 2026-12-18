import ImportedProofs.Discv5HandleMessage.X86_64Covered

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 350000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}


open PacketEncode.X86_64 (fixedRegs)
variable {code : Address → Prop} {d : SendMessage.Input} {t u : Cpu}
  {q : Word} {id : ByteArray} {base : Address} {g : Copy.X86_64.Grants}

structure Framed (l : Layout) (code : Word → Prop) (s t : Cpu) : Prop where
  data : Retained l (byteView s.mem) (byteView t.mem)
  protectedBytes : Shield code (byteView s.mem) (byteView t.mem)
  stack : t.regs.rsp = s.regs.rsp
  fixed : fixedRegs t = fixedRegs s

theorem Framed.trans (a : Framed l code s t) (b : Framed l code t u) :
    Framed l code s u :=
  ⟨a.data.trans b.data,a.protectedBytes.trans b.protectedBytes,b.stack.trans a.stack,
    b.fixed.trans a.fixed⟩

def LinkFree (code : Word → Prop) (s : Cpu) :=
  ∀ j < 8, ¬code (s.regs.rsp-8#64+BitVec.ofNat 64 j)

private theorem before_link {k : Site} (away : LinkFree code s)
    (stack : t.regs.rsp = s.regs.rsp) (ret : OnPong.X86_64.Returned (moveCall base k u) t) :
    LinkFree code u := by
  have same := (move_back ret).2.1.symm.trans stack
  unfold LinkFree
  rw [same]
  exact away

theorem body_framed {xs : List Copy.X86_64.Observation}
    (v : l.Valid d) (free : ∀ q, code q → ¬l.scratch.Contains q)
    (away : LinkFree code s)
    (input : Incoming l (byteView s.mem) plaintext offset)
    (split : plaintext.data.toList = tag :: body.data.toList) (pos : 0 < body.size)
    (keep : Retained l (byteView s.mem) (byteView t.mem))
    (stack : t.regs.rsp = s.regs.rsp)
    (path : let b := beginState base (body.size+1) offset tag s
            let u := fillState base (encodedArea l).base b
            Transferred g l code ((encodedArea l).base+24) (inputStart l offset+1) body.size (moveCall base 23 u) t xs) :
    Framed l code s t := by
  obtain ⟨prior,first⟩ := body_frame_setup (base := base) (s := s) body offset tag v free
  obtain ⟨after,second⟩ := transfer_frame free (body_ranges v input split pos)
    (before_link away stack path.2.2.2.1) path
  exact ⟨keep,prior.trans after,stack,second.trans first⟩

theorem id_framed {xs : List Copy.X86_64.Observation}
    (v : l.Valid d) (free : ∀ q, code q → ¬l.scratch.Contains q)
    (away : LinkFree code s)
    (input : Identifier l (byteView s.mem) q body id)
    (size : body.size ≤ 1279) (small : id.size ≤ 8)
    (keep : Retained l (byteView s.mem) (byteView t.mem))
    (stack : t.regs.rsp = s.regs.rsp)
    (path : let b := blankState base l.scratch.base s
            let u := addressState base (OnPong.start (byteView s.mem) q) b
            Transferred g l code (l.scratch.base+64) (OnPong.addr l (byteView s.mem) q) id.size (moveCall base 51 u) t xs) :
    Framed l code s t := by
  obtain ⟨prior,first⟩ := id_frame_setup (base := base) (s := s) q v free
  obtain ⟨after,second⟩ := transfer_frame free (id_ranges v input size small)
    (before_link away stack path.2.2.2.1) path
  exact ⟨keep,prior.trans after,stack,second.trans first⟩

theorem field_framed (away : LinkFree code s)
    (same : u.mem = (lookupState base s).mem)
    (keep : Retained l (byteView s.mem) (byteView u.mem)) (regs : Carried s u) :
    Framed l code s u := by
  refine ⟨keep,?_,regs.sp,regs.fixed⟩
  rw [same]
  exact link_shield s.mem _ (sitePC base 36) away

end Discv5.HandleMessage.X86_64
