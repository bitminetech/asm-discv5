import ImportedProofs.Discv5HandleMessage.X86_64Transfers

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 340000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}


open OnPong.X86_64 (Returned)
variable {base : Address} {n : Nat} {t : Cpu}

structure Tagged (l : Layout) (tag : UInt8) (s : Cpu) : Prop where
  work : s.regs.r15 = l.scratch.base
  label : s.regs.r13 = tag.toBitVec.zeroExtend 64

structure BodyArgs (l : Layout) (tag : UInt8) (n offset : Nat) (s : Cpu) : Prop extends Tagged l tag s where
  out : s.regs.r12 = (encodedArea l).base
  src : s.regs.rbx = inputStart l offset
  count : s.regs.rbp = BitVec.ofNat 64 (n+1)
  len : s.regs.rax = BitVec.ofNat 64 n

private theorem byte_regs (s : Cpu) (pc1 pc2 pc3 v dx dy : Address) :
    let u := movePC s .r13 v pc1
    let w := movePC u .r12 (u.regs.r15 + dx) pc2
    let t := movePC w .rax (w.regs.rbp + dy) pc3
    t.regs.r15 = s.regs.r15 ∧ t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp :=
  ⟨rfl,rfl,rfl⟩

private theorem from_byte (base : Address) (tag : UInt8) (s : Cpu) :
    let t := bodyState base (messageTagState base tag.toBitVec s)
    t.regs.r15 = s.regs.r15 ∧ t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp :=
  byte_regs s (sitePC base 14) (sitePC base 15) (sitePC base 16) (tag.toBitVec.zeroExtend 64) 9384 (-1)

private theorem from_offset (base : Address) (n offset : Nat) (s : Cpu) :
    let t := payloadBaseState base (BitVec.ofNat 64 offset) (headState base n s)
    t.regs.r15 = s.regs.rdi ∧ t.regs.rbx = s.regs.rdi + 5472 + BitVec.ofNat 64 offset ∧
      t.regs.rbp = BitVec.ofNat 64 n := ⟨rfl,rfl,rfl⟩

theorem begin_body (base : Address) (n offset : Nat) (tag : UInt8)
    (arg : s.regs.rdi = l.scratch.base) :
    BodyArgs l tag n offset (beginState base (n+1) offset tag s) := by
  obtain ⟨dst,len,kind,_⟩ := begin_args base n offset tag s
  obtain ⟨wa,sa,na⟩ := from_offset base (n+1) offset s
  obtain ⟨wb,sb,nb⟩ := from_byte base tag
    (payloadBaseState base (BitVec.ofNat 64 offset) (headState base (n+1) s))
  rw [arg] at dst wa sa
  exact ⟨⟨wb.trans wa,kind⟩,dst,sb.trans sa,nb.trans na,len⟩

private theorem fill_regs (s : Cpu) (pc1 pc2 pc3 dx dy dz : Address) :
    let u := movePC s .rdi (s.regs.r12 + dx) pc1
    let w := movePC u .rsi (u.regs.rbx + dy) pc2
    let t := movePC w .rdx (w.regs.rbp + dz) pc3
    t.regs.r15 = s.regs.r15 ∧ t.regs.r13 = s.regs.r13 ∧
      t.regs.r12 = s.regs.r12 ∧ t.regs.rsp = s.regs.rsp :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem fill_keeps (base : Address) (h : BodyArgs l tag n offset s) :
    let t := fillState base (encodedArea l).base s
    Tagged l tag t ∧ t.regs.r12 = (encodedArea l).base ∧ t.regs.rsp = s.regs.rsp := by
  let dst := (encodedArea l).base
  let v := bodyOffsetState base (dst+8#64)
    (bodyCapacityState base dst (bodyLengthState base (dst+16#64) s))
  obtain ⟨a,b,c,d⟩ := fill_regs v (sitePC base 20) (sitePC base 21) (sitePC base 22) 24 1 (-1)
  exact ⟨⟨a.trans h.work,b.trans h.label⟩,c.trans h.out,d⟩

theorem body_back (ret : Returned (moveCall base 23 s) t)
    (h : Tagged l tag s) (out : s.regs.r12 = (encodedArea l).base) :
    Tagged l tag t ∧ t.regs.r12 = (encodedArea l).base ∧ t.regs.rsp = s.regs.rsp := by
  obtain ⟨_,sp,_,saved⟩ := move_back ret
  obtain ⟨_,_,ptr,label,_,work⟩ := saved
  exact ⟨⟨work.trans h.work,label.trans h.label⟩,ptr.trans out,sp⟩

end Discv5.HandleMessage.X86_64
