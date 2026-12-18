import ImportedProofs.Discv5HandleMessage.X86_64WriteId

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 320000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}


open PacketEncode (SameBytes)
variable {d : SendMessage.Input} {code : Address → Prop} {g : Copy.X86_64.Grants}

private theorem body_stack (s : Cpu) (pc1 pc2 pc3 v dx dy : Address) :
    let u := movePC s .r13 v pc1
    let w := movePC u .r12 (u.regs.r15 + dx) pc2
    let t := movePC w .rax (w.regs.rbp + dy) pc3
    t.regs.rsp = s.regs.rsp := rfl

private theorem offset_stack (s : Cpu) (pc1 pc2 pc3 pc4 pc5 n delta off : Address) :
    let u := movePC s .r15 s.regs.rdi pc1
    let w := movePC u .rbx (u.regs.r15 + delta) pc2
    let t := movePC w .rbp n pc3
    let b := {t with flags := Flags.sub .q n 2 t.flags, rip := pc4}
    (addRegister b .rbx off pc5).regs.rsp = s.regs.rsp := rfl

private theorem begin_stack (base : Address) (n offset : Nat) (tag : UInt8) (s : Cpu) :
    (beginState base (n+1) offset tag s).regs.rsp = s.regs.rsp := by
  let v := BitVec.ofNat 64 (n+1)
  have a := offset_stack s (sitePC base 8) (sitePC base 9) (sitePC base 10)
    (sitePC base (shortBodyTarget v)) (sitePC base 13) v 5472 (BitVec.ofNat 64 offset)
  have b := body_stack (payloadBaseState base (BitVec.ofNat 64 offset) (headState base (n+1) s))
    (sitePC base 14) (sitePC base 15) (sitePC base 16) (tag.toBitVec.zeroExtend 64) 9384 (-1)
  exact b.trans a

theorem start_body (v : l.Valid d)
    (entry : SaveEntry initial) (cur : Cursor initial 7 s)
    (arg : s.regs.rdi = l.scratch.base)
    (h : Incoming l (byteView s.mem) plaintext offset)
    (exit : canonical (sitePC initial.rip 71) = true)
    (size : RLPDecode.Site.admits .message body)
    (split : plaintext.data.toList = tag :: body.data.toList)
    (sizeFree : CodeFree initial (encodedArea l).base) (offsetFree : CodeFree initial ((encodedArea l).base + 8#64))
    (lengthFree : CodeFree initial ((encodedArea l).base + 16#64))
    (valid : canonical (childPC initial.rip .copy) = true)
    (sep : ∀ j < 8, ¬l.scratch.Contains ((beginState initial.rip (body.size+1) offset tag s).regs.rsp-8#64+BitVec.ofNat 64 j))
    (outside : ∀ j < 8, ¬ProtectedByte l ((beginState initial.rip (body.size+1) offset tag s).regs.rsp-8#64+BitVec.ofNat 64 j))
    (env : CopySpace g l code (moveCall initial.rip 23 (fillState initial.rip (encodedArea l).base (beginState initial.rip (body.size+1) offset tag s)))) :
    let b := beginState initial.rip (body.size+1) offset tag s
    let u := fillState initial.rip (encodedArea l).base b
    let call := moveCall initial.rip 23 u
    ∃ trace t xs, Replay initial.rip (continuation initial) s trace call ∧ trace.length ≤ 23 ∧
      trace = (headTrace initial.rip l ++ tagTrace initial.rip l offset) ++
        (fillTrace initial.rip (encodedArea l).base ++ [⟨sitePC initial.rip 22,5,none,some (s.regs.rsp-8,8)⟩]) ∧
      Transferred g l code ((encodedArea l).base+24) (inputStart l offset+1) body.size call t xs ∧
      SameBytes (copied l (byteView s.mem) body) (byteView t.mem) l.scratch ∧
      Retained l (byteView s.mem) (byteView t.mem) ∧
      t.rip = sitePC initial.rip 23 ∧ t.ms = none ∧
      Tagged l tag t ∧ t.regs.r12 = (encodedArea l).base ∧ t.regs.rsp = s.regs.rsp := by
  let b := beginState initial.rip (body.size+1) offset tag s
  obtain ⟨run,atFill⟩ :=
    begin_run entry cur arg h exit size.1 split
  have width := (h.unpack split).2.2
  rw [width] at run atFill
  have input := begin_body (l := l) (s := s) initial.rip body.size offset tag arg
  have eq : b.mem = s.mem := (begin_args initial.rip body.size offset tag s).2.2.2
  have same : (byteView b.mem) = (byteView s.mem) := by rw [eq]
  have prior : SameBytes (byteView s.mem) (byteView b.mem) l.scratch := by
    rw [same]; exact SameBytes.refl _ v.scratch.1
  obtain ⟨trace,t,xs,jump,bound,exactTrace,path,after,keep,loc,live,held,out,sp⟩ :=
    copy_body (s := b) v h split size input prior
      entry atFill sizeFree offsetFree lengthFree valid sep outside env
  rw [same] at keep
  have stack := begin_stack initial.rip body.size offset tag s
  refine ⟨_,t,xs,run.append jump,?_,?_,path,after,keep,loc,live,held,out,sp.trans stack⟩
  · rw [List.length_append]
    change 9 + trace.length ≤ 23
    omega
  · rw [exactTrace,stack]

end Discv5.HandleMessage.X86_64
