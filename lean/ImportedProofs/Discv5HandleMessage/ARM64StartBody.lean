import ImportedProofs.Discv5HandleMessage.ARM64WriteId

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 320000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open PacketEncode (SameBytes)
variable {d : SendMessage.Input} {code : Address → Prop}

private theorem begin_stack (base : Address) (n offset : Nat) (tag : UInt8) (s : State) :
    (beginState base (n+1) offset tag s).sp = s.sp := by
  rfl

theorem start_body (v : l.Valid d)
    (entry : SaveEntry initial) (cur : Cursor initial 7 s)
    (arg : s.readReg64 (.gpr 0) = l.scratch.base)
    (h : Incoming l s.mem plaintext offset)
    (canRead : s.mem.canRead (l.plaintext.base + 16#64) 8 = true)
    (size : RLPDecode.Site.admits .message body)
    (split : plaintext.data.toList = tag :: body.data.toList)
    (read : s.mem.canRead (l.plaintext.base + 8#64) 8 = true)
    (byte : s.mem.canRead (inputStart l offset) 1 = true)
    (lengthWrite : (beginState initial.pc (body.size+1) offset tag s).mem.canWrite ((encodedArea l).base + 16#64) 8 = true)
    (sizeWrite : ((beginState initial.pc (body.size+1) offset tag s).mem.write64 ((encodedArea l).base + 16#64) (BitVec.ofNat 64 body.size)).canWrite (encodedArea l).base 8 = true)
    (offsetWrite : (((beginState initial.pc (body.size+1) offset tag s).mem.write64 ((encodedArea l).base + 16#64) (BitVec.ofNat 64 body.size)).write64 (encodedArea l).base 1304).canWrite ((encodedArea l).base + 8#64) 8 = true)
    (sizeFree : CodeFree initial (encodedArea l).base) (offsetFree : CodeFree initial ((encodedArea l).base + 8#64))
    (lengthFree : CodeFree initial ((encodedArea l).base + 16#64))
    (env : CopySpace l code (moveCall initial.pc 28 (fillState initial.pc (encodedArea l).base (BitVec.ofNat 64 body.size) (beginState initial.pc (body.size+1) offset tag s)))) :
    let b := beginState initial.pc (body.size+1) offset tag s
    let u := fillState initial.pc (encodedArea l).base (BitVec.ofNat 64 body.size) b
    let call := moveCall initial.pc 28 u
    ∃ trace t xs, Replay initial.pc (continuation initial) s trace call ∧ trace.length ≤ 23 ∧
      trace = (headTrace initial.pc l ++ tagTrace initial.pc l offset) ++
        (fillTrace initial.pc (encodedArea l).base ++ [mark initial.pc 27]) ∧
      Transferred l code ((encodedArea l).base+24) (inputStart l offset+1) body.size call t xs ∧
      SameBytes (copied l s.mem body) t.mem l.scratch ∧
      Retained l s.mem t.mem ∧
      t.pc = sitePC initial.pc 28 ∧ t.status = .Running ∧
      Tagged l tag t ∧ t.readReg64 (.gpr 21) = (encodedArea l).base ∧ t.sp = s.sp := by
  let b := beginState initial.pc (body.size+1) offset tag s
  obtain ⟨run,atFill⟩ :=
    begin_run entry cur arg h canRead size.1 split read byte
  have width := (h.unpack split).2.2
  rw [width] at run atFill
  have input := begin_body (l := l) (s := s) initial.pc body.size offset tag arg
  have eq : b.mem = s.mem := (begin_args initial.pc body.size offset tag s).2.2.2
  have same : b.mem = s.mem := by exact eq
  have prior : SameBytes s.mem b.mem l.scratch := by
    rw [same]; exact SameBytes.refl _ v.scratch.1
  obtain ⟨trace,t,xs,jump,bound,exactTrace,path,after,keep,loc,live,held,out,sp⟩ :=
    copy_body (s := b) v h split size input prior
      entry atFill lengthWrite sizeWrite offsetWrite sizeFree offsetFree lengthFree env
  rw [same] at keep
  have stack := begin_stack initial.pc body.size offset tag s
  refine ⟨_,t,xs,run.append jump,?_,?_,path,after,keep,loc,live,held,out,sp.trans stack⟩
  · rw [List.length_append]
    change 12 + trace.length ≤ 23
    omega
  · rw [exactTrace]

end Discv5.HandleMessage.ARM64
