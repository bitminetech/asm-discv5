import ImportedProofs.Discv5HandleMessage.ARM64Working

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 480000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open PacketEncode (SameBytes)
variable {m : Arm64.Memory} {d : SendMessage.Input} {code : Address → Prop}

theorem copy_body (v : l.Valid d) (h : Incoming l m plaintext offset)
    (split : plaintext.data.toList = tag :: body.data.toList)
    (size : RLPDecode.Site.admits .message body)
    (args : BodyArgs l tag body.size offset s)
    (prior : SameBytes m s.mem l.scratch)
    (entry : SaveEntry initial) (cur : Cursor initial 19 s)
    (lengthWrite : s.mem.canWrite ((encodedArea l).base + 16#64) 8 = true)
    (sizeWrite : (s.mem.write64 ((encodedArea l).base + 16#64) (BitVec.ofNat 64 body.size)).canWrite (encodedArea l).base 8 = true)
    (offsetWrite : ((s.mem.write64 ((encodedArea l).base + 16#64) (BitVec.ofNat 64 body.size)).write64 (encodedArea l).base 1304).canWrite ((encodedArea l).base + 8#64) 8 = true)
    (sizeFree : CodeFree initial (encodedArea l).base) (offsetFree : CodeFree initial ((encodedArea l).base + 8#64))
    (lengthFree : CodeFree initial ((encodedArea l).base + 16#64))
    (env : CopySpace l code (moveCall initial.pc 28 (fillState initial.pc (encodedArea l).base (BitVec.ofNat 64 body.size) s))) :
    let u := fillState initial.pc (encodedArea l).base (BitVec.ofNat 64 body.size) s
    let call := moveCall initial.pc 28 u
    ∃ trace t xs, Replay initial.pc (continuation initial) s trace call ∧ trace.length ≤ 9 ∧
      trace = fillTrace initial.pc (encodedArea l).base ++ [mark initial.pc 27] ∧
      Transferred l code ((encodedArea l).base+24) (inputStart l offset+1) body.size call t xs ∧
      SameBytes (copied l m body) t.mem l.scratch ∧
      Retained l s.mem t.mem ∧
      t.pc = sitePC initial.pc 28 ∧ t.status = .Running ∧
      Tagged l tag t ∧ t.readReg64 (.gpr 21) = (encodedArea l).base ∧ t.sp = s.sp := by
  let u := fillState initial.pc (encodedArea l).base (BitVec.ofNat 64 body.size) s
  have small : body.size ≤ 1279 := size.2
  obtain ⟨held,dst,sp⟩ := fill_keeps initial.pc args
  obtain ⟨run,pc⟩ := fill_run entry cur args.out args.len lengthWrite sizeWrite offsetWrite
    sizeFree offsetFree lengthFree
  have jump := copy_body_jump entry pc
  have inputs := body_args (body := body) initial.pc small args.out args.src args.count
  have same := fill_agrees (n := body.size) initial.pc prior
  have keep := fill_hold (base := initial.pc) (s := s) v (BitVec.ofNat 64 body.size)
  obtain ⟨t,xs,path,after,retain⟩ :=
    transfer_body v h split size inputs same pc.live env
  have ret := path.2.2.2.1
  obtain ⟨atReturn,_,live,_⟩ := move_back ret
  obtain ⟨label,out,back⟩ := body_back ret held dst
  refine ⟨_,t,xs,run.append jump,?_,rfl,path,after,keep.trans retain,atReturn,live,label,out,back.trans sp⟩
  change 9 ≤ 9
  decide

end Discv5.HandleMessage.ARM64
