import ImportedProofs.Discv5HandleMessage.X86_64Working

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 480000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}


open PacketEncode (SameBytes)
variable {m : Arm64.Memory} {d : SendMessage.Input} {code : Address → Prop} {g : Copy.X86_64.Grants}

theorem copy_body (v : l.Valid d) (h : Incoming l m plaintext offset)
    (split : plaintext.data.toList = tag :: body.data.toList)
    (size : RLPDecode.Site.admits .message body)
    (args : BodyArgs l tag body.size offset s)
    (prior : SameBytes m (byteView s.mem) l.scratch)
    (entry : SaveEntry initial) (cur : Cursor initial 16 s)
    (sizeFree : CodeFree initial (encodedArea l).base) (offsetFree : CodeFree initial ((encodedArea l).base + 8#64))
    (lengthFree : CodeFree initial ((encodedArea l).base + 16#64))
    (valid : canonical (childPC initial.rip .copy) = true)
    (sep : ∀ j < 8, ¬l.scratch.Contains (s.regs.rsp-8#64+BitVec.ofNat 64 j))
    (outside : ∀ j < 8, ¬ProtectedByte l (s.regs.rsp-8#64+BitVec.ofNat 64 j))
    (env : CopySpace g l code (moveCall initial.rip 23 (fillState initial.rip (encodedArea l).base s))) :
    let u := fillState initial.rip (encodedArea l).base s
    let call := moveCall initial.rip 23 u
    ∃ trace t xs, Replay initial.rip (continuation initial) s trace call ∧ trace.length ≤ 9 ∧
      trace = fillTrace initial.rip (encodedArea l).base ++ [⟨sitePC initial.rip 22,5,none,some (s.regs.rsp-8,8)⟩] ∧
      Transferred g l code ((encodedArea l).base+24) (inputStart l offset+1) body.size call t xs ∧
      SameBytes (copied l m body) (byteView t.mem) l.scratch ∧
      Retained l (byteView s.mem) (byteView t.mem) ∧
      t.rip = sitePC initial.rip 23 ∧ t.ms = none ∧
      Tagged l tag t ∧ t.regs.r12 = (encodedArea l).base ∧ t.regs.rsp = s.regs.rsp := by
  let u := fillState initial.rip (encodedArea l).base s
  have small : body.size ≤ 1279 := size.2
  obtain ⟨held,dst,sp⟩ := fill_keeps initial.rip args
  obtain ⟨run,pc⟩ := fill_run entry cur args.out sizeFree offsetFree lengthFree
  have jump := copy_body_jump entry pc valid
  have inputs := body_args (body := body) initial.rip small args.out args.src args.count
  have same := fill_agrees (n := body.size) initial.rip prior args.len
  have keep := fill_hold (base := initial.rip) v s
  rw [← sp] at sep outside
  have stack := hold_link v u.mem _ (sitePC initial.rip 23) outside
  have placed := move_preserves initial.rip 23 same sep
  obtain ⟨t,xs,path,after,retain⟩ :=
    transfer_body v h split size inputs placed pc.live env
  have ret := path.2.2.2.1
  obtain ⟨atReturn,_,live,_⟩ := move_back ret
  obtain ⟨label,out,back⟩ := body_back ret held dst
  refine ⟨_,t,xs,run.append jump,?_,by rw [sp],path,after,(keep.trans stack).trans retain,atReturn,live,label,out,back.trans sp⟩
  change 7 ≤ 9
  decide

end Discv5.HandleMessage.X86_64
