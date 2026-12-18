import ImportedProofs.Discv5HandleMessage.RISCV64Working

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 220000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


open PacketEncode (SameBytes)
open OnPong.RISCV64 (Contiguous)
variable {m : Arm64.Memory} {d : SendMessage.Input} {code : Address → Prop}

private theorem args_ready {dst src count : Address} (h : RegionReady p s base stop) :
    RegionReady p (copyBodyArgsState base dst src count s) base stop := by
  have k : Kept s (copyBodyArgsState base dst src count s) :=
    advance_kept (advance_kept (advance_kept (.refl s) _ .x10 _ rfl) _ .x11 _ rfl) _ .x12 _ rfl
  exact fun t e eq => h t (k.trans e) eq

private theorem finish_body (v : l.Valid d) (h : Incoming l m plaintext offset)
    (split : plaintext.data.toList = tag :: body.data.toList)
    (size : RLPDecode.Site.admits .message body)
    (held : Tagged l tag s) (dst : s.regs.get? .x19 = some (encodedArea l).base)
    (inputs : OnPong.RISCV64.CopyArgs ((encodedArea l).base+24) (inputStart l offset+1)
      body.size (moveCall base 37 s))
    (same : SameBytes (stage l m body.size) (ramView p s) l.scratch)
    (env : CopySpace p base l code (moveCall base 37 s)) :
    ∃ t xs, Transferred p base l code ((encodedArea l).base+24) (inputStart l offset+1)
        body.size (moveCall base 37 s) t xs ∧
      SameBytes (copied l m body) (ramView p t) l.scratch ∧
      Retained l (ramView p s) (ramView p t) ∧
      t.regs.get? .PC = some (sitePC base 37) ∧
      Tagged l tag t ∧ t.regs.get? .x19 = some (encodedArea l).base ∧ t.regs.get? .x2 = s.regs.get? .x2 := by
  obtain ⟨t,xs,path,after,retain⟩ :=
    transfer_body v h split size inputs same env
  have ret := path.2.2.2.1
  exact ⟨t,xs,path,after,retain,(move_back ret).1,body_back ret held dst⟩

theorem copy_body (v : l.Valid d) (h : Incoming l m plaintext offset)
    (split : plaintext.data.toList = tag :: body.data.toList)
    (size : RLPDecode.Site.admits .message body)
    (args : BodyArgs l tag body.size offset s)
    (prior : SameBytes m (ramView p s) l.scratch)
    (cur : s.regs.get? .PC = some (sitePC base 28))
    (grant : FillGrants p base stop (encodedArea l).base (BitVec.ofNat 64 body.size) s)
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1)
    (length : Contiguous p ((encodedArea l).base+16#64))
    (cap : Contiguous p (encodedArea l).base)
    (off : Contiguous p ((encodedArea l).base+8#64))
    (env : CopySpace p base l code (moveCall base 37 (fillState p base (encodedArea l).base (BitVec.ofNat 64 body.size) (inputStart l offset) (BitVec.ofNat 64 (body.size+1)) s))) :
    let u := fillState p base (encodedArea l).base (BitVec.ofNat 64 body.size) (inputStart l offset) (BitVec.ofNat 64 (body.size+1)) s
    let call := moveCall base 37 u
    ∃ trace t xs, BodyReplay base stop s trace call ∧ trace.length ≤ 9 ∧
      trace = fillTrace base (encodedArea l).base ++ [mark base 36] ∧
      Transferred p base l code ((encodedArea l).base+24) (inputStart l offset+1) body.size call t xs ∧
      SameBytes (copied l m body) (ramView p t) l.scratch ∧
      Retained l (ramView p s) (ramView p t) ∧
      t.regs.get? .PC = some (sitePC base 37) ∧
      Tagged l tag t ∧ t.regs.get? .x19 = some ((encodedArea l).base) ∧ t.regs.get? .x2 = s.regs.get? .x2 := by
  let u := fillState p base (encodedArea l).base (BitVec.ofNat 64 body.size) (inputStart l offset) (BitVec.ofNat 64 (body.size+1)) s
  have small : body.size ≤ 1279 := size.2
  obtain ⟨held,dst,sp⟩ := fill_keeps (p := p) base args
  obtain ⟨run,_,pc⟩ := fill_run grant cur args.out args.len args.src args.count
  have region : RegionReady p u base stop := args_ready grant.afterOffset
  have jump := copy_body_jump region pc aligned
  have inputs := body_args (body := body) (p := p) base l s small offset
  have same := fill_agrees (n := body.size) (base := base) (inputStart l offset)
    (BitVec.ofNat 64 (body.size+1)) prior
    (word_map env.distinct length (encoded_slot v (k := 16) (by decide)).inside)
    (word_map env.distinct cap (encoded_base v).inside)
    (word_map env.distinct off (encoded_slot v (k := 8) (by decide)).inside)
  have keep := fill_hold (s := s) (base := base) v env.distinct
    (BitVec.ofNat 64 body.size) (inputStart l offset) (BitVec.ofNat 64 (body.size+1)) length cap off
  obtain ⟨t,xs,path,after,retain,atReturn,label,out,back⟩ :=
    finish_body (s := u) v h split size held dst inputs same env
  refine ⟨_,t,xs,run.append jump,?_,rfl,path,after,keep.trans retain,atReturn,label,out,back.trans sp⟩
  change 9 ≤ 9
  decide

end Discv5.HandleMessage.RISCV64
