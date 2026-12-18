import ImportedProofs.Discv5HandleMessage.RISCV64WriteId

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 320000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


open PacketEncode (SameBytes)
open OnPong.RISCV64 (Contiguous)
variable {d : SendMessage.Input} {code : Address → Prop}

private theorem begin_stack (base : Address) (l : Layout) (n offset : Nat) (tag : UInt8) (s : Machine) :
    (beginState base l (n+1) offset tag s).regs.get? .x2 = s.regs.get? .x2 := by
  simp (disch := decide) only [beginState,tagState,bodyState,messageTagState,payloadBaseState,
    payloadOffsetState,headState,shortBodyState,branchState,countState,plainState,
    read_put_other,advance_other]

theorem start_body (v : l.Valid d)
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 14))
    (arg : s.regs.get? .x10 = some l.scratch.base)
    (h : Incoming l (ramView p s) plaintext offset)
    (canRead : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (l.plaintext.base + 16#64))
    (size : RLPDecode.Site.admits .message body)
    (split : plaintext.data.toList = tag :: body.data.toList)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (l.plaintext.base + 8#64))
    (byte : ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (inputStart l offset))
    (grant : FillGrants p base stop (encodedArea l).base (BitVec.ofNat 64 body.size) (beginState base l (body.size+1) offset tag s))
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1)
    (length : Contiguous p ((encodedArea l).base+16#64))
    (cap : Contiguous p (encodedArea l).base)
    (off : Contiguous p ((encodedArea l).base+8#64))
    (env : CopySpace p base l code (moveCall base 37 (fillState p base (encodedArea l).base (BitVec.ofNat 64 body.size) (inputStart l offset) (BitVec.ofNat 64 (body.size+1)) (beginState base l (body.size+1) offset tag s)))) :
    let b := beginState base l (body.size+1) offset tag s
    let u := fillState p base (encodedArea l).base (BitVec.ofNat 64 body.size) (inputStart l offset) (BitVec.ofNat 64 (body.size+1)) b
    let call := moveCall base 37 u
    ∃ trace t xs, BodyReplay base stop s trace call ∧ trace.length ≤ 23 ∧
      trace = (headTrace base l ++ tagTrace base l offset) ++
        (fillTrace base (encodedArea l).base ++ [mark base 36]) ∧
      Transferred p base l code ((encodedArea l).base+24) (inputStart l offset+1) body.size call t xs ∧
      SameBytes (copied l (ramView p s) body) (ramView p t) l.scratch ∧
      Retained l (ramView p s) (ramView p t) ∧
      t.regs.get? .PC = some (sitePC base 37) ∧
      Tagged l tag t ∧ t.regs.get? .x19 = some ((encodedArea l).base) ∧ t.regs.get? .x2 = s.regs.get? .x2 := by
  let b := beginState base l (body.size+1) offset tag s
  obtain ⟨run,_,atFill⟩ :=
    begin_run region pc arg h canRead size.1 split read byte
  have width := (h.unpack split).2.2
  rw [width] at run atFill
  have input := begin_body (l := l) (s := s) base body.size offset tag
  have eq : b.mem = s.mem := (begin_args base l body.size offset tag s).2.2.2
  have same : (ramView p b) = (ramView p s) := by simp only [ramView,view,eq]
  have prior : SameBytes (ramView p s) (ramView p b) l.scratch := by
    rw [same]; exact SameBytes.refl _ v.scratch.1
  obtain ⟨trace,t,xs,jump,bound,exactTrace,path,after,keep,loc,held,out,sp⟩ :=
    copy_body (s := b) v h split size input prior
      atFill grant aligned length cap off env
  rw [same] at keep
  have stack := begin_stack base l body.size offset tag s
  refine ⟨_,t,xs,run.append jump,?_,?_,path,after,keep,loc,held,out,sp.trans stack⟩
  · rw [List.length_append]
    change 14 + trace.length ≤ 23
    omega
  · rw [exactTrace]

end Discv5.HandleMessage.RISCV64
