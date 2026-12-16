import ImportedProofs.Discv5OnTalkReq.RISCV64Second

noncomputable section

namespace Discv5.Reply.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

open Discv5.Bucket.RISCV64 (OrdinaryWordWrite Stable)

/-- Loader mappings and platform grants for Reply and the calls it makes. -/
structure TalkHost (base : Address) (v : l.Valid i) (c : SendMessage.RISCV64.Context p l i (loan l code)) (initial : Machine) : Prop where
  callerValid : (callerCode base).Valid
  alignment : base.toNat % 4 = 0
  outside : ¬(callerCode base).Contains (link initial)
  callerLoaded : ImageMapped (view p initial) base linkedBytes
  profile : ∀ t, Bucket.RISCV64.Stable p initial t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧ (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRam : ∀ t, Bucket.RISCV64.Stable p initial t → ∀ a width, (width = 2 ∨ width = 4) → Span (callerCode base) a width →
    OrdinaryRead (view p t) t a width (.InstructionFetch ())
  stackWriteRam : ∀ t, Bucket.RISCV64.Stable p initial t → ∀ addr, Span (stack initial) addr 8 →
    addr.toNat % 8 = 0 → OrdinaryWordWrite t addr (p.physical addr)
  normal : ∀ addr, (stack initial).Contains addr → p.ordinary (p.physical addr)
  contiguous : ∀ addr, Span (stack initial) addr 8 → addr.toNat % 8 = 0 → ∀ i < 8,
    p.physical (addr + BitVec.ofNat 64 i) = p.physical addr + BitVec.ofNat 64 i
  disjoint : ∀ a b, (callerCode base).Contains a → (stack initial).Contains b → p.physical a ≠ p.physical b
  image : ∀ a, (callerCode base).Contains a → code a
  distinct : Unique p l code
  aligned : ∀ k, Sail.BitVec.access (childPC base k) 0 = 0#1
  prepare : ∀ t, Kept (pushState p initial base 13) t → t.mem = (pushState p initial base 13).mem →
    Ready p t base (link initial)
  finish : MsgFinish.RISCV64.ReplyMapping p (first p base initial l) (childPC base .finishMessage) code
  target : c.base = childPC base .send
  returnPC : c.stop = (sitePC base 20)
  host : ∀ t xs, MsgFinish.RISCV64.Completed (childPC base .finishMessage) (first p base initial l) t xs →
    SendMessage.RISCV64.ReplyHost v c (sendCall t base l.scratch.base)
  region : ∀ t xs, MsgFinish.RISCV64.Completed (childPC base .finishMessage) (first p base initial l) t xs →
    ∀ u, Kept t u → u.mem = t.mem → Ready p u base (link initial)
  exit : ∀ t xs, MsgFinish.RISCV64.Completed (childPC base .finishMessage) (first p base initial l) t xs →
    ∀ ys u, SendMessage.RISCV64.Execution c (sendCall t base l.scratch.base) ys u → ExitPlatform p initial u base
  fetch : ∀ q, (callerCode base).Contains q → p.executable q
  data : ∀ q, localByte l q → p.readable q ∧ p.writable q

end Discv5.Reply.RISCV64

namespace Discv5.OnTalkReq.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

variable {dest ret : Address} {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))}

theorem establish (g : Space l i id code) (a : l.isa = .riscv64)
    (u : Parameters l id dest ret s)
    (input : Reply.Before (ramView p s) l i)
    (fields : Copy.ARM64.readBytes (ramView p s) (Reply.payload l).base
      (response id).payload.length = (response id).payload)
    (m : Reply.RISCV64.TalkHost dest g.inner.valid c s) :
    Reply.RISCV64.Entry dest (response id) c s := by
  have width : (Reply.upper l).bytes = 112 := by rw [Reply.upper,a]
  have top : (stackPointer s) = level l := by unfold stackPointer; rw [u.sp]; rfl
  have low : 112 ≤ (stackPointer s).toNat := by rw [top,g.level_nat,width]; omega
  have stackEq : (Bucket.RISCV64.stack s).base = l.sp := by
    change (stackPointer s) - 112#64 = l.sp
    rw [top,level,width]
    exact BitVec.add_sub_cancel _ 112#64
  have align : (stackPointer s).toNat % 16 = 0 := by
    have h := g.inner.valid.stackAlign
    have n : l.linkBytes = 0 := by rw [Layout.linkBytes,a]; rfl
    rw [top,g.level_nat,width]
    omega
  have save : Reply.RISCV64.SaveEntry p s dest :=
    ⟨u.pc,u.sp.trans (congrArg some top.symm),low,align,u.saved,m.callerValid,m.alignment,
      m.outside,m.callerLoaded,m.profile,m.fetchRam,m.stackWriteRam,m.normal,m.contiguous,m.disjoint⟩
  have origin : Reply.RISCV64.Start p dest l i (response id) (loan l code) s :=
    ⟨g.inner,save,a,stackEq,u.work,u.kind,u.last,input,fields,m.image,m.distinct,m.aligned,m.prepare⟩
  exact ⟨⟨origin,m.finish,m.target,m.returnPC,m.host,m.region,m.exit⟩,m.fetch,m.data⟩

end Discv5.OnTalkReq.RISCV64
