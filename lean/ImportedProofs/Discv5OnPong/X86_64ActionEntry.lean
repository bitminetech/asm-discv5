import ImportedProofs.Discv5OnPong.X86_64Queue
namespace Discv5.Action.X86_64
open X86 Discv5.Baseline

structure PongHost (code : Address → Prop) (grants : Grants) (s : Cpu) : Prop where
  image : ImageLoaded s.rip s.mem
  childImage : Discv5.Zero.X86_64.ImageLoaded (target s.rip) s.mem
  callerValid : (callerCode s).Valid
  childValid : (childCode s).Valid
  targetBelow : 6464 ≤ s.rip.toNat
  codeApart : (callerCode s).Disjoint (childCode s)
  resumedSPCanonical : canonical (s.regs.rsp + 8#64) = true
  returnExec : grants.executable (continuation s)
  codeGrant : ∀ addr, (callerCode s).Contains addr ∨ (childCode s).Contains addr →
    grants.executable addr ∧ canonical addr = true
  writeStack : ∀ addr, (stack s).Contains addr → grants.readable addr ∧ grants.writable addr ∧ canonical addr = true
  readReturn : ∀ addr, (returnSlot s).Contains addr → grants.readable addr ∧ canonical addr = true
  readContext : ∀ addr, (scratchLoan s).Contains addr → grants.readable addr ∧ canonical addr = true
  actionGrant : ∀ addr, (loan s).Contains addr → grants.readable addr ∧ grants.writable addr ∧ canonical addr = true
  text : ∀ q, (callerCode s).Contains q ∨ (childCode s).Contains q → code q
  outside : ¬ ((callerCode s).Contains (continuation s) ∨ (childCode s).Contains (continuation s))
  resume : code (continuation s)

end Discv5.Action.X86_64

namespace Discv5.OnPong.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

theorem action_entry {u : Cpu} {g : Action.X86_64.Grants} (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.rip .action) (sitePC initial.rip 57))
    (arg : ActionArgs l u) (data : Supplied l i d (byteView u.mem))
    (host : Action.X86_64.PongHost code g u) :
    Action.X86_64.Entry g d.capacity u := by
  have v := o.retire.valid
  obtain ⟨low,aligned,_⟩ := call.bounds o
  have head := scratch_size v
  have work : u.regs.rdi = l.scratch.base := arg.work
  have scratch (q : Address) (hit : (Action.X86_64.scratchLoan u).Contains q) : l.scratch.Contains q := by
    rw [Action.X86_64.scratchLoan,arg.field] at hit
    exact (o.retire.scratch_inside (by decide : 16+8 ≤ 65536) (by decide)).2 _ hit
  have buf (q : Address) (hit : (Action.X86_64.loan u).Contains q) : l.actions.Contains q := by
    rw [arg.loan data] at hit
    exact hit
  have apart (q : Address) (hit : (Action.X86_64.stack u).Contains q) : ¬ (code q ∨ Reply.Data l q) := by
    have sep := (call.find_stack o hit).1.separate o.envelope o.retire
    exact fun h => sep (h.imp_left Or.inl)
  have safe (q : Address) (z : code q) :
      ¬ (Action.X86_64.stack u).Contains q ∧ ¬ (Action.X86_64.loan u).Contains q :=
    ⟨fun h => apart q h (.inl z),fun h => o.envelope.apart q (.inl z) (.inr (.inr (buf q h)))⟩
  have linkFree (q : Address) (z : borrow l code q ∨ Reply.Data l q) : ¬ (Action.X86_64.returnSlot u).Contains q := by
    rw [Action.X86_64.returnSlot,call.sp]
    exact o.envelope.link_free o.retire o.arch z
  exact {
    running := call.live
    forward := call.direction
    image := host.image
    childImage := host.childImage
    callerValid := host.callerValid
    childValid := host.childValid
    targetBelow := host.targetBelow
    codeApart := host.codeApart
    stackLower := by omega
    stackAligned := aligned
    returnValid := (call.link o).1
    resumedSPCanonical := host.resumedSPCanonical
    returnCanonical := by rw [show Action.X86_64.continuation u = (sitePC initial.rip 57) from call.back]; exact o.valid _
    returnExec := host.returnExec
    returnApart := ⟨fun h => host.outside (.inl h),fun h => host.outside (.inr h),safe _ host.resume⟩
    codeGrant := host.codeGrant
    writeStack := host.writeStack
    readReturn := host.readReturn
    contextValid := by rw [work]; omega
    readContext := host.readContext
    bufferValid := by rw [arg.buffer data,← v.queue]; exact v.actions.1
    capacityHeader := arg.capacity data
    usedFits := by rw [arg.used data]; exact v.capacity
    requestHeader := by rw [arg.bytes]; decide
    requestAligned := by rw [arg.bytes]
    usedAligned := by rw [arg.used data]; exact v.aligned.2
    actionGrant := host.actionGrant
    stackApart := by
      intro q hit
      have ban := apart q hit
      have excluded := fun z => ban (.inl z)
      exact ⟨fun one => excluded (host.text q (.inl one)),fun two => excluded (host.text q (.inr two)),
        fun h => ban (.inr (.inr (.inl (scratch q h)))),fun h => ban (.inr (.inr (.inr (buf q h)))),
        fun ret => Nat.not_le.mpr (call.find_stack o hit).2 ret.1⟩
    bufferApart := by
      intro q hit
      have loan := buf q hit
      have excluded := fun (z : code q) => o.envelope.apart q (.inl z) (.inr (.inr loan))
      exact ⟨fun one => excluded (host.text q (.inl one)),fun two => excluded (host.text q (.inr two)),
        fun h => v.scratchActions q ⟨scratch q h,loan⟩,fun h => linkFree q (.inr (.inr (.inr loan))) h⟩ }

end Discv5.OnPong.X86_64
