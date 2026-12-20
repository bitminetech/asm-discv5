import ImportedProofs.Secp256k1Sign.RecordChangePublishARM64

namespace Discv5.RecordChange.ARM64

open Arm64 Discv5.Baseline
open Discv5.EmitRecord.ARM64
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Cached action_fits)

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

open Discv5.RecordBuild.Change
open Discv5.RecordBuild (Input)

variable {actual : Nat} {s u : State}
variable {x : Input} {req : Request} {sk : Vector UInt8 32} {before saved : StateBytes}

structure EmitAccess (actual : Nat) (s : State) : Prop where
  running : s.status = .Running
  callerImage : ImageLoaded s.pc s.mem
  actionImage : Discv5.Action.ARM64.ImageLoaded (actionPC s.pc) s.mem
  zeroImage : Discv5.Zero.ARM64.ImageLoaded (Discv5.Action.ARM64.childBase (actionPC s.pc)) s.mem
  copyImage : Discv5.Copy.ARM64.ImageLoaded (copyPC s.pc) s.mem
  codeValid : ∀ r ∈ imageRegions s, r.Valid
  codeBelow : 10384 ≤ s.pc.toNat
  stackLower : 192 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  stackRead : ∀ i < 96, s.mem.canRead ((stack s).base + BitVec.ofNat 64 i) 1 = true
  stackWrite : s.mem.canWrite (stack s).base 96 = true
  actionStackRead : ∀ i < 96, s.mem.canRead ((actionStack s).base + BitVec.ofNat 64 i) 1 = true
  actionStackWrite : s.mem.canWrite (actionStack s).base 96 = true
  stateValid : (stateAddress s).toNat + 2096 ≤ 2^64
  contextRead : s.mem.canRead (stateField s) 8 = true
  lengthRead : s.mem.canRead (lengthField s) 8 = true
  inputRead : ∀ n ≤ 300, s.mem.canRead (input s).base n = true
  scratchValid : (s.readReg64 .x0).toNat + 24 ≤ 2^64
  scratchRead : s.mem.canRead (Discv5.Action.ARM64.scratchField s) 8 = true
  countRead : s.mem.canRead (Discv5.Action.ARM64.countField s) 8 = true
  capacityRead : s.mem.canRead (Discv5.Action.ARM64.buffer s) 8 = true
  scratchAligned : (Discv5.Action.ARM64.scratchField s).toNat % 8 = 0
  bufferAligned : (Discv5.Action.ARM64.buffer s).toNat % 8 = 0
  bufferValid : (Region.mk (Discv5.Action.ARM64.buffer s) actual).Valid
  sizeHeader : Discv5.Action.ARM64.capacity s = actual
  usedAligned : Discv5.Action.ARM64.used s % 8 = 0
  bufferWrite : s.mem.canWrite (Discv5.Action.ARM64.buffer s) actual = true
  stacksApart : ∀ r ∈ Discv5.Action.ARM64.loan s :: readRegions s,
    r.Disjoint (stack s) ∧ r.Disjoint (actionStack s)
  bufferApart : ∀ r ∈ readRegions s, r.Disjoint (Discv5.Action.ARM64.loan s)
  continuationAligned : (continuation s).toNat % 4 = 0
  continuationExec : s.mem.canExec (continuation s) 4 = true
  continuationOutside : ∀ r ∈ imageRegions s, ¬r.Contains (continuation s)
  continuationStable : ∀ i < 4, let a := continuation s + BitVec.ofNat 64 i
    ¬ (stack s).Contains a ∧ ¬ (actionStack s).Contains a ∧ ¬ (Discv5.Action.ARM64.loan s).Contains a

theorem emit_length
    (post : Resume before saved x req.writes sk (Action.ARM64.capacity s) (Action.ARM64.used s)
      (stateAt s.mem (stateAddress s)) 0) :
    ∃ bs, wire x req.writes sk = some bs ∧ cachedLength s = bs.size ∧ bs.size ≤ 300 := by
  obtain ⟨bs,_,yes,small,same,_⟩ := post.2 rfl
  have bytes := cached yes same small
  refine ⟨bs,yes,?_,small⟩
  exact (congrArg BitVec.toNat bytes.word).trans bytes.size

theorem EmitAccess.establish (a : EmitAccess actual s)
    (post : Resume before saved x req.writes sk (Action.ARM64.capacity s) (Action.ARM64.used s)
      (stateAt s.mem (stateAddress s)) 0)
    (room : 328 ≤ Action.ARM64.capacity s - 24 - Action.ARM64.used s) :
    Entry actual s := by
  obtain ⟨_,_,size,small⟩ := emit_length post
  have limit : cachedLength s ≤ 300 := size.trans_le small
  have header := a.sizeHeader
  have fits : Action.bufferHeader + Action.ARM64.used s ≤ actual := by
    unfold Action.bufferHeader;omega
  have state : (stateAddress s).toNat + 192 + cachedLength s ≤ 2^64 := by
    have := a.stateValid;omega
  exact ⟨a.running,a.callerImage,a.actionImage,a.zeroImage,a.copyImage,
    a.codeValid,a.codeBelow,a.stackLower,a.stackAligned,a.stackRead,
    a.stackWrite,a.actionStackRead,a.actionStackWrite,state,limit,
    a.contextRead,a.lengthRead,a.inputRead _ limit,a.scratchValid,a.scratchRead,
    a.countRead,a.capacityRead,a.scratchAligned,a.bufferAligned,a.bufferValid,
    a.sizeHeader,fits,a.usedAligned,a.bufferWrite,a.stacksApart,
    a.bufferApart,a.continuationAligned,a.continuationExec,a.continuationOutside,a.continuationStable⟩

end Discv5.RecordChange.ARM64
