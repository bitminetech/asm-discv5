import ImportedProofs.Secp256k1Sign.RecordChangePublishX86_64

namespace Discv5.RecordChange.X86_64

open X86 Discv5.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.EmitRecord.X86_64
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Cached action_fits)

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

open Discv5.RecordBuild.Change
open Discv5.RecordBuild (Input)

variable {g : Grants} {actual : Nat} {s u : Cpu}
variable {x : Input} {req : Request} {sk : Vector UInt8 32} {before saved : StateBytes}

structure EmitAccess (g : Grants) (actual : Nat) (s : Cpu) : Prop where
  running : s.ms = none
  forward : s.flags.df = false
  image : ImageLoaded s.rip s.mem
  actionImage : Discv5.Action.X86_64.ImageLoaded (actionPC s.rip) s.mem
  zeroImage : Discv5.Zero.X86_64.ImageLoaded (zeroPC s.rip) s.mem
  copyImage : Discv5.Copy.X86_64.ImageLoaded (copyPC s.rip) s.mem
  codeValid : ∀ r ∈ imageRegions s, r.Valid
  codeBelow : 10096 ≤ s.rip.toNat
  stackLower : 128 ≤ s.regs.rsp.toNat
  stackAligned : s.regs.rsp.toNat % 16 = 8
  resumedSPCanonical : canonical (s.regs.rsp + 8#64) = true
  returnCanonical : canonical (continuation s) = true
  returnExec : g.executable (continuation s)
  returnApart : ∀ r ∈ stack s :: actionStack s :: Discv5.Action.X86_64.loan s :: imageRegions s,
    ¬r.Contains (continuation s)
  codeGrant : ∀ r ∈ imageRegions s, ∀ a, r.Contains a → g.executable a ∧ canonical a = true
  stackGrant : ∀ a, (stack s).Contains a ∨ (actionStack s).Contains a →
    g.readable a ∧ g.writable a ∧ canonical a = true
  readValid : ∀ r ∈ [contextWord s, lengthWord s, input s, returnSlot s], r.Valid
  readGrant : ∀ r ∈ [contextWord s, lengthWord s, input s, returnSlot s, Discv5.Action.X86_64.scratchLoan s], ∀ a,
    r.Contains a → g.readable a ∧ canonical a = true
  contextValid : s.regs.rdi.toNat + 24 ≤ 2^64
  bufferValid : (Region.mk (Discv5.Action.X86_64.buffer s) actual).Valid
  capacityHeader : Discv5.Action.X86_64.capacity s = actual
  usedAligned : Discv5.Action.X86_64.used s % 8 = 0
  actionGrant : ∀ a, (Discv5.Action.X86_64.loan s).Contains a →
    g.readable a ∧ g.writable a ∧ canonical a = true
  stacksApart : ∀ r ∈ Discv5.Action.X86_64.loan s :: readRegions s,
    r.Disjoint (stack s) ∧ r.Disjoint (actionStack s)
  bufferApart : ∀ r ∈ readRegions s, r.Disjoint (Discv5.Action.X86_64.loan s)

theorem emit_length
    (post : Resume before saved x req.writes sk (Action.X86_64.capacity s) (Action.X86_64.used s)
      (stateAt (byteView s.mem) (stateAddress s)) 0) :
    ∃ bs, wire x req.writes sk = some bs ∧ cachedLength s = bs.size ∧ bs.size ≤ 300 := by
  obtain ⟨bs,_,yes,small,same,_⟩ := post.2 rfl
  have bytes := cached yes same small
  refine ⟨bs,yes,?_,small⟩
  rw [cachedLength,byteView_read64]
  exact (congrArg BitVec.toNat bytes.word).trans bytes.size

theorem EmitAccess.establish (a : EmitAccess g actual s)
    (post : Resume before saved x req.writes sk (Action.X86_64.capacity s) (Action.X86_64.used s)
      (stateAt (byteView s.mem) (stateAddress s)) 0)
    (room : 328 ≤ Action.X86_64.capacity s - 24 - Action.X86_64.used s) :
    Entry g actual s := by
  obtain ⟨_,_,size,small⟩ := emit_length post
  have limit : cachedLength s ≤ 300 := size.trans_le small
  have header := a.capacityHeader
  have fits : Action.bufferHeader + Action.X86_64.used s ≤ actual := by
    unfold Action.bufferHeader;omega
  exact ⟨a.running,a.forward,a.image,a.actionImage,a.zeroImage,
    a.copyImage,a.codeValid,a.codeBelow,a.stackLower,a.stackAligned,
    a.resumedSPCanonical,a.returnCanonical,a.returnExec,a.returnApart,a.codeGrant,
    a.stackGrant,a.readValid,a.readGrant,limit,a.contextValid,
    a.bufferValid,a.capacityHeader,fits,a.usedAligned,a.actionGrant,
    a.stacksApart,a.bufferApart⟩

end Discv5.RecordChange.X86_64
