import ImportedProofs.Secp256k1Sign.RecordChangePublishRISCV64

namespace Discv5.RecordChange.RISCV64

open Crypto.RISCV64 Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.Reseed.RISCV64 (readView readView_bytes)
open Discv5.EmitRecord.RISCV64
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Cached action_fits)

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (stackPointer savedGpr)
open Discv5.RecordBuild.Change
open Discv5.RecordBuild (Input)

variable {p : Placement} {base : Address} {actual : Nat} {s u : Machine}
variable {x : Input} {req : Request} {sk : Vector UInt8 32} {before saved : StateBytes} {m : Arm64.Memory}

structure EmitAccess (p : Placement) (actual : Nat) (s : Machine) (base : Address) : Prop where
  platform : Boundary p s base
  pc : s.regs.get? .PC = some base
  alignment : base.toNat % 4 = 0
  callerValid : (callerCode base).Valid
  callerLoaded : Loaded (view p s) base
  actionValid : (Discv5.Action.RISCV64.callerCode (actionPC base)).Valid
  actionLoaded : Discv5.Action.RISCV64.Loaded p s (actionPC base)
  zeroValid : (Discv5.Action.RISCV64.calleeCode (actionPC base)).Valid
  zeroLoaded : Discv5.Zero.RISCV64.CodeLoaded (Discv5.Action.RISCV64.zeroPlacement p) s
    (Discv5.Action.RISCV64.target (actionPC base))
  copyValid : (Discv5.Copy.RISCV64.codeRegion (copyPC base)).Valid
  copyLoaded : Discv5.Copy.RISCV64.CodeLoaded (copyPlacement p) (copyPC base) s
  codeBelow : 9072 ≤ base.toNat
  stackReg : s.regs.get? .x2 = some (stackPointer s)
  stackAligned : (stackPointer s).toNat % 16 = 0
  stackLower : 224 ≤ (stackPointer s).toNat
  stackApart : ∀ a, PrivateStack s a → ¬ TextLoan base a ∧ ¬ ReadOnly p s a ∧
    ¬ (Discv5.Action.RISCV64.bufferLoan p s).Contains a
  bufferApart : ∀ a, (Discv5.Action.RISCV64.bufferLoan p s).Contains a →
    ¬ TextLoan base a ∧ ¬ ReadOnly p s a
  scratchReg : s.regs.get? .x10 = some (Discv5.Action.RISCV64.argScratch s)
  contextValid : (Discv5.Action.RISCV64.argScratch s).toNat + 24 ≤ 2^64
  scratchAligned : (Discv5.Action.RISCV64.argScratch s).toNat % 8 = 0
  stateValid : (stateLoan s).Valid
  lengthValid : (lengthLoan p s).Valid
  lengthAligned : (lengthField p s).toNat % 8 = 0
  prefixValid : (stateAddress p s).toNat + 2096 ≤ 2^64
  bufferValid : (Region.mk (Discv5.Action.RISCV64.buffer p s) actual).Valid
  bufferAligned : (Discv5.Action.RISCV64.buffer p s).toNat % 8 = 0
  capacityHeader : Discv5.Action.RISCV64.capacity p s = actual
  usedAligned : Discv5.Action.RISCV64.used p s % 8 = 0
  linkReg : s.regs.get? .x1 = some (link s)
  linkAligned : (link s).toNat % 2 = 0
  linkExecutable : p.executable (link s)
  linkApart : ¬ TextLoan base (link s) ∧ ¬ CanWrite p s (link s)
  saved : ∀ i < 13, ∃ value, savedGpr s i = some value

theorem emit_length
    (mapped : MappedCache p s m)
    (post : Resume before saved x req.writes sk (Action.RISCV64.capacity p s) (Action.RISCV64.used p s)
      (stateAt m (stateAddress p s)) 0) :
    ∃ bs, wire x req.writes sk = some bs ∧ cachedLength p s = bs.size ∧ bs.size ≤ 300 := by
  obtain ⟨bs,_,yes,small,same,_⟩ := post.2 rfl
  have bytes := cached yes same small
  refine ⟨bs,yes,?_,small⟩
  have word := SetEndpoint.RISCV64.mappedBytes_congr_at
    (m := view p s) (n := readView m (fun _ => True) (fun _ => True))
    (lengthField p s) 8 (fun i hi => by
      simpa only [stateAt,BitVec.ofNat_add,← BitVec.add_assoc] using mapped (184 + i) (by omega))
  rw [readView_bytes,SailPort.readValue_eight] at word
  exact congrArg BitVec.toNat (word.trans bytes.word) |>.trans bytes.size

theorem EmitAccess.establish (a : EmitAccess p actual s base)
    (mapped : MappedCache p s m)
    (post : Resume before saved x req.writes sk (Action.RISCV64.capacity p s) (Action.RISCV64.used p s)
      (stateAt m (stateAddress p s)) 0)
    (room : 328 ≤ Action.RISCV64.capacity p s - 24 - Action.RISCV64.used p s) :
    Entry p actual s base := by
  obtain ⟨_,_,size,small⟩ := emit_length mapped post
  have limit : cachedLength p s ≤ 300 := size.trans_le small
  have header := a.capacityHeader
  have fits : Action.bufferHeader + Action.RISCV64.used p s ≤ actual := by
    unfold Action.bufferHeader;omega
  have valid : (input p s).Valid := by
    have := a.prefixValid
    simp only [Region.Valid,input,BitVec.toNat_add]
    have bound := Nat.mod_le ((stateAddress p s).toNat + 192) (2^64)
    change ((stateAddress p s).toNat + 192) % 2^64 + cachedLength p s ≤ 2^64
    omega
  exact ⟨a.platform,a.pc,a.alignment,a.callerValid,a.callerLoaded,
    a.actionValid,a.actionLoaded,a.zeroValid,a.zeroLoaded,a.copyValid,
    a.copyLoaded,a.codeBelow,a.stackReg,a.stackAligned,a.stackLower,
    a.stackApart,a.bufferApart,a.scratchReg,a.contextValid,a.scratchAligned,
    a.stateValid,a.lengthValid,a.lengthAligned,valid,limit,
    a.bufferValid,a.bufferAligned,a.capacityHeader,fits,a.usedAligned,
    a.linkReg,a.linkAligned,a.linkExecutable,a.linkApart,a.saved⟩

end Discv5.RecordChange.RISCV64
