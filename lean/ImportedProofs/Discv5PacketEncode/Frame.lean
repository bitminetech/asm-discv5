import ImportedProofs.Discv5PacketEncode.Layout

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Region Address)

/-- All offsets here are measured upwards from the lowest byte touched by
    the deepest call. On x86 both native return slots belong to the bound. -/
inductive Architecture where
  | arm64 | x86_64 | riscv64
  deriving DecidableEq

structure Frame where
  isa : Architecture
  sp : Address

namespace Frame

def depth (f : Frame) : Nat :=
  match f.isa with | .arm64 => 3984 | .x86_64 => 3968 | .riscv64 => 4064

def linkSize (f : Frame) : Nat := if f.isa = .x86_64 then 8 else 0
def gcmSize (f : Frame) : Nat := if f.isa = .riscv64 then 1600 else 1536
def ctrDepth (f : Frame) : Nat :=
  match f.isa with | .arm64 => 1424 | .x86_64 => 1424 | .riscv64 => 1488
def privateSize (f : Frame) : Nat :=
  match f.isa with | .arm64 => 2448 | .x86_64 => 2424 | .riscv64 => 2464

def low (f : Frame) := f.sp - BitVec.ofNat 64 f.depth
def stack (f : Frame) : Region := ⟨f.low,f.depth + f.linkSize⟩
def slot (f : Frame) (offset size : Nat) : Region := ⟨f.low + BitVec.ofNat 64 offset,size⟩
def workingSP (f : Frame) := f.sp - BitVec.ofNat 64 f.privateSize
def childSP (f : Frame) := f.workingSP - BitVec.ofNat 64 f.linkSize

def gcm (f : Frame) : Region := f.slot 0 f.gcmSize
/-- The x86 CTR wrapper reserves 1424 bytes below RSP and includes its
    eight-byte return slot in its 1432-byte exclusive allocation. -/
def ctr (f : Frame) : Region := f.slot (f.gcmSize - f.ctrDepth) (f.ctrDepth + f.linkSize)
def childLink (f : Frame) : Region := f.slot f.gcmSize f.linkSize
def parentLink (f : Frame) : Region := f.slot f.depth f.linkSize
def saved (f : Frame) : Region :=
  match f.isa with
  | .arm64 => f.slot 3888 96
  | .x86_64 => f.slot 3920 48
  | .riscv64 => f.slot 1600 112
def listStart (f : Frame) : Nat :=
  match f.isa with | .arm64 => 1536 | .x86_64 => 1544 | .riscv64 => 1712
def plain (f : Frame) := f.slot f.listStart 520
def masked (f : Frame) := f.slot (f.listStart + 520) 520
def ciphertext (f : Frame) := f.slot (f.listStart + 1040) 1304
def metadata (f : Frame) := f.slot (f.listStart + 2344) (if f.isa = .x86_64 then 24 else 0)

structure Valid (f : Frame) : Prop where
  lower : f.depth ≤ f.sp.toNat
  upper : f.sp.toNat + f.linkSize ≤ 2^64
  aligned : f.sp.toNat % 16 = f.linkSize

variable {f : Frame}

theorem partition (f : Frame) :
    f.gcmSize + f.linkSize + f.privateSize = f.depth ∧ f.ctrDepth ≤ f.gcmSize ∧
    f.depth + f.linkSize =
      (match f.isa with | .arm64 => 3984 | .x86_64 => 3976 | .riscv64 => 4064) := by
  cases f with | mk isa _ => cases isa <;> simp [gcmSize, linkSize, privateSize, depth, ctrDepth]

theorem Valid.low_address (v : Valid f) : f.low.toNat + f.depth = f.sp.toNat := by
  have below := v.lower
  have small : f.depth < 2^64 := Nat.lt_of_le_of_lt below f.sp.isLt
  rw [low,BitVec.toNat_sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  omega

theorem Valid.stack_valid (v : Valid f) : f.stack.Valid := by
  change f.low.toNat + (f.depth + f.linkSize) ≤ 2^64
  rw [← Nat.add_assoc,v.low_address]
  exact v.upper

theorem Valid.call_alignment (v : Valid f) :
    f.workingSP.toNat = f.low.toNat + f.gcmSize + f.linkSize ∧
    f.workingSP.toNat % 16 = 0 ∧ f.childSP.toNat = f.low.toNat + f.gcmSize ∧
    f.childSP.toNat % 16 = f.linkSize ∧ f.gcmSize ≤ f.childSP.toNat := by
  have top := v.low_address
  have align := v.aligned
  have sizes := (partition f).1
  have low := v.lower
  have size : f.privateSize < 2^64 := by have := f.sp.isLt; omega
  have link : f.linkSize < 2^64 := by have := f.sp.isLt; omega
  have work : f.workingSP.toNat = f.low.toNat + f.gcmSize + f.linkSize := by
    rw [workingSP, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt size]
    omega
  have child : f.childSP.toNat = f.low.toNat + f.gcmSize := by
    rw [childSP, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt link,work]
    have := f.sp.isLt
    omega
  refine ⟨work,?_,child,?_,by omega⟩
  all_goals
    cases h : f.isa <;> simp only [linkSize,privateSize,h,↓reduceIte,reduceCtorEq] at * <;> omega

theorem Valid.slice (v : Valid f) {off len : Nat} (fit : off + len ≤ f.stack.bytes)
    (inside : off < f.stack.bytes) :
    (f.slot off len).base.toNat = f.low.toNat + off ∧ (f.slot off len).Valid ∧
    (∀ a, (f.slot off len).Contains a → f.stack.Contains a) := by
  have span : f.low.toNat + f.stack.bytes ≤ 2^64 := v.stack_valid
  have addr : (f.slot off len).base.toNat = f.low.toNat + off := by
    simp only [slot, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨addr,?_,?_⟩
  · rw [Region.Valid,addr]
    change f.low.toNat + off + len ≤ _
    omega
  · intro a ha
    rw [Region.Contains,addr] at ha
    change f.low.toNat + off ≤ a.toNat ∧ a.toNat < f.low.toNat + off + len at ha
    change f.low.toNat ≤ a.toNat ∧ a.toNat < f.low.toNat + f.stack.bytes
    omega

theorem Valid.callee_slots (v : Valid f) :
    f.gcm = ⟨f.childSP - BitVec.ofNat 64 f.gcmSize,f.gcmSize⟩ ∧
    f.ctr = ⟨f.childSP - BitVec.ofNat 64 f.ctrDepth,f.ctrDepth + f.linkSize⟩ ∧
    f.childLink.base = f.childSP := by
  have child := v.call_alignment.2.2.1
  have top := v.low_address
  have small := (partition f).2.1
  have fits : f.gcmSize < 2^64 := by have := f.childSP.isLt; omega
  have less : f.ctrDepth < 2^64 := by omega
  have sub : f.gcmSize - f.ctrDepth < 2^64 := by omega
  unfold gcm ctr childLink slot
  refine ⟨?_,?_,?_⟩
  · congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt sub,
      Nat.mod_eq_of_lt less]
    omega
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits]
    omega

end Frame

end Discv5.PacketEncode
