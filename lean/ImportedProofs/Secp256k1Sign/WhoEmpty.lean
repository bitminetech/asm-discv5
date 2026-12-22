import ImportedProofs.Secp256k1Sign.WhoConditions

namespace Discv5.OnWhoareyou.Empty

open Crypto.Baseline (Address Region)
open Discv5.PacketEncode (Architecture Bytes)
open Discv5.SendMessage (Layout tableSlot)
open Discv5.RequestDispatch (marker record)

set_option maxRecDepth 42000
set_option maxHeartbeats 3600000

/-- A full-sized empty request table, with a 64 KiB scratch area and a
    separate action buffer. Header words are little endian. -/
def byte (q : Address) : BitVec 8 :=
  if q = 393218 then 1 else
  if q = 393226 then 1 else
  if q = 393234 then 8 else
  if q = 524289 then 8 else
  if q = 524296 then 24 else 0

def memory : Arm64.Memory :=
  ⟨fun q => some (some ⟨true,true,false,false,true⟩,byte q)⟩

def frame (isa : Architecture) (sp : Address) : Layout :=
  ⟨65536,⟨393216,65536⟩,⟨524288,2048⟩,.reply,24,isa,sp⟩

def octets (q : Address) (n : Nat) : Vector UInt8 n :=
  Vector.ofFn fun k => UInt8.ofBitVec (memory.read8 (q + BitVec.ofNat 64 k.val))

theorem octets_read (q : Address) (n : Nat) : Bytes memory q (octets q n).toList := by
  intro j _
  simp [octets]

def sender (l : Layout) : SendMessage.Input :=
  ⟨octets l.sourceId.base 32,Vector.replicate 32 0,
   ⟨.ipv4 ⟨Vector.replicate 4 1,none,some 30303,none⟩ 30303,0⟩,
   fun _ => 0,.empty,fun k => memory.read8 (l.seed.base + BitVec.ofNat 64 k.val),0,
   fun j => ⟨tableSlot memory (l.slot j).base,memory.read64 ((l.slot j).base+104),
     octets (l.writeKey j).base 16⟩,0,2048,0⟩

def initialSP : Architecture → Address
  | .x86_64 => 917512
  | _ => 917504

def input (a : Architecture) : Input :=
  let l := frame a (initialSP a)
  ⟨memory,l,sender l⟩

variable (a : Architecture)

theorem slot_zero (j : Nat) (hj : j < 32) (k : Nat) (hk : k < 152) :
    memory.read8 ((record (input a).layout j).base + BitVec.ofNat 64 k) = 0 := by
  change byte ((65536#64 + BitVec.ofNat 64 (233136 + 152*j)) + BitVec.ofNat 64 k) = 0
  have small : (65536#64 + BitVec.ofNat 64 (233136 + 152*j) + BitVec.ofNat 64 k).toNat < 393216 := by
    rw [show 65536#64 = BitVec.ofNat 64 65536 from rfl,← BitVec.ofNat_add,← BitVec.ofNat_add,BitVec.toNat_ofNat]
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  unfold byte
  split_ifs <;> first | rfl | (rename_i h; rw [h] at small; contradiction)

theorem vacant (j : Nat) (hj : j < 32) : (slots (input a) j).marker = 0 :=
  slot_zero a j hj 124 (by decide)

theorem miss : find (input a) = none := by
  suffices ∀ n start, start + n ≤ 32 →
      RequestFind.search (slots (input a)) (needleByte (input a)) start n = none from
    this 32 0 (by decide)
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro start h
    rw [RequestFind.search,RequestFind.qualifies,vacant a start (by omega)]
    exact ih (start+1) (by omega)

theorem idle : waiting (input a) = none := by
  rw [waiting,miss]; rfl

theorem unchanged : reference (input a) = [] := by
  rw [reference,idle]

theorem valid : (input a).Valid := by
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨rfl,?_,?_,?_,?_,?_,octets_read _ _,⟨fun _ => rfl,?_⟩,?_,?_,?_⟩
    all_goals try cases a <;> decide +kernel
    exact fun _ _ => ⟨⟨rfl,fun _ _ => rfl,fun _ _ => rfl⟩,rfl,octets_read _ _⟩
  · intro j h
    rw [idle] at h
    contradiction
  · cases a <;> decide +kernel
  · intro j hj
    apply RequestDispatch.readSlot_valid
    intro _
    have hz : (input a).mem.read8 ((record (input a).layout j).base + 136) = 0 := slot_zero a j hj 136 (by decide)
    rw [hz]
    decide

theorem counts : RequestsResend.Counts (input a).layout (input a).mem := by
  intro j h
  change (slots (input a) j.val).marker = 1 at h
  rw [vacant a j.val j.isLt] at h
  contradiction

end Discv5.OnWhoareyou.Empty
