import ImportedProofs.Discv5OnHandshake.OpenStable
import Proofs.Discv5SessionPutReference
import Proofs.Discv5SessionPutSelectionCongr

namespace Discv5.OnHandshake
open Arm64 (Memory)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SendMessage (Layout SameField SameSlot Within tableSlot offset_within offsets_apart)
open SendMessage.Layout (atOffset)
open OnMessagePacket (Intact OpenKeep)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open SessionPut (Payload inserted payloadByte)

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

def field (m : Memory) (a : Word) (k : Nat) := m.read8 (a + BitVec.ofNat 64 k)

structure Cache (l : Layout) (i : Input) (m : Memory) : Prop where
  state : m.read64 (l.scratch.base+8) = l.state
  now : m.read64 (l.scratch.base+24) = i.now
  sender : SameField (field m (l.scratch.base+176)) (bytes i.sender)
  endpoint : SameField (field m (l.scratch.base+32)) (bytes i.endpoint)
  slots : ∀ k < 256, SameSlot (tableSlot m (l.slot k).base) (i.sessions k)

structure KeyBytes (l : Layout) (i : Input) (k : SessionKeys) (m : Memory) : Prop where
  read : ∀ j < 16, field m (l.scratch.base+13064) j = (payload i k).readKey j
  write : ∀ j < 16, field m (l.scratch.base+13080) j = (payload i k).writeKey j

variable {l : Layout} {d : SendMessage.Input} {i : Input} {k : SessionKeys}
  {m n u t a : Memory} {j : Nat} {code : Word}

theorem write_address (l : Layout) (b : Nat) :
    (materialArea l).base + BitVec.ofNat 64 (16+b) =
      l.scratch.base + 13080 + BitVec.ofNat 64 b := by
  rw [BitVec.ofNat_add,← BitVec.add_assoc]
  change l.scratch.base + 13064#64 + 16#64 + _ = _
  rw [BitVec.add_assoc l.scratch.base 13064#64 16#64]; rfl

theorem direction_bytes (result : KeyResult l i j m n code)
    (success : DeriveKeys.reference (derivation i j) = some k) : KeyBytes l i k n := by
  constructor
  · intro b hb
    exact (key_octet result success b (by omega)).trans (directions success b hb).1.symm
  · intro b hb
    have byte := key_octet result success (16+b) (by omega)
    rw [write_address] at byte
    exact byte.trans (directions success b hb).2.1.symm

theorem KeyBytes.through_open (data : KeyBytes l i k m) (v : l.Valid d)
    (before : Intact l m n) (run : OpenKeep l n u) (after : Intact l u t) :
    KeyBytes l i k t := by
  have room := v.room
  have within : Within (materialArea l) l.scratch :=
    offset_within (off := 13064) (n := 32) v.scratch.1 (by omega) (by decide)
  have apart : l.plaintext.Disjoint (materialArea l) :=
    offsets_apart (off := 5472) (n := 1304) (other := 13064) (size := 32)
      v.scratch.1 (by decide) (by omega) (by decide) (by decide)
  have step (b : Nat) (h : b < 32) :
      t.read8 ((materialArea l).base + BitVec.ofNat 64 b) =
      m.read8 ((materialArea l).base + BitVec.ofNat 64 b) := by
    have hit := caller_region_contains_offset _ within.1 b h
    have packet := within.2 _ hit
    exact (after _ (.inl packet)).trans ((run _ (.inl (.inl packet))
      (fun bad => apart _ ⟨bad,hit⟩)).trans (before _ (.inl packet)))
  refine ⟨fun b h => (step b (by omega)).trans (data.read b h),?_⟩
  intro b h
  have eq := step (16+b) (by omega)
  rw [write_address] at eq
  exact eq.trans (data.write b h)

theorem selected_bound (i : Input) : selected i < 256 :=
  SessionPut.selected_bound _ _ _

def chosenSlot (l : Layout) (i : Input) := l.slot (selected i)

theorem chosen_inside (v : l.Valid d) (i : Input) : Within (chosenSlot l i) l.stateArea :=
  (Layout.slot_inside v (selected_bound i)).trans (Layout.session_inside v)

theorem Cache.selection (data : Cache l i m) :
    SessionPut.selected (fun j => tableSlot m (l.slot j).base)
      (field m (l.scratch.base+176)) (field m (l.scratch.base+32)) = selected i :=
  SessionPut.selected_congr_bounded _ _ _ _ _ _ (fun j h =>
    ⟨(data.slots j h).marker,(data.slots j h).id,(data.slots j h).endpoint⟩)
    data.sender data.endpoint

def toInstall (l : Layout) (m : Memory) :=
  inserted (field m (l.scratch.base+176)) (field m (l.scratch.base+32))
    (field m (l.scratch.base+13080)) (field m (l.scratch.base+13064))
    (m.read64 (l.scratch.base+24))

theorem installed_byte (cache : Cache l i m) (keys : KeyBytes l i k m) (b : Nat) :
    payloadByte (toInstall l m) b = payloadByte (payload i k) b := by
  unfold payloadByte
  split
  · exact cache.sender b (by omega)
  split
  · exact cache.endpoint _ (by omega)
  split
  · simp only [toInstall,payload,inserted,cache.now]
  split
  · exact keys.write _ (by omega)
  split
  · exact keys.read _ (by omega)
  · rfl

structure Installed (l : Layout) (i : Input) (k : SessionKeys) (m n : Memory) : Prop where
  content : ∀ b < 112, n.read8 ((chosenSlot l i).base + BitVec.ofNat 64 b) = payloadByte (payload i k) b
  unchanged : Retain l (chosenSlot l i) m n
  frame : PacketEncode.SameBytes m n (OnMessagePacket.saves l)

end Discv5.OnHandshake
