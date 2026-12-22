import ImportedProofs.Secp256k1Sign.WhoCarry
import Proofs.Discv5DeriveKeysReference
import Proofs.Discv5SessionPutReference
import Proofs.Discv5SessionPutSelectionCongr
import ImportedProofs.Discv5SendMessage.Lookup

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Region)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SendMessage (SameField SameSlot tableSlot Word)
open DeriveKeys (material splitKeys)
open AES128GHASH.RV64 (octets)
open SessionPut (inserted payloadByte)

set_option maxRecDepth 24000
set_option maxHeartbeats 1300000

/-- SessionPut starts from counter zero. The wrapper stores one after
the slot has been returned, before drawing the handshake IV. -/
def payload (i : Input) (keys : SessionKeys) : SessionPut.Payload :=
  inserted i.send.idByte i.send.endpointByte (fun k => keys.initiatorKey[k]!.toBitVec)
    (fun k => keys.recipientKey[k]!.toBitVec) i.send.now

theorem installed (i : Input) (keys : SessionKeys) :
    installation i keys = {payload i keys with counter := 1} := rfl

variable {i : Input} {j : Nat} {keys : SessionKeys}

theorem lengths (h : DeriveKeys.reference (derivation i j) = some keys) :
    keys.initiatorKey.size = 16 ∧ keys.recipientKey.size = 16 := by
  obtain ⟨code,secret,call⟩ := DeriveKeys.ecdh_total (derivation i j)
  rw [(DeriveKeys.linked_reference call).1] at h
  cases secret with
  | none => contradiction
  | some secret =>
    have eq : splitKeys (material (derivation i j) secret) = keys := Option.some.inj h
    rw [← eq]
    simp [splitKeys, ByteArray.size_extract, DeriveKeys.material_size]

theorem directions (h : DeriveKeys.reference (derivation i j) = some keys) (k : Nat) (hk : k < 16) :
    (payload i keys).writeKey k = (DeriveKeys.encode keys)[k]!.toBitVec ∧
    (payload i keys).readKey k = (DeriveKeys.encode keys)[16+k]!.toBitVec ∧
    (payload i keys).writeKey k = (writeKey keys)[k].toBitVec := by
  obtain ⟨left,right⟩ := lengths h
  have len : (DeriveKeys.encode keys).size = 32 := by simp [DeriveKeys.encode, left, right]
  have first : k < keys.initiatorKey.size := by omega
  have last : k < keys.recipientKey.size := by omega
  have one : k < (DeriveKeys.encode keys).size := by omega
  have two : 16+k < (DeriveKeys.encode keys).size := by omega
  simp only [payload, SessionPut.inserted, writeKey, Vector.getElem_ofFn,
    getElem!_pos keys.initiatorKey k first, getElem!_pos keys.recipientKey k last,
    getElem!_pos (DeriveKeys.encode keys) k one, getElem!_pos (DeriveKeys.encode keys) (16+k) two]
  simp [DeriveKeys.encode, left, hk]
  rw [ByteArray.getElem_append_right (by omega)]
  simp [left]


variable {m n : Memory} {slot : Nat} {code : Word}

def materialArea (i : Input) : Region := ⟨i.layout.scratch.base + 13064,32⟩

theorem key_octet (result : Derived i slot n code)
    (success : DeriveKeys.reference (derivation i slot) = some keys)
    (j : Nat) (h : j < 32) :
    n.read8 ((materialArea i).base + BitVec.ofNat 64 j) =
      (DeriveKeys.encode keys)[j]!.toBitVec := by
  have ok : octets n (materialArea i).base 32 = (DeriveKeys.encode keys).data.toList :=
    result.encoded keys success
  have size : (DeriveKeys.encode keys).size = 32 := by
    obtain ⟨a,b⟩ := lengths success
    simp [DeriveKeys.encode,a,b]
  have idx : j < (DeriveKeys.encode keys).size := by omega
  have eq := congrArg (fun xs => xs[j]!) ok
  have fit : j < (octets n (materialArea i).base 32).length := by simpa [octets] using h
  have fit' : j < (DeriveKeys.encode keys).data.toList.length := by
    rw [Array.length_toList]; exact idx
  simp only [getElem!_pos (octets n (materialArea i).base 32) j fit,
    getElem!_pos (DeriveKeys.encode keys).data.toList j fit',Array.getElem_toList] at eq
  rw [getElem!_pos (DeriveKeys.encode keys) j idx]
  simp only [octets,List.getElem_map,List.getElem_range] at eq
  exact congrArg UInt8.toBitVec eq

def field (m : Memory) (a : Word) (k : Nat) := m.read8 (a + BitVec.ofNat 64 k)

structure Cache (i : Input) (j : Nat) (m : Memory) : Prop where
  state : m.read64 (i.layout.scratch.base+8) = i.layout.state
  now : m.read64 (i.layout.scratch.base+24) = i.send.now
  sender : SameField (field m (request i j)) i.send.idByte
  endpoint : SameField (field m (request i j+72)) i.send.endpointByte
  slots : ∀ k < 256, SameSlot (tableSlot m (i.layout.slot k).base) (i.send.sessions k).slot

structure KeyBytes (i : Input) (k : SessionKeys) (m : Memory) : Prop where
  write : ∀ j < 16, field m (i.layout.scratch.base+13064) j = (payload i k).writeKey j
  read : ∀ j < 16, field m (i.layout.scratch.base+13080) j = (payload i k).readKey j

variable {k : SessionKeys}

theorem read_address (i : Input) (b : Nat) :
    (materialArea i).base + BitVec.ofNat 64 (16+b) =
      i.layout.scratch.base + 13080 + BitVec.ofNat 64 b := by
  rw [BitVec.ofNat_add,← BitVec.add_assoc]
  change i.layout.scratch.base + 13064#64 + 16#64 + _ = _
  rw [BitVec.add_assoc i.layout.scratch.base 13064#64 16#64]; rfl

theorem direction_bytes (result : Derived i j n code)
    (success : DeriveKeys.reference (derivation i j) = some k) : KeyBytes i k n := by
  constructor
  · intro b hb
    exact (key_octet result success b (by omega)).trans (directions success b hb).1.symm
  · intro b hb
    have byte := key_octet result success (16+b) (by omega)
    rw [read_address] at byte
    exact byte.trans (directions success b hb).2.1.symm

def chosenSlot (i : Input) := i.layout.slot (selected i)

theorem Cache.selection (data : Cache i j m) :
    SessionPut.selected (fun j => tableSlot m (i.layout.slot j).base)
      (field m (request i j)) (field m (request i j+72)) = selected i :=
  SessionPut.selected_congr_bounded _ _ _ _ _ _ (fun j h =>
    ⟨(data.slots j h).marker,(data.slots j h).id,(data.slots j h).endpoint⟩)
    data.sender data.endpoint

def toInstall (i : Input) (j : Nat) (m : Memory) :=
  inserted (field m (request i j)) (field m (request i j+72))
    (field m (i.layout.scratch.base+13064)) (field m (i.layout.scratch.base+13080))
    (m.read64 (i.layout.scratch.base+24))

theorem installed_byte (cache : Cache i j m) (keys : KeyBytes i k m) (b : Nat) :
    payloadByte (toInstall i j m) b = payloadByte (payload i k) b := by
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

end Discv5.OnWhoareyou
