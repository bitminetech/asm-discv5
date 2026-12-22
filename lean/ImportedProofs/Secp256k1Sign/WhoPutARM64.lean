import ImportedProofs.Secp256k1Sign.WhoCache
import Equal.Discv5SessionPutARM64
import ImportedProofs.Discv5SendMessage.ARM64Find
import Proofs.Discv5DeriveKeysARM64CopyRun

namespace Discv5.OnWhoareyou.ARM64
open SendMessage (Layout tableSlot slot_address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SessionFind.ARM64 (table slotData slotAddress context request endpointBytes needle endpoint readSlot)
open Arm64 (State)
open DeriveKeys.ARM64 (copy_octets)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {j : Nat}
  {i : Input} {k : SessionKeys} {s t : State}

structure PutArgs (i : Input) (j : Nat) (s : State) : Prop where
  work : s.readReg64 .x0 = i.layout.scratch.base
  id : s.readReg64 .x1 = OnWhoareyou.request i j
  ep : s.readReg64 .x2 = OnWhoareyou.request i j+72
  write : s.readReg64 .x3 = i.layout.scratch.base+13064
  read : s.readReg64 .x4 = i.layout.scratch.base+13080

theorem put_table (args : PutArgs i j s) (data : Cache i j s.mem) :
    table s = i.layout.state + BitVec.ofNat 64 SessionFind.sessionsOffset := by
  unfold table context
  rw [args.work]
  exact congrArg (· + BitVec.ofNat 64 SessionFind.sessionsOffset) data.state

theorem put_slots (args : PutArgs i j s) (data : Cache i j s.mem) (idx : Nat) :
    slotData s idx = tableSlot s.mem (i.layout.slot idx).base := by
  unfold slotData slotAddress readSlot
  rw [put_table args data,slot_address]
  dsimp only [tableSlot,SessionFind.identifierOffset]
  rw [BitVec.add_zero]
  rfl

theorem put_selected (args : PutArgs i j s) (data : Cache i j s.mem) :
    SessionPut.ExpectedARM64.selectedAddress s = (chosenSlot i).base := by
  have id : SessionFind.ARM64.request s = field s.mem (OnWhoareyou.request i j) := by
    funext j
    unfold SessionFind.ARM64.request needle
    rw [args.id]
    rfl
  have ep : endpointBytes s = field s.mem (OnWhoareyou.request i j+72) := by
    funext j
    unfold endpointBytes endpoint
    rw [args.ep]
    rfl
  unfold SessionPut.ExpectedARM64.selectedAddress
  rw [funext (put_slots args data),id,ep,data.selection,put_table args data]
  exact slot_address i.layout (selected i)

theorem put_payload (args : PutArgs i j s) :
    SessionPut.ExpectedARM64.expectedPayload s = toInstall i j s.mem := by
  unfold SessionPut.ExpectedARM64.expectedPayload
  rw [args.work,args.id,args.ep,args.write,args.read]
  rfl

private theorem written (m : Arm64.Memory) (a : BitVec 64) (n : Nat) (value : Nat → BitVec 8)
    (bytes : Copy.ARM64.readBytes m a n = (List.range n).map value)
    (j : Nat) (fit : j < n) : m.read8 (a+BitVec.ofNat 64 j) = value j := by
  have h := copy_octets m a n
  rw [bytes,octets,List.map_map] at h
  have same := List.map_inj_left.mp h j (List.mem_range.mpr fit)
  exact congrArg UInt8.toBitVec same

theorem put_bytes (args : PutArgs i j s) (data : Cache i j s.mem)
    (keys : KeyBytes i k s.mem)
    (effect : SessionPut.ExpectedARM64.SlotEffect s t) :
    ∀ b < 112, t.mem.read8 ((chosenSlot i).base + BitVec.ofNat 64 b) =
      SessionPut.payloadByte (payload i k) b := by
  have bytes := effect.2
  rw [put_selected args data,put_payload args] at bytes
  intro b hb
  exact (written _ _ _ _ bytes b hb).trans (installed_byte data keys b)

end Discv5.OnWhoareyou.ARM64
