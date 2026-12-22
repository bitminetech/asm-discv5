import ImportedProofs.Secp256k1Sign.WhoCache
import Equal.Discv5SessionPutX86_64
import ImportedProofs.Discv5SendMessage.X86_64Find
import Proofs.Discv5DeriveKeysX86_64CopyRun

namespace Discv5.OnWhoareyou.X86_64
open SendMessage (Layout tableSlot slot_address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SessionFind.X86_64 (table slotData slotAddress context request endpointBytes needle endpoint)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open DeriveKeys.X86_64 (copy_octets)
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {j : Nat}
  {i : Input} {k : SessionKeys} {s t : Cpu}

structure PutArgs (i : Input) (j : Nat) (s : Cpu) : Prop where
  work : s.regs.rdi = i.layout.scratch.base
  id : s.regs.rsi = OnWhoareyou.request i j
  ep : s.regs.rdx = OnWhoareyou.request i j+72
  write : s.regs.rcx = i.layout.scratch.base+13064
  read : s.regs.r8 = i.layout.scratch.base+13080

theorem put_table (args : PutArgs i j s) (data : Cache i j (byteView s.mem)) :
    table s = i.layout.state + BitVec.ofNat 64 SessionFind.sessionsOffset := by
  unfold table context
  rw [args.work,byteView_read64]
  exact congrArg (· + BitVec.ofNat 64 SessionFind.sessionsOffset) data.state

theorem put_slots (args : PutArgs i j s) (data : Cache i j (byteView s.mem)) (idx : Nat) :
    slotData s idx = tableSlot (byteView s.mem) (i.layout.slot idx).base := by
  unfold slotData slotAddress
  rw [put_table args data,slot_address]
  dsimp only [tableSlot]
  rw [byteView_read64,BitVec.add_zero]
  rfl

theorem put_selected (args : PutArgs i j s) (data : Cache i j (byteView s.mem)) :
    SessionPut.ExpectedX86_64.selectedAddress s = (chosenSlot i).base := by
  have id : SessionFind.X86_64.request s = field (byteView s.mem) (OnWhoareyou.request i j) := by
    funext j
    unfold SessionFind.X86_64.request needle
    rw [args.id]
    rfl
  have ep : endpointBytes s = field (byteView s.mem) (OnWhoareyou.request i j+72) := by
    funext j
    unfold endpointBytes endpoint
    rw [args.ep]
    rfl
  unfold SessionPut.ExpectedX86_64.selectedAddress
  rw [funext (put_slots args data),id,ep,data.selection,put_table args data]
  exact slot_address i.layout (selected i)

theorem put_payload (args : PutArgs i j s) :
    SessionPut.ExpectedX86_64.expectedPayload s = toInstall i j (byteView s.mem) := by
  unfold SessionPut.ExpectedX86_64.expectedPayload
  rw [args.work,args.id,args.ep,args.write,args.read,byteView_read64]
  rfl

private theorem written (m : Mem) (a : BitVec 64) (n : Nat) (value : Nat → BitVec 8)
    (bytes : Copy.X86_64.readBytes m a n = (List.range n).map value)
    (j : Nat) (fit : j < n) : (byteView m).read8 (a+BitVec.ofNat 64 j) = value j := by
  have h := copy_octets m a n
  rw [bytes,octets,List.map_map] at h
  have same := List.map_inj_left.mp h j (List.mem_range.mpr fit)
  exact congrArg UInt8.toBitVec same

theorem put_bytes (args : PutArgs i j s) (data : Cache i j (byteView s.mem))
    (keys : KeyBytes i k (byteView s.mem))
    (effect : SessionPut.ExpectedX86_64.SlotEffect s t) :
    ∀ b < 112, (byteView t.mem).read8 ((chosenSlot i).base + BitVec.ofNat 64 b) =
      SessionPut.payloadByte (payload i k) b := by
  have bytes := effect.2
  rw [put_selected args data,put_payload args] at bytes
  intro b hb
  exact (written _ _ _ _ bytes b hb).trans (installed_byte data keys b)

end Discv5.OnWhoareyou.X86_64
