import ImportedProofs.Secp256k1Sign.WhoCache
import Equal.Discv5SessionPutRISCV64
import ImportedProofs.Discv5SendMessage.RISCV64Find

namespace Discv5.OnWhoareyou.RISCV64
open SendMessage (Layout tableSlot slot_address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SessionFind.RISCV64 (table slotData slotAddress context request endpointBytes needle endpoint scratch statePointer)
open LogDistance.RISCV64 (Machine)
open Bucket.RISCV64 (Placement view)
open PacketEncode.RISCV64 (ramView view_word)
open SessionPut.RISCV64 (readKey writeKey clockValue clock)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {j : Nat}
  {i : Input} {k : SessionKeys} {s t : Machine} {p : Placement}

structure PutArgs (i : Input) (j : Nat) (s : Machine) : Prop where
  work : s.regs.get? .x10 = some (i.layout.scratch.base)
  id : s.regs.get? .x11 = some (OnWhoareyou.request i j)
  ep : s.regs.get? .x12 = some (OnWhoareyou.request i j+72)
  write : s.regs.get? .x13 = some (i.layout.scratch.base+13064)
  read : s.regs.get? .x14 = some (i.layout.scratch.base+13080)

theorem put_table (args : PutArgs i j s) (data : Cache i j (ramView p s)) :
    table p s = i.layout.state + BitVec.ofNat 64 SessionFind.sessionsOffset := by
  unfold table statePointer context
  simp only [scratch,args.work,Option.getD_some]
  rw [← view_word]
  exact congrArg (· + BitVec.ofNat 64 SessionFind.sessionsOffset) data.state

theorem put_slots (args : PutArgs i j s) (data : Cache i j (ramView p s)) (idx : Nat) :
    slotData p s idx = tableSlot (ramView p s) (i.layout.slot idx).base := by
  unfold slotData slotAddress
  rw [put_table args data,slot_address]
  dsimp only [tableSlot]
  rw [← view_word,BitVec.add_zero]
  rfl

theorem put_selected (args : PutArgs i j s) (data : Cache i j (ramView p s)) :
    SessionPut.RISCV64.SelectedAddress p s = (chosenSlot i).base := by
  have id : SessionFind.RISCV64.request p s = field (ramView p s) (OnWhoareyou.request i j) := by
    funext j
    unfold SessionFind.RISCV64.request needle
    rw [args.id]
    rfl
  have ep : endpointBytes p s = field (ramView p s) (OnWhoareyou.request i j+72) := by
    funext j
    unfold endpointBytes endpoint
    rw [args.ep]
    rfl
  unfold SessionPut.RISCV64.SelectedAddress
  dsimp only [SessionPut.RISCV64.table]
  rw [funext (put_slots args data),id,ep,data.selection,put_table args data]
  exact slot_address i.layout (selected i)

theorem put_payload (args : PutArgs i j s) (p : Placement) :
    SessionPut.RISCV64.resultPayload p s = toInstall i j (ramView p s) := by
  unfold SessionPut.RISCV64.resultPayload clockValue clock SessionFind.RISCV64.request endpointBytes needle endpoint SessionPut.RISCV64.scratch scratch SessionPut.RISCV64.writeKey SessionPut.RISCV64.readKey
  rw [args.work,args.id,args.ep,args.write,args.read]
  simp only [Option.getD_some]
  rw [← view_word]
  rfl

theorem put_bytes (args : PutArgs i j s) (data : Cache i j (ramView p s))
    (keys : KeyBytes i k (ramView p s))
    (effect : ∀ b < 112, (view p t).byteAt (SessionPut.RISCV64.SelectedAddress p s + BitVec.ofNat 64 b) =
      SessionPut.payloadByte (SessionPut.RISCV64.resultPayload p s) b) :
    ∀ b < 112, (ramView p t).read8 ((chosenSlot i).base + BitVec.ofNat 64 b) =
      SessionPut.payloadByte (payload i k) b := by
  rw [put_selected args data,put_payload args] at effect
  intro b hb
  exact (effect b hb).trans (installed_byte data keys b)

end Discv5.OnWhoareyou.RISCV64
