import ImportedProofs.Discv5OnHandshake.RISCV64Back
import ImportedProofs.Discv5OnHandshake.Cache
import Equal.Discv5SessionPutRISCV64
import ImportedProofs.Discv5SendMessage.RISCV64Find

namespace Discv5.OnHandshake.RISCV64
open SendMessage (Layout tableSlot slot_address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SessionFind.RISCV64 (table slotData slotAddress context request endpointBytes needle endpoint scratch statePointer)
open LogDistance.RISCV64 (Machine)
open Bucket.RISCV64 (Placement view)
open PacketEncode.RISCV64 (ramView view_word)
open SessionPut.RISCV64 (readKey writeKey clockValue clock)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {base : Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : Input} {k : SessionKeys} {s t : Machine} {p : Placement}

structure PutArgs (l : Layout) (s : Machine) : Prop where
  work : s.regs.get? .x10 = some (l.scratch.base)
  id : s.regs.get? .x11 = some (l.scratch.base+176)
  ep : s.regs.get? .x12 = some (l.scratch.base+32)
  write : s.regs.get? .x13 = some (l.scratch.base+13080)
  read : s.regs.get? .x14 = some (l.scratch.base+13064)

theorem put_args (call : AtChild base l q .put s) (work : q.work = l.scratch.base) :
    PutArgs l s := by
  have a := call.args.2
  simp only [Arguments,actual,Port.arguments,List.length_cons,List.length_nil,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,
    and_true,work] at a
  exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2⟩

theorem put_table (args : PutArgs l s) (data : Cache l i (ramView p s)) :
    table p s = l.state + BitVec.ofNat 64 SessionFind.sessionsOffset := by
  unfold table statePointer context
  simp only [scratch,args.work,Option.getD_some]
  rw [← view_word]
  exact congrArg (· + BitVec.ofNat 64 SessionFind.sessionsOffset) data.state

theorem put_slots (args : PutArgs l s) (data : Cache l i (ramView p s)) (j : Nat) :
    slotData p s j = tableSlot (ramView p s) (l.slot j).base := by
  unfold slotData slotAddress
  rw [put_table args data,slot_address]
  dsimp only [tableSlot]
  rw [← view_word,BitVec.add_zero]
  rfl

theorem put_selected (args : PutArgs l s) (data : Cache l i (ramView p s)) :
    SessionPut.RISCV64.SelectedAddress p s = (chosenSlot l i).base := by
  have id : request p s = field (ramView p s) (l.scratch.base+176) := by
    funext j
    unfold request needle
    rw [args.id]
    rfl
  have ep : endpointBytes p s = field (ramView p s) (l.scratch.base+32) := by
    funext j
    unfold endpointBytes endpoint
    rw [args.ep]
    rfl
  unfold SessionPut.RISCV64.SelectedAddress
  dsimp only [SessionPut.RISCV64.table]
  rw [funext (put_slots args data),id,ep,data.selection,put_table args data]
  exact slot_address l (selected i)

theorem put_payload (args : PutArgs l s) (p : Placement) :
    SessionPut.RISCV64.resultPayload p s = toInstall l (ramView p s) := by
  unfold SessionPut.RISCV64.resultPayload clockValue clock request endpointBytes needle endpoint SessionPut.RISCV64.scratch scratch SessionPut.RISCV64.writeKey SessionPut.RISCV64.readKey
  rw [args.work,args.id,args.ep,args.write,args.read]
  simp only [Option.getD_some]
  rw [← view_word]
  rfl

theorem put_bytes (args : PutArgs l s) (data : Cache l i (ramView p s))
    (keys : KeyBytes l i k (ramView p s))
    (effect : ∀ b < 112, (view p t).byteAt (SessionPut.RISCV64.SelectedAddress p s + BitVec.ofNat 64 b) =
      SessionPut.payloadByte (SessionPut.RISCV64.resultPayload p s) b) :
    ∀ b < 112, (ramView p t).read8 ((chosenSlot l i).base + BitVec.ofNat 64 b) =
      SessionPut.payloadByte (payload i k) b := by
  rw [put_selected args data,put_payload args] at effect
  intro b hb
  exact (effect b hb).trans (installed_byte data keys b)

end Discv5.OnHandshake.RISCV64
